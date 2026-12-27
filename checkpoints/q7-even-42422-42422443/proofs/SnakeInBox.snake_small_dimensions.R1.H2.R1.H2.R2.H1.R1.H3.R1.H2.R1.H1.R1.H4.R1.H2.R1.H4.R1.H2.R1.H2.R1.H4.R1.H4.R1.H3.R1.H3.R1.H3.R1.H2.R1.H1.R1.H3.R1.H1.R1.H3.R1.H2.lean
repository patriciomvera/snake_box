import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s27259 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136350985658412) (lf 120952588042320) (lf 155659)) (node (lf 127005875364007) (lf 1008906383632285740) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 1026938369496236116) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 882783598598979598) (lf 1728691) (lf 1728691))) (node (node (lf 11476770955) (lf 138550948438074) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1117005968963125294) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641470535) (lf 1022401787740766228) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211543) (lf 81370169344020) (lf 3211543) (lf 3211543))) (node (node (lf 83417800140907063963435012) (lf 1026940570734198874) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 138553766740020) (lf 1515577) (lf 1515577)) (node (lf 138553499295948) (lf 124807321944120) (lf 138553499295948) (lf 138553499295948)) (node (lf 3457359) (lf 6936804522011184791584) (lf 3457359) (lf 3457359))) (node (node (lf 51129505521677) (lf 125351036878876) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 1135026965347778618) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 6493974566855176880140) (lf 892971) (lf 892971)) (node (lf 126452897726469) (lf 8117414165925346115632) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 1335443) (lf 138550143148078) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 1008919577772015660) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 1008926177660452950) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 693635711844433940) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098436) (lf 136353133142092) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 1035951071275302958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108003719927611542) (lf 1022424877619511318) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162407) (lf 7969840199041750106134) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 16644833415) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414163272303001626) (lf 123157516812342) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1859747) (lf 124809066823768) (lf 1859747) (lf 1859747)) (node (lf 3277145) (lf 8117450185926272122912) (lf 3277145) (lf 3277145))) (node (node (lf 10403111055) (lf 981896874993221660) (lf 10403111055) (lf 10403111055)) (node (lf 1026930679425286276) (lf 8486430127586663841868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1663147) (lf 6936768482219049484300) (lf 1663147) (lf 1663147)) (node (lf 112159246352412) (lf 8560136028093227171896) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 581639) (lf 16644087860) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 1008926174841880620) (lf 11745468587) (lf 11745468587)) (node (lf 1071970524325265550) (lf 138553499271258) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1121531563521802424) (lf 855774099086278676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 138552290164741) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 927853678659469364) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570648) (lf 1130506871300915232) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3424565) (lf 6936723453919357091866) (lf 3424565) (lf 3424565))) (node (node (lf 10805780629) (lf 783720896249823260) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 7600977394952135344186) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 124809334472796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 7231952429390097743908) (lf 3408231) (lf 3408231))) (node (node (lf 1335331) (lf 16643686428) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1135026966555738188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 891817189219811340) (lf 16040911023) (lf 16040911023)) (node (lf 126450682527749) (lf 104466221760572) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 1384581) (lf 927843786880041018) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 136351119212590) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 3449251) (lf 8117396136133673811988) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 16912523348) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 16643686452) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 124805576261668) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3522875) (lf 972862188216320026) (lf 3522875) (lf 3522875))) (node (node (lf 120409073868939) (lf 927837185984806940) (lf 120409073868939) (lf 120409073868939)) (node (lf 16912982188) (lf 963872580610719802) (lf 16912982188) (lf 16912982188)) (node (lf 16712016103) (lf 8117234002149041668108) (lf 16712016103) (lf 16712016103)) (node (lf 3506547) (lf 846767994779959334) (lf 3506547) (lf 3506547))) (node (node (lf 8412490009117514285188) (lf 136354743484444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 1135024767666667598) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 6789149494732342476814) (lf 679987) (lf 679987)) (node (lf 837764092583575557) (lf 972885284402954308) (lf 837764092583575557) (lf 837764092583575557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837765197128482862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 7896044227642150830124) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8043708269824413548682) (lf 123159932780628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852564533) (lf 78071634460686) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624270987) (lf 112155823800325) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 123156979941422) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311441748167) (lf 1022418280415428628) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277083) (lf 6936669408524805292054) (lf 3277083) (lf 3277083))) (node (node (lf 10000416900) (lf 136354072666202) (lf 10000416900) (lf 10000416900)) (node (lf 3825639465) (lf 8043618185729653817398) (lf 3825639465) (lf 3825639465)) (node (lf 6376054863) (lf 1022435875017654328) (lf 6376054863) (lf 6376054863)) (node (lf 3375445) (lf 828750298675085344) (lf 3375445) (lf 3375445))) (node (node (lf 51131384569877) (lf 981884780365135900) (lf 51131384569877) (lf 51131384569877)) (node (lf 14161584323) (lf 138553499009082) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 7231844329804901122060) (lf 811083) (lf 811083)) (node (lf 94566925828124) (lf 7305793455477668479024) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1089541) (lf 113258757996596) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 1135020367338389548) (lf 15637749927) (lf 15637749927)) (node (lf 120960038027404) (lf 1135026967226826838) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577781975) (lf 6493974571253223391252) (lf 16577781975) (lf 16577781975))) (node (node (lf 918813498284261508) (lf 963883575726948357) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 138555109523502) (lf 11879702701) (lf 11879702701)) (node (lf 12691760790363645214744) (lf 124804636852246) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309863) (lf 990896381693231126) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 136354743484421) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 8486466144289054965814) (lf 105016045559987) (lf 105016045559987)) (node (lf 64328208785445) (lf 124807723745348) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391835) (lf 87967239110688) (lf 3391835) (lf 3391835))) (node (node (lf 87971266216078) (lf 136353132675100) (lf 87971266216078) (lf 87971266216078)) (node (lf 56630151028807) (lf 981896874993287244) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315497005) (lf 792710506539778060) (lf 7315497005) (lf 7315497005)) (node (lf 9060384796) (lf 990896383974932536) (lf 9060384796) (lf 9060384796)))) (node (node (node (lf 1630343) (lf 918834388467810358) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 1135026964408254508) (lf 11745452195) (lf 11745452195)) (node (lf 44535523155985) (lf 138555109883994) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056411) (lf 8560027921910960783380) (lf 2056411) (lf 2056411))) (node (node (lf 5435957263) (lf 117656670355540) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579237) (lf 136353132675124) (lf 31339638579237) (lf 31339638579237)) (node (lf 52233044189211) (lf 1022425977802244128) (lf 52233044189211) (lf 52233044189211)) (node (lf 3359031) (lf 8117360110635189665818) (lf 3359031) (lf 3359031))) (node (node (lf 14563942553) (lf 927836086473162780) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 1008918479199895610) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288199) (lf 7231763265011608305676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309929) (lf 7231970443788607258660) (lf 3309929) (lf 3309929))) (node (node (lf 11476983971) (lf 1035945568885194780) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 138555109769292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15973810352) (lf 6789068429939049660430) (lf 15973810352) (lf 15973810352)) (node (lf 16644087836) (lf 8117450201319434911804) (lf 16644087836) (lf 16644087836)))) (node (node (node (lf 1646737) (lf 981886979388424197) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 1135007173332877358) (lf 103915460059277) (lf 103915460059277)) (node (lf 981902380672499858) (lf 124807321583628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3178761) (lf 846758099175309332) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 123159664713814) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 136353803845684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398294605) (lf 124807321796646) (lf 51133398294605) (lf 51133398294605)) (node (lf 3440961) (lf 6493992592248802672672) (lf 3440961) (lf 3440961))) (node (node (lf 33537319477275) (lf 123156979630108) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819292335) (lf 136351924781114) (lf 12819292335) (lf 12819292335)) (node (lf 136904835915945) (lf 5903633720499123699724) (lf 136904835915945) (lf 136904835915945)) (node (lf 3187075) (lf 104464745480230) (lf 3187075) (lf 3187075))) (node (node (lf 56628003282983) (lf 16913465372) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638143177) (lf 1135026966689955918) (lf 15638143177) (lf 15638143177)) (node (lf 2007267) (lf 855785093800067086) (lf 2007267) (lf 2007267)) (node (lf 94563637493765) (lf 12751454288) (lf 94563637493765) (lf 94563637493765))))) (node (node (node (node (lf 1597573) (lf 981880385204600878) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 918828887621337132) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 138553095569492) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980549861) (lf 6789077440436839301140) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 981896877879017548) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 1008923975952810030) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415255) (lf 124807321649172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522845) (lf 6789194535126662774806) (lf 3522845) (lf 3522845))) (node (node (lf 10256777027746147745798) (lf 125359359041636) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717040758936) (lf 8043699250522946633782) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101296800) (lf 138001461510204) (lf 15101296800) (lf 15101296800)) (node (lf 3490133) (lf 7969840204539308245024) (lf 3490133) (lf 3490133))) (node (node (lf 85837127663780156267462668) (lf 963872580610506780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 1117019163908161594) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 8560009903114404757516) (lf 1958115) (lf 1958115)) (node (lf 3489890309) (lf 990888681353740336) (lf 3489890309) (lf 3489890309)))) (node (node (node (lf 565253) (lf 119852807651333) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1026915279752036396) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784583) (lf 8486529212276024311894) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905775456441) (lf 7231844334202947633172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9961448974183116652550) (lf 981897977524863054) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 138550679355444) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930391) (lf 1022424877887946778) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457325) (lf 6789122479731647971354) (lf 3457325) (lf 3457325))) (node (node (lf 2214797333) (lf 138553767026788) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 8412697182392592056374) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 1044959921273897028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 6789149506826970382372) (lf 3539291) (lf 3539291))) (node (node (lf 104463940632718) (lf 981897974504865820) (lf 104463940632718) (lf 104463940632718)) (node (lf 118210990497987) (lf 8043744298613848326220) (lf 118210990497987) (lf 118210990497987)) (node (lf 7449927727) (lf 828739303558807564) (lf 7449927727) (lf 7449927727)) (node (lf 119855693643804) (lf 882806688343162936) (lf 119855693643804) (lf 119855693643804)))) (node (node (node (lf 79791760605869320014184452) (lf 981884780365135877) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 138553498894380) (lf 12550758539) (lf 12550758539)) (node (lf 1513254010118275088) (lf 136354878718054) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139105000128700) (lf 6936768486617095995412) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 5436219409) (lf 119855827861588) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 981897974504865844) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765570287955624935450) (lf 124805307940896) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522871) (lf 7231952423892539605018) (lf 3522871) (lf 3522871))) (node (node (lf 50031738724379) (lf 123156845395996) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 927843783457488954) (lf 4094074909) (lf 4094074909)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506539) (lf 104464611147812) (lf 3506539) (lf 3506539))) (node (node (lf 55528894275619) (lf 1026940568519524380) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 1026933971449708622) (lf 7047028807) (lf 7047028807)) (node (lf 958563) (lf 666610816484802574) (lf 958563) (lf 958563)) (node (lf 16912523292) (lf 891816086621175868) (lf 16912523292) (lf 16912523292)))) (node (node (node (lf 7379454317793767374980) (lf 123157785665594) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 1135009372356165678) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 1022435872064864268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293449) (lf 8560136008302017871892) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 136353803845637) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 1035947767908483124) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709890977997) (lf 1130504673351368752) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260741) (lf 7231862355198526914592) (lf 3260741) (lf 3260741))) (node (node (lf 51129237069845) (lf 138550142418972) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094042145) (lf 8412679170193105797178) (lf 4094042145) (lf 4094042145)) (node (lf 136904835899593) (lf 6789095450437302304780) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 7231952435987167510576) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120682653817520134) (lf 963864884029063212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 138553499172942) (lf 6107537483) (lf 6107537483)) (node (lf 2023651) (lf 7305757407988951777294) (lf 2023651) (lf 2023651)) (node (lf 981879285692973100) (lf 891820484667686980) (lf 981879285692973100) (lf 981879285692973100))))) (node (node (node (node (lf 1597575) (lf 1035923578652311557) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1135019267826745388) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 16913268820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974935) (lf 6789095454835348815892) (lf 974935) (lf 974935))) (node (node (lf 42334217805837) (lf 1026932874152804428) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 8412697177994545545262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972895731106496662) (lf 1022435872601735188) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277089) (lf 7969822184643240591382) (lf 3277089) (lf 3277089))) (node (node (lf 12282175639) (lf 126458870685798) (lf 12282175639) (lf 12282175639)) (node (lf 136351858360472) (lf 8043708257722201391158) (lf 136351858360472) (lf 136351858360472)) (node (lf 843875) (lf 1022435875286089788) (lf 843875) (lf 843875)) (node (lf 3490135) (lf 882809991307231264) (lf 3490135) (lf 3490135))) (node (node (lf 12819112091) (lf 136351924568092) (lf 12819112091) (lf 12819112091)) (node (lf 125907840311491) (lf 7896134317226884448332) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 738667311011233804) (lf 1859787) (lf 1859787)) (node (lf 100064618266652) (lf 846777890384609336) (lf 100064618266652) (lf 100064618266652)))) (node (node (node (lf 1613957) (lf 15033491508) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 1008923975818592300) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 138555109851222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641107641) (lf 8560009907512451268628) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892722831) (lf 1026933973664432206) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 123157785034804) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1022413883174158368) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440943) (lf 720660608143589402) (lf 3440943) (lf 3440943))) (node (node (lf 5972959257) (lf 138553901244518) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 136354475720758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099004218327990436) (lf 124809065988176) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424613) (lf 7231916400593078714404) (lf 3424613) (lf 3424613))) (node (node (lf 1297054836503805968) (lf 117653516222492) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 118211393151171) (lf 1135024767532449868) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958119) (lf 8117414146134136815628) (lf 1958119) (lf 1958119)) (node (lf 15033491484) (lf 990893079265935416) (lf 15033491484) (lf 15033491484)))) (node (node (node (lf 1384583) (lf 138550679355397) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 1135033561478119468) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933443) (lf 138555109965924) (lf 5704933443) (lf 5704933443)) (node (lf 210014640652382) (lf 6936804515414115024916) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10805715085) (lf 126450682986501) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 117653516222516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 1022420480512458788) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391803) (lf 8117414153830718210074) (lf 3391803) (lf 3391803))) (node (node (lf 12550627467) (lf 95661001654300) (lf 12550627467) (lf 12550627467)) (node (lf 12685099180) (lf 8412643141396086767674) (lf 12685099180) (lf 12685099180)) (node (lf 1621353597059530792) (lf 855765302456254476) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3359091) (lf 855785095410679846) (lf 3359091) (lf 3359091))) (node (node (lf 125905424130211) (lf 125359358771228) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973352521) (lf 1008923978100293710) (lf 5973352521) (lf 5973352521)) (node (lf 974931) (lf 6125039686479826386958) (lf 974931) (lf 974931)) (node (lf 94566925893676) (lf 990895278423507004) (lf 94566925893676) (lf 94566925893676)))) (node (node (node (lf 1812062219) (lf 1035930177937129530) (lf 1812062219) (lf 1812062219)) (node (lf 846771849111306380) (lf 927837186387722286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1022420479036063758) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 104463537520660) (lf 3244303) (lf 3244303))) (node (node (lf 29139004497941) (lf 138552827502678) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 126458870415412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155916) (lf 1022435874480783408) (lf 123160135155916) (lf 123160135155916)) (node (lf 3440973) (lf 6936768493214165762080) (lf 3440973) (lf 3440973))) (node (node (lf 18143888187405) (lf 5637570588) (lf 18143888187405) (lf 18143888187405)) (node (lf 466993) (lf 1008926175781404730) (lf 466993) (lf 466993)) (node (lf 9150634525732254580904) (lf 693631313797922828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506559) (lf 8117396151526836600880) (lf 3506559) (lf 3506559))) (node (node (lf 127005875314855) (lf 138550008250412) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980291) (lf 1135033563759820878) (lf 13758980291) (lf 13758980291)) (node (lf 2056403) (lf 990896381156360206) (lf 2056403) (lf 2056403)) (node (lf 1026915282100977708) (lf 990900775847329862) (lf 1026915282100977708) (lf 1026915282100977708)))))) (node (node (node (node (node (lf 286731) (lf 138550008184837) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 8412535047308448284716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 1035945568885194836) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056518695862450) (lf 8117459183229922230286) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13624254603) (lf 138550948454458) (lf 13624254603) (lf 13624254603)) (node (lf 11142328842871013457958) (lf 1135020367472607278) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 52232641372183) (lf 1022405086275698708) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 990873288190951444) (lf 3227927) (lf 3227927))) (node (node (lf 83418980732527781374738436) (lf 1026940570868416602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 138553900974132) (lf 3825655861) (lf 3825655861)) (node (lf 52232909938767) (lf 1022424879901212728) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211601) (lf 855785095008026656) (lf 3211601) (lf 3211601))) (node (node (lf 51131384602653) (lf 16643424284) (lf 51131384602653) (lf 51131384602653)) (node (lf 4765294659) (lf 1026943872825851962) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 6789122472035066576908) (lf 909411) (lf 909411)) (node (lf 16912539653) (lf 846773493277622320) (lf 16912539653) (lf 16912539653)))) (node (node (node (lf 1597587) (lf 102263507337268) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 8412643133699505373228) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 8412697199984778100822) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 8117261028144852451348) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552835723) (lf 138552155930629) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 136354475655214) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 8117414151631694954518) (lf 3211559) (lf 3211559))) (node (node (lf 14429905047) (lf 16913268869) (lf 14429905047) (lf 14429905047)) (node (lf 1414163272302936090) (lf 136351656345654) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1876069) (lf 15235268702) (lf 1876069) (lf 1876069)) (node (lf 3293529) (lf 891800692518862880) (lf 3293529) (lf 3293529))) (node (node (lf 12819062935) (lf 123158993141788) (lf 12819062935) (lf 12819062935)) (node (lf 1026932878448541828) (lf 1117005970976391244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1126030763894587562) (lf 855780695619272716) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 113258757996572) (lf 882809992917844024) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 1171591) (lf 16911859717) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 8412697176895033917484) (lf 11611234467) (lf 11611234467)) (node (lf 130855776895118) (lf 1117018066544001114) (lf 130855776895118) (lf 130855776895118)) (node (lf 1121531562716496056) (lf 7231862348601457147924) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1140973581) (lf 138552290615374) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 112155823800372) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962432152) (lf 124807321747488) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3473717) (lf 6789194537325686030362) (lf 3473717) (lf 3473717))) (node (node (lf 12416393365) (lf 94561490010140) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 918836584202731578) (lf 4094124085) (lf 4094124085)) (node (lf 108203214782563297027211302) (lf 127558583386206) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 7969822192339821985828) (lf 3424615) (lf 3424615))) (node (node (lf 2617548835) (lf 16912121884) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 136354475901004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 990896381022142476) (lf 16040714415) (lf 16040714415)) (node (lf 126452763508764) (lf 990896384243367996) (lf 126452763508764) (lf 126452763508764)))) (node (node (node (lf 1646725) (lf 102260219002885) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 138550142468142) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 1022418279878557708) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 828743701605318676) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 981902375437156438) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 16912121908) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 1022435873675477028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 990876586725834778) (lf 3350935) (lf 3350935))) (node (node (lf 981886983751221386) (lf 95663149137948) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911309487) (lf 981886979388637242) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638257865) (lf 666609716973174796) (lf 15638257865) (lf 15638257865)) (node (lf 3539315) (lf 8117414160427787976742) (lf 3539315) (lf 3539315))) (node (node (lf 1026913085091496068) (lf 138553766739996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012103) (lf 1008926177123582030) (lf 15638012103) (lf 15638012103)) (node (lf 13651122103079349665842) (lf 6789194530728616263694) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 918828887084204037) (lf 990899682912469060) (lf 918828887084204037) (lf 918828887084204037))))) (node (node (node (node (lf 1138821) (lf 918829990421299246) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8412553061706957799468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1026940568519524436) (lf 1679437) (lf 1679437)) (node (lf 7852433461) (lf 972855591146553358) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476885643) (lf 112159112200268) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 136351119474734) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748119) (lf 846758100450377748) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375389) (lf 6789122477532624715798) (lf 3375389) (lf 3375389))) (node (node (lf 10201768068) (lf 138553095569413) (lf 10201768068) (lf 10201768068)) (node (lf 11511025036863824265240) (lf 1008908583326662710) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890961569) (lf 124806918553656) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391829) (lf 855787294031314976) (lf 3391829) (lf 3391829))) (node (node (lf 51131384569869) (lf 123157516566556) (lf 51131384569869) (lf 51131384569869)) (node (lf 13624729795) (lf 8486529196882861523002) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 720652911562194956) (lf 811051) (lf 811051)) (node (lf 94567060045852) (lf 882802289357127728) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 106501) (lf 5637570565) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 963864884029325356) (lf 11879653541) (lf 11879653541)) (node (lf 990904631520952460) (lf 1035951073959657558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 6789122476433113088020) (lf 16577781943) (lf 16577781943))) (node (node (lf 918828891447050372) (lf 963883578881130574) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702697) (lf 837769590141796404) (lf 11879702697) (lf 11879702697)) (node (lf 1549287205854838808) (lf 1022405086678351898) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3375405) (lf 104463671738390) (lf 3375405) (lf 3375405))) (node (node (lf 2214797335) (lf 136354743754852) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559979) (lf 1117010367546572854) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280644) (lf 1022435875822960708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440987) (lf 8117540257918819696672) (lf 3440987) (lf 3440987))) (node (node (lf 104464343318678) (lf 138552155930652) (lf 104464343318678) (lf 104464343318678)) (node (lf 56630687899719) (lf 123158993207372) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999)) (node (lf 117656670355484) (lf 104465953439800) (lf 117656670355484) (lf 117656670355484)))) (node (node (node (lf 139269) (lf 927841587856785462) (lf 139269) (lf 139269)) (node (lf 12550791339) (lf 1026943871886327852) (lf 12550791339) (lf 12550791339)) (node (lf 12396576851988690042896) (lf 1035953273654001764) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 6936723450620822208532) (lf 2056379) (lf 2056379))) (node (node (lf 2214731789) (lf 117653516222471) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 138552155930676) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905947) (lf 124805307826208) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408183) (lf 792718203121172506) (lf 3408183) (lf 3408183))) (node (node (lf 14564139161) (lf 94563637493788) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504349) (lf 8486421110491804434490) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108608413863) (lf 639588118269378572) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359083) (lf 7969840206738331500580) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 136353803845660) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 963883575726997582) (lf 1646665) (lf 1646665)) (node (lf 15973810352) (lf 6936642382528994508814) (lf 15973810352) (lf 15973810352)) (node (lf 16643227655) (lf 882808887366418492) (lf 16643227655) (lf 16643227655)))) (node (node (node (lf 1384601) (lf 981886982274367546) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 7896044228741662457902) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1022424876948422668) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 7969840197942238478356) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1026938371710943318) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 138552827101236) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398294557) (lf 1022424878693253158) (lf 51133398294557) (lf 51133398294557)) (node (lf 3473729) (lf 6789140497428692369440) (lf 3473729) (lf 3473729))) (node (node (lf 51129505521691) (lf 1026916379263352860) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015844192430) (lf 138550948036666) (lf 105015844192430) (lf 105015844192430)) (node (lf 16712016101) (lf 6936651388628737638412) (lf 16712016101) (lf 16712016101)) (node (lf 3219847) (lf 990883183661285414) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 1008901985585709100) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296258756) (lf 1026943874168029262) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007251) (lf 7231952417295469838350) (lf 2007251) (lf 2007251)) (node (lf 94566926155820) (lf 118760007254104) (lf 94566926155820) (lf 94566926155820))))) (node (node (node (node (lf 1138823) (lf 123156980342830) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 7896125292435443646508) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 125359358771284) (lf 44535388872717) (lf 44535388872717)) (node (lf 138555110105316) (lf 6936651393026784149524) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 42334217674763) (lf 123158993608780) (lf 42334217674763) (lf 42334217674763)) (node (lf 131404458762415) (lf 1117010367009701934) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 1022424877485293588) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 6936804516513626652694) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546404981246148614) (lf 125359359058020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136351858475176) (lf 1008918478931460150) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101264032) (lf 1022424880169648188) (lf 15101264032) (lf 15101264032)) (node (lf 3539285) (lf 8117414157129253093408) (lf 3539285) (lf 3539285))) (node (node (lf 85837127663781805736230924) (lf 981886979388424220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1135033562417643578) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 6493992581253686394892) (lf 2056431) (lf 2056431)) (node (lf 8925904924) (lf 855787295641927736) (lf 8925904924) (lf 8925904924)))) (node (node (node (lf 1155205) (lf 119855693643828) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 136350985257004) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 1117018066275565654) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775325369) (lf 720657309608706068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9961593089371192508422) (lf 123159127826510) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 797232803100295312) (lf 927843783054671924) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622509721) (lf 1022438072027676698) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522861) (lf 6936696432321592819738) (lf 3522861) (lf 3522861))) (node (node (lf 3825410069) (lf 136354877718533) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 1117012566569861174) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474179749) (lf 124807857963078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3318163) (lf 855775199671664676) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 123159127375900) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1008923977966075980) (lf 118211393167559) (lf 118211393167559)) (node (lf 909391) (lf 855787292689137676) (lf 909391) (lf 909391)) (node (lf 119852807454727) (lf 8117459206319666413624) (lf 119852807454727) (lf 119852807454727)))) (node (node (node (lf 1106053) (lf 1026920779524898870) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 8486529189186280128556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 138553901973606) (lf 1728595) (lf 1728595)) (node (lf 139104999932092) (lf 7231916391796985692180) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 9731956877) (lf 15033475156) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 123159127375924) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765561280206010400794) (lf 137999447474208) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178809) (lf 8117396139432208695322) (lf 3178809) (lf 3178809))) (node (node (lf 10404224881745549475850) (lf 1026915279751708700) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094009373) (lf 7896134307331279798330) (lf 4094009373) (lf 4094009373)) (node (lf 9076870068535266394278) (lf 6493920523659648335884) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539307) (lf 972881984123240484) (lf 3539307) (lf 3539307))) (node (node (lf 55528894308389) (lf 1035947767908483100) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 136353266958414) (lf 5436416069) (lf 5436416069)) (node (lf 958547) (lf 6124994650483552600078) (lf 958547) (lf 958547)) (node (lf 16912539676) (lf 990895278289190972) (lf 16912539676) (lf 16912539676)))) (node (node (node (lf 1138699) (lf 1026922976333217797) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 7600977388355065577518) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974708232082422267924) (lf 1022438071088152588) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195149) (lf 882809990501924884) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 136353804247126) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 136354072313908) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 1130506872374657072) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227975) (lf 6936723457217891975200) (lf 3227975) (lf 3227975))) (node (node (lf 33537051025421) (lf 102258474123292) (lf 33537051025421) (lf 33537051025421)) (node (lf 499761) (lf 8486466146488078221370) (lf 499761) (lf 499761)) (node (lf 136904835899561) (lf 6936669403027247153164) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408255) (lf 7305739412282139934768) (lf 3408255) (lf 3408255))) (node (node (lf 127004935774371) (lf 981879282806980652) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167996939) (lf 8486529207877977800782) (lf 5167996939) (lf 5167996939)) (node (lf 2023635) (lf 846754800640425998) (lf 2023635) (lf 2023635)) (node (lf 123156846125100) (lf 8560181070686570725444) (lf 123156846125100) (lf 123156846125100))))) (node (node (node (node (lf 1204363) (lf 136351119876142) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 927836086876094508) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 136354743484500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974903) (lf 6936669407425293664276) (lf 974903) (lf 974903))) (node (node (lf 80999653353768227677749252) (lf 1035940071326973957) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1117012566032990254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068054) (lf 124804502634516) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195173) (lf 855787293360226326) (lf 3195173) (lf 3195173))) (node (node (lf 14429659287) (lf 16644833285) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 1008919578443104310) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 124807724646468) (lf 1876195) (lf 1876195)) (node (lf 3178841) (lf 990896382364319776) (lf 3178841) (lf 3178841))) (node (node (lf 10805764239) (lf 138550947823644) (lf 10805764239) (lf 10805764239)) (node (lf 125907840344261) (lf 8043708269816829296716) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859755) (lf 6936723446222775697420) (lf 1859755) (lf 1859755)) (node (lf 102258473926661) (lf 7969840217733447778360) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 122887) (lf 125353251864628) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 8412679162496524402732) (lf 3959791659) (lf 3959791659)) (node (lf 113813078204559) (lf 1026943874973335642) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835801273) (lf 6125057704176870785044) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 13892706443) (lf 1035941170838618117) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 1035930175722176564) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 1022418281220735008) (lf 136904298930329) (lf 136904298930329)) (node (lf 3457327) (lf 8117288053041151606810) (lf 3457327) (lf 3457327))) (node (node (lf 5973155865) (lf 16913465349) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 138553498976310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 15234482256) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 8117360116132747804708) (lf 3457381) (lf 3457381))) (node (node (lf 15100813465) (lf 119852807913500) (lf 15100813465) (lf 15100813465)) (node (lf 127007486173379) (lf 1008926176989364300) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958095) (lf 846753702068322316) (lf 1958095) (lf 1958095)) (node (lf 125351036682245) (lf 972878680890736696) (lf 125351036682245) (lf 125351036682245)))) (node (node (node (lf 1646727) (lf 138550680002614) (lf 1646727) (lf 1646727)) (node (lf 90671650296583557193433100) (lf 963865983540690990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933395) (lf 138555109982310) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 855785094202720276) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 16643686405) (lf 11879456909) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 119852807913524) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733373595) (lf 1130506871569350692) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440955) (lf 846761398649716762) (lf 3440955) (lf 3440955))) (node (node (lf 14698111115) (lf 819750793317302300) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198956) (lf 8486430117691059191866) (lf 138551150198956) (lf 138551150198956)) (node (lf 1621353596925313064) (lf 7231790286609372577804) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3391859) (lf 7231952430489609371686) (lf 3391859) (lf 3391859))) (node (node (lf 125905692565667) (lf 126458870415388) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 8412679181188222074958) (lf 7047094345) (lf 7047094345)) (node (lf 974899) (lf 7231844330904412749838) (lf 974899) (lf 974899)) (node (lf 94567060111404) (lf 1044938474623057980) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 2885902347) (lf 136351924568069) (lf 2885902347) (lf 2885902347)) (node (lf 846773498580074636) (lf 7896134300734210031662) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232775721031) (lf 1022424877082640398) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 1044939577087557652) (lf 3326223) (lf 3326223))) (node (node (lf 46731190542357) (lf 123159933132890) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 16644833332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 138553499295962) (lf 846777891659677752) (lf 138553499295962) (lf 138553499295962)) (node (lf 3457357) (lf 855780696961450016) (lf 3457357) (lf 3457357))) (node (node (lf 33537319477269) (lf 117653515960348) (lf 33537319477269) (lf 33537319477269)) (node (lf 466977) (lf 8412697184591615311930) (lf 466977) (lf 466977)) (node (lf 909421) (lf 8117261023746805940236) (lf 909421) (lf 909421)) (node (lf 3539327) (lf 828759094768107568) (lf 3539327) (lf 3539327))) (node (node (lf 100617059360931) (lf 7527091331768779194412) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 138555109785678) (lf 14698520779) (lf 14698520779)) (node (lf 2056371) (lf 104463134867470) (lf 2056371) (lf 2056371)) (node (lf 1035922479140667397) (lf 972886377472131142) (lf 1035922479140667397) (lf 1035922479140667397)))))) (node (node (node (node (node (lf 548875) (lf 138550008913964) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1116992774689177644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 136353803845716) (lf 14698504387) (lf 14698504387)) (node (lf 2007157) (lf 891790797853736974) (lf 2007157) (lf 2007157))) (node (node (lf 10403045515) (lf 927853678659469317) (lf 10403045515) (lf 10403045515)) (node (lf 11142328842871013457934) (lf 963865983540953134) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 103367511432038939215151174) (lf 1022407285298987028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 8560280123490093989908) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 1035947767908483077) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825655849) (lf 16913465396) (lf 3825655849) (lf 3825655849)) (node (lf 6376087639) (lf 1022425979412856888) (lf 6376087639) (lf 6376087639)) (node (lf 3244369) (lf 7231952427191074488352) (lf 3244369) (lf 3244369))) (node (node (lf 33537050976269) (lf 16911859740) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 1035951072080609338) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 6936696424625011425292) (lf 909387) (lf 909387)) (node (lf 16912523271) (lf 990896383438061616) (lf 16912523271) (lf 16912523271)))) (node (node (node (lf 1597603) (lf 112159112134708) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8486430109994477797420) (lf 11879653543) (lf 11879653543)) (node (lf 120960038027460) (lf 8486484176279750525014) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130775) (lf 693635712783958036) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552868493) (lf 138552156397644) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 138553498910766) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603593) (lf 1022435872735952918) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 846759199626461206) (lf 3227943) (lf 3227943))) (node (node (lf 7896026202252887867526) (lf 16913268871) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584825526706189451290) (lf 138550679601206) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 57731139018789) (lf 16845881438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 891800693458386976) (lf 3342681) (lf 3342681))) (node (node (lf 12819062927) (lf 1026932871938015260) (lf 12819062927) (lf 12819062927)) (node (lf 1026932878649892996) (lf 1135020369485873228) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693645) (lf 7231916387398939181068) (lf 7315693645) (lf 7315693645)) (node (lf 5637373957) (lf 104465953325112) (lf 5637373957) (lf 5637373957)))) (node (node (node (lf 1237127) (lf 16912523316) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 8486484153190006341676) (lf 12550774955) (lf 12550774955)) (node (lf 130855776862350) (lf 1117019166055645274) (lf 130855776862350) (lf 130855776862350)) (node (lf 1121530463204868280) (lf 7305649324896429572116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214731791) (lf 138552290631758) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 981896874993221684) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454455960) (lf 138001461280800) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3506485) (lf 6936768489915630878746) (lf 3506485) (lf 3506485))) (node (node (lf 14563877013) (lf 837764092583575580) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 7896125300132025040954) (lf 4094124077) (lf 4094124077)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 8117396144929766834212) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 981902372551442460) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 138553499156556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927409) (lf 104463000649740) (lf 16040927409) (lf 16040927409)) (node (lf 126452897726492) (lf 104466221875260) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 1253521) (lf 102263507550266) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 1008906383766503470) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 1022420478901846028) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 855787293226008596) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 981902375571374166) (lf 1812127763) (lf 1812127763)) (node (lf 11437512781245968695334) (lf 981902372551442484) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1126020317460381850) (lf 124805576376356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375425) (lf 8560280126788628873242) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236565) (lf 963865983540641820) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 123157785247802) (lf 12819325111) (lf 12819325111)) (node (lf 15638257833) (lf 8559955859918876213260) (lf 15638257833) (lf 15638257833)) (node (lf 3252619) (lf 846767995719483430) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284316102788) (lf 136354877718556) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270277) (lf 8412697195586731589710) (lf 14564270277) (lf 14564270277)) (node (lf 2023669) (lf 7231916388498450808846) (lf 2023669) (lf 2023669)) (node (lf 918828890909671468) (lf 107764890976324) (lf 918828890909671468) (lf 918828890909671468))))) (node (node (node (node (lf 1204357) (lf 927837189676056622) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1135009372221947948) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 1035947767908483156) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980582645) (lf 990869989656068110) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 963882479369502796) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 138550142730286) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415303) (lf 1022420479438716948) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440925) (lf 6936714444521079078934) (lf 3440925) (lf 3440925))) (node (node (lf 1237015) (lf 138553095921754) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 1135009372893036598) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101296856) (lf 138001058086968) (lf 15101296856) (lf 15101296856)) (node (lf 3424597) (lf 7231970441589584003104) (lf 3424597) (lf 3424597))) (node (node (lf 85837127663781805736280084) (lf 136351656099868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 1117018064396517434) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 8117288045344570212364) (lf 614443) (lf 614443)) (node (lf 95666437472284) (lf 891809489551409200) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 172037) (lf 8926167092) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 981879282807242796) (lf 12416524453) (lf 12416524453)) (node (lf 120960037978252) (lf 136354475982934) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577650871) (lf 6936696429023057936404) (lf 16577650871) (lf 16577650871))) (node (node (lf 918828891648401540) (lf 963883579015348302) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 981884780365135924) (lf 11879702673) (lf 11879702673)) (node (lf 1549287205720621080) (lf 1022420479841370138) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3391789) (lf 990874387568263190) (lf 3391789) (lf 3391789))) (node (node (lf 3825410071) (lf 138553766739973) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 1135024766056054838) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 1022438074846249028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 990879885260718112) (lf 3473755) (lf 3473755))) (node (node (lf 104464343318670) (lf 113255335444508) (lf 104464343318670) (lf 104464343318670)) (node (lf 56630687948871) (lf 136353132740684) (lf 56630687948871) (lf 56630687948871)) (node (lf 909415) (lf 855785093665849356) (lf 909415) (lf 909415)) (node (lf 117656804573212) (lf 882806687403638840) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 204805) (lf 100064484294710) (lf 204805) (lf 204805)) (node (lf 11745452171) (lf 1035951071141085228) (lf 11745452171) (lf 11745452171)) (node (lf 12396576851988690042896) (lf 136354744500324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104664395965) (lf 7231871355800711905300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5435957261) (lf 119852807913477) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 113255335444532) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765570287955625001034) (lf 1022435873407041568) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424567) (lf 6936804518712649908250) (lf 3424567) (lf 3424567))) (node (node (lf 7969822190145161576596) (lf 963864884028997660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 1117004870256787514) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 846766896207855652) (lf 3391851) (lf 3391851))) (node (node (lf 8338730055520019054755) (lf 138552827101212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 981897974504915022) (lf 4899528773) (lf 4899528773)) (node (lf 1949872) (lf 7231790287708884205582) (lf 1949872) (lf 1949872)) (node (lf 16644104220) (lf 8560172059089269456956) (lf 16644104220) (lf 16644104220)))) (node (node (node (lf 1646745) (lf 981886982408585274) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 8043618181331607306286) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 1022425976460066828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227913) (lf 8117414150532183326740) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 1035945568885194757) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 123159932780596) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398229021) (lf 1022435873809694758) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522881) (lf 6936714450018637217824) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 1035923578652311580) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 15638241481) (lf 5903651734897633214476) (lf 15638241481) (lf 15638241481)) (node (lf 3416479) (lf 6936804530807277813808) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 8412499018511429255212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1035951073422786638) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 8117396132835138928654) (lf 2007219) (lf 2007219)) (node (lf 963864887183458348) (lf 127556100358238) (lf 963864887183458348) (lf 963864887183458348))))) (node (node (node (node (lf 1204359) (lf 123156980359214) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 8412634126500250615852) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 126458870415444) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 123158993625164) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 1135024765519183918) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 1022425976996937748) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211553) (lf 855785094336938006) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044238889312262) (lf 126458870415365) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136351858475160) (lf 1117004869988352054) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709823844512) (lf 1022425979681292348) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424599) (lf 846764697184600096) (lf 3424599) (lf 3424599))) (node (node (lf 10805797015) (lf 123157785034780) (lf 10805797015) (lf 10805797015)) (node (lf 55531042086981) (lf 138555109621818) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958091) (lf 6789140486433576091660) (lf 1958091) (lf 1958091)) (node (lf 9060122652) (lf 7231970454783723536440) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1220741) (lf 119855827861556) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 138550008512556) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784527) (lf 1135032464785047638) (lf 52232238784527) (lf 52232238784527)) (node (lf 136905641238745) (lf 8117288049742616723476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 81605370723237347941498886) (lf 123159127842894) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 963872580610506804) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 124804905287706) (lf 136903762043081) (lf 136903762043081)) (node (lf 3359023) (lf 855771900465643546) (lf 3359023) (lf 3359023))) (node (node (lf 5972893717) (lf 138553900974085) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 1135026965079343158) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099005867797004484) (lf 1022435875957178438) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))) (node (node (lf 2214830105) (lf 136353266909212) (lf 2214830105) (lf 2214830105)) (node (lf 127007486189767) (lf 8486466156383682871372) (lf 127007486189767) (lf 127007486189767)) (node (lf 909359) (lf 7231970430594467725324) (lf 909359) (lf 909359)) (node (lf 119855827861532) (lf 891813887597920312) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 1187975) (lf 1035927976698888197) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1117018063456993324) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 16913465568) (lf 5839167571) (lf 5839167571)) (node (lf 1139548161054572732) (lf 8117360107336654782484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805715087) (lf 15033491540) (lf 10805715087) (lf 10805715087)) (node (lf 93089501971846011145191444) (lf 136353266909236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765570287405265141786) (lf 1044959918857977888) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277113) (lf 828747000140202010) (lf 3277113) (lf 3277113))) (node (node (lf 12550627475) (lf 136350984929308) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 8043708259921224646714) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870067985174806694) (lf 6789068428839538032652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 104464611262500) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 136354072313884) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 138552290213966) (lf 5973286981) (lf 5973286981)) (node (lf 958515) (lf 6936651389728249266190) (lf 958515) (lf 958515)) (node (lf 783720902088310828) (lf 8117540273311982485564) (lf 783720902088310828) (lf 783720902088310828)))) (node (node (node (lf 1006739467) (lf 1026922978548154426) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 1117004869451481134) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 1022398488803180558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162383) (lf 891817189756682260) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 138552827101189) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 138553095569460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766861) (lf 124807321878576) (lf 139103053766861) (lf 139103053766861)) (node (lf 3342663) (lf 7231871362397781671968) (lf 3342663) (lf 3342663))) (node (node (lf 51129237069837) (lf 112155286732828) (lf 51129237069837) (lf 51129237069837)) (node (lf 499745) (lf 1117010367815008314) (lf 499745) (lf 499745)) (node (lf 16712016073) (lf 855768600991186956) (lf 16712016073) (lf 16712016073)) (node (lf 3441023) (lf 828759093828583472) (lf 3441023) (lf 3441023))) (node (node (lf 100617059377319) (lf 123156845461548) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107553867) (lf 1117018065738694734) (lf 6107553867) (lf 6107553867)) (node (lf 2023603) (lf 8117414147233648443406) (lf 2023603) (lf 2023603)) (node (lf 1026915279751708677) (lf 107758448410692) (lf 1026915279751708677) (lf 1026915279751708677))))) (node (node (node (node (lf 1335435) (lf 138550142418949) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 7896134299634698403884) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114897932) (lf 138553900974164) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798679) (lf 855768601528057876) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 1035940073407561804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 1135026964542472238) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 1044959918052671508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260709) (lf 7305757412386998288406) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 16644833413) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1117005969499996214) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892579) (lf 124807858864198) (lf 1892579) (lf 1892579)) (node (lf 3211609) (lf 104464342827040) (lf 3211609) (lf 3211609))) (node (node (lf 12819112087) (lf 927853678659469340) (lf 12819112087) (lf 12819112087)) (node (lf 918844288368394372) (lf 1008919579919499340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056395) (lf 7231871351402665394188) (lf 2056395) (lf 2056395)) (node (lf 102263507337244) (lf 8117414170323392626744) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 188423) (lf 126450682724357) (lf 188423) (lf 188423)) (node (lf 3154468899) (lf 1117010366875484204) (lf 3154468899) (lf 3154468899)) (node (lf 131405532684431) (lf 1035951074228093018) (lf 131405532684431) (lf 131405532684431)) (node (lf 1121531563521933528) (lf 6789140490831622602772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13892968591) (lf 136353266909189) (lf 13892968591) (lf 13892968591)) (node (lf 12550856883) (lf 136351924568116) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454570696) (lf 1130504672277626912) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3522863) (lf 720660609083113498) (lf 3522863) (lf 3522863))) (node (node (lf 12416393367) (lf 16913465477) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 1135032462637563958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273252903) (lf 127558583386192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506533) (lf 6936804524210208047140) (lf 3506533) (lf 3506533))) (node (node (lf 15100813457) (lf 15033073692) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 8486484170782192386124) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958063) (lf 8560136003903971360780) (lf 1958063) (lf 1958063)) (node (lf 125353251864604) (lf 990893079400251448) (lf 125353251864604) (lf 125353251864604)))) (node (node (node (lf 1187973) (lf 918836583665713157) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 981880382318608430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 1022398488668962828) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 828743700665794580) (lf 3260675) (lf 3260675))) (node (node (lf 11879587985) (lf 16644087892) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 15033073716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020867820241098) (lf 1022424878559035428) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3473723) (lf 104463940173850) (lf 3473723) (lf 3473723))) (node (node (lf 14698373275) (lf 837765192095219740) (lf 14698373275) (lf 14698373275)) (node (lf 16912982202) (lf 1117005969768431674) (lf 16912982202) (lf 16912982202)) (node (lf 15638257893) (lf 7305577262904345001996) (lf 15638257893) (lf 15638257893)) (node (lf 3424627) (lf 8560118003799113007142) (lf 3424627) (lf 3424627))) (node (node (lf 125905692598437) (lf 16644833308) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 8486466157483194499150) (lf 7047159881) (lf 7047159881)) (node (lf 811091) (lf 7305631307199385174030) (lf 811091) (lf 811091)) (node (lf 819749693805658117) (lf 891820491110137924) (lf 819749693805658117) (lf 819749693805658117)))) (node (node (node (lf 9597722763) (lf 136351925182522) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8043708253324154880046) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 1022435872199081998) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 8117450179329202356244) (lf 3195157) (lf 3195157))) (node (node (lf 46732801155093) (lf 123159933149274) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 16913268788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520908) (lf 1022420481854636088) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3490125) (lf 8117360113933724549152) (lf 3490125) (lf 3490125))) (node (node (lf 51129505521685) (lf 119852807651356) (lf 51129505521685) (lf 51129505521685)) (node (lf 401441) (lf 8486484160886587736122) (lf 401441) (lf 401441)) (node (lf 893027) (lf 693631314737446924) (lf 893027) (lf 893027)) (node (lf 94566925828103) (lf 855787295105056816) (lf 94566925828103) (lf 94566925828103))) (node (node (lf 127005338427555) (lf 7896026213243641315372) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 981902372551442516) (lf 13758980235) (lf 13758980235)) (node (lf 1859795) (lf 7305793436785970806798) (lf 1859795) (lf 1859795)) (node (lf 1035922481221517356) (lf 990900775981645894) (lf 1035922481221517356) (lf 1035922481221517356)))))) (node (node (node (node (node (lf 286739) (lf 95666437521454) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 1135007173198659628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 138552827101268) (lf 14698504331) (lf 14698504331)) (node (lf 7852564565) (lf 990869989521752078) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476787339) (lf 927853682350473292) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013425166) (lf 981880382318870574) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 103367511432038939215151126) (lf 1022413882368851988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 5903651740395191353366) (lf 3326231) (lf 3326231))) (node (node (lf 83572884127876) (lf 136354072313861) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825655833) (lf 7896044233139708969014) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 124806918438968) (lf 6376087631) (lf 6376087631)) (node (lf 3260753) (lf 8117396142730743578656) (lf 3260753) (lf 3260753))) (node (node (lf 51129237020685) (lf 963870381587218460) (lf 51129237020685) (lf 51129237020685)) (node (lf 13624713411) (lf 136354475753530) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 855771899526119436) (lf 909355) (lf 909355)) (node (lf 94560953008133) (lf 104465416568880) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 7158066364012550996100) (lf 113258623778868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1117005968828907564) (lf 12416524455) (lf 12416524455)) (node (lf 112713499443340) (lf 1117012568717344854) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130743) (lf 6051252713483388846100) (lf 16712130743) (lf 16712130743))) (node (node (lf 774698310208405636) (lf 113258623828046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 1117018063591211054) (lf 3288719377) (lf 3288719377)) (node (lf 12691760790363645214744) (lf 1022438071759241238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260711) (lf 882809990636142614) (lf 3260711) (lf 3260711))) (node (node (lf 1253401) (lf 1035953265466703877) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 1008923976489680950) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 59930162274341) (lf 1022425980218163268) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359067) (lf 990879885126402080) (lf 3359067) (lf 3359067))) (node (node (lf 12819030159) (lf 1035940071326973980) (lf 12819030159) (lf 12819030159)) (node (lf 1630279) (lf 963882476215369804) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 792710505600253964) (lf 7315693613) (lf 7315693613)) (node (lf 8926167068) (lf 972881985465417784) (lf 8926167068) (lf 8926167068)))) (node (node (node (lf 1368199) (lf 16912539700) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 1117012565898772524) (lf 11611234443) (lf 11611234443)) (node (lf 1071970524325265550) (lf 1135033564565127258) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072827) (lf 8117306064141126238228) (lf 2072827) (lf 2072827))) (node (node (lf 3288473615) (lf 117653516222469) (lf 3288473615) (lf 3288473615)) (node (lf 837769598262853778) (lf 123158993141812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 855780696558796826) (lf 3522869) (lf 3522869))) (node (node (lf 12416458905) (lf 918828887084204060) (lf 12416458905) (lf 12416458905)) (node (lf 4094124061) (lf 8043699252721969889338) (lf 4094124061) (lf 4094124061)) (node (lf 131407277777063) (lf 6936615359831718608908) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539303) (lf 855787294299750436) (lf 3539303) (lf 3539303))) (node (node (lf 12013838499) (lf 123159664312348) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1135033563625603148) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1949928) (lf 990868890144440332) (lf 1949928) (lf 1949928)) (node (lf 16643227653) (lf 882808886426894396) (lf 16643227653) (lf 16643227653)))) (node (node (node (lf 1384593) (lf 963872583764852794) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 1116992774823395374) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1130506869958737932) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 7231970434992514236436) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 123159664697430) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 123159664312372) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810525) (lf 1022418281623388198) (lf 1810525) (lf 1810525)) (node (lf 3408193) (lf 1044919782925385754) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236557) (lf 981880382318559260) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1035930175722389562) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915977) (lf 5682272791614206427148) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 990896382766972966) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 138553900974108) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1117012568180473934) (lf 15638012101) (lf 15638012101)) (node (lf 2056437) (lf 6936804512115580141582) (lf 2056437) (lf 2056437)) (node (lf 927836090164428844) (lf 108864402604102) (lf 927836090164428844) (lf 927836090164428844))))) (node (node (node (node (lf 1335429) (lf 95666437783598) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 7600977387255553949740) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 136354072313940) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114405) (lf 5903633724897170210836) (lf 16712114405) (lf 16712114405))) (node (node (lf 7453250302387237781643) (lf 981896874993221637) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 8043744282121173909550) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 1130506870495608852) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077))) (node (node (lf 10256632912558071889926) (lf 138553095938138) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614297241) (lf 7600977392753112088630) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709823844512) (lf 124807321976892) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473749) (lf 846764696245076000) (lf 3473749) (lf 3473749))) (node (node (lf 85837127663781805736280076) (lf 138550679355420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161633475) (lf 1135032462905999418) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164704931299370) (lf 720652912501719052) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 95666571690012) (lf 990888681219424304) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 303109) (lf 117656670355508) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 123156845723692) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 138553499238486) (lf 1695823) (lf 1695823)) (node (lf 136905775456473) (lf 855771900062990356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1171471) (lf 981897977390645326) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 123157516566580) (lf 11879686313) (lf 11879686313)) (node (lf 123709622509769) (lf 124807321698330) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440941) (lf 6493974574551758274586) (lf 3440941) (lf 3440941))) (node (node (lf 5972893719) (lf 138553767010404) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 1008926175512969270) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678058756990325784612) (lf 124807723860036) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490139) (lf 8560280130087163756576) (lf 3490139) (lf 3490139))) (node (node (lf 104464343285902) (lf 963883575726948380) (lf 104464343285902) (lf 104464343285902)) (node (lf 98530627489893313900199942) (lf 138552155996236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927759) (lf 8117396131735627300876) (lf 7449927759) (lf 7449927759)) (node (lf 119852807454725) (lf 7969876246530466807864) (lf 119852807454725) (lf 119852807454725)))) (node (node (node (lf 598021) (lf 963870384741597238) (lf 598021) (lf 598021)) (node (lf 12550758563) (lf 136354475638828) (lf 12550758563) (lf 12550758563)) (node (lf 1513254010252492816) (lf 138553767755876) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 139105000128732) (lf 6789194534027151147028) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5436088337) (lf 119855693643860) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 963883575726948404) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765570287955625000986) (lf 1022438072430329888) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3473719) (lf 855785094605373466) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 981879282806915100) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1135019268766269498) (lf 4094074925) (lf 4094074925)) (node (lf 135805189808295) (lf 5903624713299868942348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 882809991575666724) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 123159932780572) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 123159127425102) (lf 5436416071) (lf 5436416071)) (node (lf 1900720) (lf 7305577264003856629774) (lf 1900720) (lf 1900720)) (node (lf 16911663109) (lf 7969885255928744820796) (lf 16911663109) (lf 16911663109)))) (node (node (node (lf 1646761) (lf 123157785649210) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 1116994973846683694) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762089264516544363790356) (lf 124803965648908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3260681) (lf 846758100114833428) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 1035945570965700694) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1026940568519524404) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995575837) (lf 1022418282294476848) (lf 51132995575837) (lf 51132995575837)) (node (lf 3547567) (lf 855774099891585056) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 136351119163420) (lf 33537051025429) (lf 33537051025429)) (node (lf 499769) (lf 1008923976758116410) (lf 499769) (lf 499769)) (node (lf 15638241449) (lf 6493947545257412608012) (lf 15638241449) (lf 15638241449)) (node (lf 3359103) (lf 855785096081768496) (lf 3359103) (lf 3359103))) (node (node (lf 88859811084653856798556166) (lf 837764092583641132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 136354475917390) (lf 5302231115) (lf 5302231115)) (node (lf 2056439) (lf 855787292823355406) (lf 2056439) (lf 2056439)) (node (lf 981879282806915077) (lf 891820483728162884) (lf 981879282806915077) (lf 981879282806915077))))) (node (node (node (node (lf 1335431) (lf 1026916381478387758) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 8486421102795223040044) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 16644833364) (lf 51132458639373) (lf 51132458639373)) (node (lf 974951) (lf 6493947549655459119124) (lf 974951) (lf 974951))) (node (node (lf 42334217707533) (lf 1026932871938015237) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904807) (lf 1008926174976098350) (lf 105015105904807) (lf 105015105904807)) (node (lf 1108004270019068102) (lf 124804502519828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244321) (lf 7231952421693516349462) (lf 3244321) (lf 3244321))) (node (node (lf 118207768879251) (lf 126458870669414) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116994424628641944) (lf 1135019268497834038) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 827491) (lf 124807186874428) (lf 827491) (lf 827491)) (node (lf 3473751) (lf 8560136014899087638560) (lf 3473751) (lf 3473751))) (node (node (lf 10805797007) (lf 1035930175722176540) (lf 10805797007) (lf 10805797007)) (node (lf 97926090784102505085681668) (lf 927853679062138956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958059) (lf 855774098549407756) (lf 1958059) (lf 1958059)) (node (lf 100064484048924) (lf 7305757431078695960632) (lf 100064484048924) (lf 100064484048924)))) (node (node (node (lf 1351813) (lf 15033475124) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 1135033564296691798) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641238713) (lf 720657310548230164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9961593105863934074886) (lf 1026933971449659397) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3691421747) (lf 981886979388424244) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 1022407286104293408) (lf 136903762043033) (lf 136903762043033)) (node (lf 3408175) (lf 7305631313796454940698) (lf 3408175) (lf 3408175))) (node (node (lf 3825475609) (lf 138553901228134) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1026943872557416502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099005867797004452) (lf 124807858077766) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375461) (lf 6789194542823244169252) (lf 3375461) (lf 3375461))) (node (node (lf 2214830097) (lf 138552290164764) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 1117010369022967884) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 846753701128798220) (lf 7449731119) (lf 7449731119)) (node (lf 15033475100) (lf 972878680488017976) (lf 15033475100) (lf 15033475100)))) (node (node (node (lf 1253511) (lf 136351656747062) (lf 1253511) (lf 1253511)) (node (lf 26941055131685) (lf 1135032461966475308) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1135033565236215908) (lf 6107603027) (lf 6107603027)) (node (lf 974943) (lf 792714904586289172) (lf 974943) (lf 974943))) (node (node (lf 11879456911) (lf 125353251864660) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 138552290164788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439179) (lf 1022418281489170468) (lf 121510733439179) (lf 121510733439179)) (node (lf 3359035) (lf 855787293628661786) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 138550008184860) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 1008919578711539770) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 7231916401692590342182) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 138553095569436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 8043744299713359953998) (lf 7047028805) (lf 7047028805)) (node (lf 974947) (lf 6936669404126758780942) (lf 974947) (lf 974947)) (node (lf 94561490010117) (lf 972880879913992252) (lf 94561490010117) (lf 94561490010117)))) (node (node (node (lf 1812045835) (lf 1035930177802911802) (lf 1812045835) (lf 1812045835)) (node (lf 846773498580123788) (lf 1135019267960963118) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 1022399588314824718) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211535) (lf 990896381559013396) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 138552827486294) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 125359358771252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218701) (lf 1022424879364341808) (lf 139103322218701) (lf 139103322218701)) (node (lf 3375437) (lf 6789194540624220913696) (lf 3375437) (lf 3375437))) (node (node (lf 51131384569883) (lf 113254932578332) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825606689) (lf 1135024766324490298) (lf 3825606689) (lf 3825606689)) (node (lf 16712016041) (lf 7305604284502109274124) (lf 16712016041) (lf 16712016041)) (node (lf 3473791) (lf 7969822198936891752496) (lf 3473791) (lf 3473791))) (node (node (lf 127005338443943) (lf 1026915279751774252) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893214411) (lf 1135032464248176718) (lf 13893214411) (lf 13893214411)) (node (lf 2056419) (lf 846754801579950094) (lf 2056419) (lf 2056419)) (node (lf 1026915281966759980) (lf 990899676470018116) (lf 1026915281966759980) (lf 1026915281966759980))))) (node (node (node (node (lf 1597579) (lf 138550143131694) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 8043708252224643252268) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849541) (lf 16913465428) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 136353132675077) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 1026943872020545582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270018969750) (lf 124807321665558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3309861) (lf 846759198686937110) (lf 3309861) (lf 3309861))) (node (node (lf 14429642899) (lf 16644833287) (lf 14429642899) (lf 14429642899)) (node (lf 1414163272303001642) (lf 1135020368009478198) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1859779) (lf 15235268688) (lf 1859779) (lf 1859779)) (node (lf 3227993) (lf 882793493264105504) (lf 3227993) (lf 3227993))) (node (node (lf 12819112079) (lf 112155823800348) (lf 12819112079) (lf 12819112079)) (node (lf 8412634141899923931268) (lf 8412643151291691417676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056363) (lf 6789194529629104635916) (lf 2056363) (lf 2056363)) (node (lf 112159112134684) (lf 846777891324133432) (lf 112159112134684) (lf 112159112134684)))) (node (node (node (lf 319495) (lf 16643424261) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1135024765384966188) (lf 3959808043) (lf 3959808043)) (node (lf 130855776895174) (lf 136354476015706) (lf 130855776895174) (lf 130855776895174)) (node (lf 1121531563521933496) (lf 6936714443421567451156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7600842263877932630150) (lf 136353267359822) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388643) (lf 138550947823668) (lf 12282388643) (lf 12282388643)) (node (lf 1008925627905540248) (lf 1022420480244023328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3375413) (lf 738675007592628250) (lf 3375413) (lf 3375413))) (node (node (lf 14563877015) (lf 16913465479) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 138555109589046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 124809066037336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 855785095276462116) (lf 3359079) (lf 3359079))) (node (node (lf 123156108083344) (lf 126450682986524) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 1117012568046256204) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 882809989965053964) (lf 16040911055) (lf 16040911055)) (node (lf 125353386082332) (lf 882809993186279484) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 1253509) (lf 918836587491065914) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 123156979679278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 1022405085738827788) (lf 14698602707) (lf 14698602707)) (node (lf 3416479) (lf 7969822183543728963604) (lf 3416479) (lf 3416479))) (node (node (lf 1204243) (lf 16912121861) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 125351037141044) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1126020867820241050) (lf 1022425978070679588) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3506491) (lf 882790195668746266) (lf 3506491) (lf 3506491))) (node (node (lf 120409073868947) (lf 918829986595848220) (lf 120409073868947) (lf 120409073868947)) (node (lf 138551150198956) (lf 1135020368277913658) (lf 138551150198956) (lf 138551150198956)) (node (lf 136904835916005) (lf 666609716033650700) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473779) (lf 855787294433968166) (lf 3473779) (lf 3473779))) (node (node (lf 774711505958748292) (lf 16913268764) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512069) (lf 1117010369157185614) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 720654011073822734) (lf 811059) (lf 811059)) (node (lf 819749699107340332) (lf 107764890861636) (lf 819749699107340332) (lf 819749699107340332)))) (node (node (node (lf 10403029131) (lf 138550947823621) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 1008919577906233390) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 1022399588717477908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 891794096388620308) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 1026940568519524357) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 136354743484468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944780) (lf 1130506872911527992) (lf 138553297944780) (lf 138553297944780)) (node (lf 3539277) (lf 792721501656055840) (lf 3539277) (lf 3539277))) (node (node (lf 33537319477261) (lf 15032811548) (lf 33537319477261) (lf 33537319477261)) (node (lf 1441184869865881632) (lf 1117012566838296634) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 893003) (lf 6051252709085342334988) (lf 893003) (lf 893003)) (node (lf 95666437472263) (lf 846773492338098224) (lf 95666437472263) (lf 95666437472263))) (node (node (lf 127005875298467) (lf 8043600165833586163756) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 123159664312404) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 882783597659455502) (lf 1859763) (lf 1859763)) (node (lf 136350984929285) (lf 118753564754000) (lf 136350984929285) (lf 136350984929285)))))))
set_option maxRecDepth 524288 in
private def p27259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7c5148b1f104308ec1a290808e2b14242898bf08b3f15dc2b085ef0bce19042ab85170c9217e42ce859310420ab42cf807120ae0a440228939093a11042d686170e2a433447c48218aee15842ab85170bf217bc2ce85930c96336c0389057008a010c44189391042211c24e84410b5a185c11f8343057223e4462831f21b6438c36e4cdb8a46192c15880dd06b607946868a0d157e07541a78cda9a1b192c1ad8d0d0a262942686c34519b607542898afc99a7075466d47178c3a121438b853e8bf733fc31d85610aee155c498851719e619242ce85930bf612ec25887151a1a334c30c859d0b26010c0248939088216b4866c65921fa2312381c7030ce71dac3394d0d91f2334e8858d0d06f6334a38ac7150a0a141c47c8be100e2243e06b84428e2b243c61480710a12035c2218be88bf719246208cff0c7615842bb85571262145c67985fb0bde16742c9864b1712314c2d686170e2a12dc09f8c2f1832141422e86070cb21ddc3ba87570ece1d143ae85410bc6079c15d82fb16751c56492807101ae1c54283844317e11c564928071055a2a941588a510c2e16b425190730cb2079c0f5877516761d9c17d82f70e2a043488790cd185d443e25b8071097e0ab41b5910d82460bea885c1491a2303740384cff8b26171a498c593126232f62b585c6926333cc2c98cbd126208c42bb85c899e7164c678c5750b8d24c62c985cd197a34442c9892f126201c406e85c70c76443265ecd11220e17bc2f3863f0aee15d465e8cff06f20dec679910b198132f668885e70bde18fc2bb857506e60dd41b78cf1197a442e06e892f126201c2688cd110ad6442a688c5ef0bce18f40a5863e998b33141ba8d10a21717bc2f3910b028e052c886c513189d442e32084bb189d240e481890100e14426488891300e1441e325835c8cdf01443378720a2034404336510587b204e4256845122071c7c880c7650e09167e2cf859320be01c487fc043054143f63bb90e321b543ee0a580708e5f1864282845d099e1cbc39a86df0ef20c8c87cc5870cb143de2838be0a1eb0aa4879c5bd053943c619190ed09a943be16282c3213d43b637086ef0e6143ae3b38714a1d30544276904ca1cf1bbc37050e58d9e438e3ab8744a10b163c84286dca1c30a9414250df877e154286cc64b21b1422628c9088a1bb16642fe84e2a1b70eb429f50d9866e17b432850d784620c6286ac099072a106a869c3f7084943461f38070a19f19bc02850cd88ba121a865c54b0af143262de85cca18f1d3c2c750c5880242ba850c64b0c020b0c16290a109c9430e2328026a1830af4849509787e2425a85fc24b0b4542f605e8442a1771dc439350b98b76171a85bc5bb20c5420e32582bd2105130632582bd06ca0ce225ec4bd00da130285ac027077210fa859c0b9056542c611982b2a123192c848449f8c5a048c17f4499893e17cc24c50af8b76168a856c40307fe009a2a1c5190a8542ae28e85bf077e18a42aa50a987ee418a853c51d0a420812333c6670e96163a3a6c58f05061d343b686b68cc7198c39750a58c960d9c19f50a38eda1ca2850c405004d427e1fe83f9004d197e32f8728a13b02341c780f3004d1d0e3a18774a137147c29080268df71d5c37d509989ee194a84bc45709d2133283dc51b20f5425605e824b06ce0a72849c62d02460be2848c15d0629423e2a184370cb11af630084a08ccb199435e508d86da0b9235cc5410d721d0e3b38742a11708fc1415089875a150a38bc7450eae1c5a839c239054a19648398282a10f163c39690858eae1d3a841c365066d40be11f8151205e1962840c2bb063d41fe22a8484a0fb117c3168123094141ee3088536a0f3142c0d7507788be128283ac7570d7541ce35d87570eed19be3aa866ea0e30e141e1506f806e088c0e281e2a0db0bbc188506b81ba06fa053c03304de029a834c67d0ed61a52833c45f09bd03ae07680eb0c05042e01a810aa00b18ac80250658bea180424b50598a960f8c82c4335838a078214bccc9079e332a129c297066a072412950638c9609142d1506187ee168a82cc04720b1417e023822700e10416074814302094176120905b87f6168a82cc207004a0f1282bc04907c601c282ac0e90209414e13990518066029a34dc76b0d35413e0238207001e01c2826c32520971784269504983aa0d5433050478c8e184432850458cce1b5c3ac831f0b16178a821c5e3063e41063ae87670db540fe0738108a037192480d503da02e1962330c4ef072a181c04c85170a621ce433086f98d5e1be4809858d083540ee03284bea073170c223503782ae056c013500d88be192480684e5080a0f0a81ac7710dad197e32f8772a067048c0d85007a00e1392818c3b9004d3f067df8db308263f02809c5a9202540be80b8322a01f145c30485a7201d40b6091849aa0571c9c22b83950cce1c24236502983560a440d450278a3614d2812c6830eca19e2811c62d0c05408611d83228ddb1994376501f87ca18f280ec64908be406e20084dca033192480650178ee640563b686d8a0270264130501185720c7a807c1d50a613f261ca8fc8a01b100418ac45f09c90c4e18a806b0625402e15e82c3040d40261c283df0c1e0e823b7c7710edd063e1a98099031d401e2328467004d401628e85c104021552801c38b0791) (q (ReplayFast.packedGroup 6 0x21141d4806100a61d2c2b0800f040a207c49b805f006e02840f4c85b062207ac1818f30814300e4291892f0e96155c40f83a90d722014304803701421ad4180837903d11ae630485170b4e0a9411c834f0a5a097439c87670d5d1ad6019803704ea09ec890824506821b5c440877105721afc16b41e99dd20dec79b40a18072148c4978609063a207c1d4806100a61d2c2b0800f040a24dc28b805d006600dc15182b304aa1ae40508d7f03d21ad42d288a5084e168413c87851bb60af41ae47858c4e00d401b863b1bd639047778f531ea211ac88241e9806e00e47788f3506f607a46df8f408143189c304881f0b62145c3c28035006600a401b8d9d1bb618ec71d8deb1e6639047778d971ea63d440f4813102f2032c1ea8413014138ee40f8037007237ac7a743a98e96158449b881f0b62155c01c8523125e145c1d4885b0c3e07ac2a087450eae1b3c29488449bcb0a9471d4529856e0c0c17243a98072148c49783a90a52149c0198037108a075440286b51bc93d5e2cb85cc8d6b19d4422831d103e1d2c2b089370b620184029800f040a00e4291892f0a2e00cc2e286b51bb60ad415e8881047e0d0c18f86dd0eae1d3c78cc58f07da109c2d188a504ca103c2068db69deb125c47b46758c4e207c03080530e9615840078205126e00e4291892f0a2e00cc2f6863711c2211417b83950cea22926f2d1190b99376e42286271bca0bda6cec2b5057a220411f8343063e0a146a4d0750db91ad631d86b48ceb109c1fd890d08ae376a1d4c31d103e0184029874b0ac2003c10289370072148c497801100c60ea435c86750b9a35242dd828111860f0c7c584331f1119d640f805d00c20a8c1598d9d0cea18244224d9d806a00cc01c885b03d639346ce911b1de919d612a85570a2e00d401c8627108a074c7828dbf1c623c6473d82cb05d61ba430186170ece114c33a4f05908a189c01a80391e0a39cc1688fa29e0b211428b8033006e00e46f282b5057a220411f8343063e1b5c3b887370a56169445284270b420d7413c4dbf908a189c3c2863b1b7e37ae1758de58c06114c6ed4dbf818a00d4019802900723f7c7398dbf1fc204c40bc807501360f646624ddb86ca376c11f88809bb70d9444083430572185c8214dcda082178a6a4cef506fa3d5a35cc74b0c6a1ad628989228753238418e881f00c2014c3a58561001e081449b85570072148c49785170c0e37ac35c82a307521ad4313885a8d73207c02e80330016014c01b80390b9a165c2dd8275017e20141528de487530ea442246b58b62187c0f586b9050d0ea602e8061056609541518937103e16c4029800f040a00cc005803903a6352435a88a50752109c6ed83f7017d352602f803900c2216c18881eb06063d6a1d4c9370f0a017401a80330052002c02980110072018c452842707ee230c1e180bf1bfa37346a483a9026205e406580a08d6b181c28b85a50a561cdc39d87710eae1ad43878285047e22043e882bd01fe13bc301845308e937ae2ab85e50bda18dc4228f0506fa37aa782c035007238c41688f049bd7207c28b805d0066002c029803922461ad43b887370a561694452842707ee02fc1bd8deaa24716c41428287047e07ac440885b06ca0bda890c033006e09d413d8237048a0d04440831f0572211288fc5910b8d44760ea8844a23705e43e84cc5998a01427aec28b05220cfa050c051198a028273dc2d105a60dfa724c05d00c20aca6bfc033006e35fa3a5cf5d222e24dc724885b108a238401c8523125e014c00880630fa203fc73d874b21720f0a73dc7d1108a0d4401a80391cf61494739911b1ccd39ee73d8e7122370d941ae51198b2e09d27aed11700a6003c0308f5d040935fe06280c31afd39267248937222f16e42e34e4980ba018402f82e100c614ec82788450072148c4978311060639240f5881f1ebb16f42e34e49806e00e47988f5d0a4a3d6a722c5b90aa538ee11c828299ff1894258863c9263189c31f474b806a00dc7248e450a7a38ea291c51b0a451c9e11b82451102196415c8773202a0c7a291c60f0ad614d218ec93119fe155c2b08523126e185c2d6864b1102192448680330072145c2ce8427114a16941f888e10c0e115c1ca84e90a561cdc3b887270e961d64269858f063a178a88ac7570e75444e09f82faa22316b429f466d8eca19b4028510f889e44068808050a1fb0a3410250f7891e06ba866c11b093534468858cdb0c81343638d867f8ed219fa679c4bb00e1336e0a38d108eb71db43ad85e2909710cc4254cd38372179e2f386828ed7334c081871d8e3a19f63b5867c99a70f542564cc58ce619aa52cc4a1097d27e60708110927314142838bd88b272f8c2848c208a47164c29185cc918b31045e284e91831220e6208505185d211e0b181a88d9b1d9c366471f86a20d4c4fc47158c121b663b386758eba178a2fdc7650e3d17be3b486748bcf1d9434b459f8b3e43dc614459f8a0a14245f4452399fe15842bb8557126233cc2f7864b0bce17ec320859f00ca051c09e830f0a460aa41b5864b06ba3312291c5230566079438a864b06b6331414886d88e2b192c1ad8a5917261c5458146d98a2e17e42f7859d0b26192c24d84430db2192c1ad8b7715d628fc38ac34319a51b6630b85ad0e2a19643bb87730eae1db43a286d921b6) (ReplayFast.packedGroup 6 0x41c284ac5c3212942663239098862b192418a50678c92419a19ac2230669094e0458252820b00d408250598452416282ac03520a9080e0238202840b011c1024207808e081a105c04704150f1602483c4879301241e443c380920f0a1e0c04907810f1e02483c6a00701248014209808e08220f0c03703c1402e023900a89c3192427044df8c92137a19fc64b067d139632484e489bb192426e44e38c92138a055c033015502a601980a8839b14840e643918a3e0e42084c035021102fe02180be8aab14742aa503f806a40fa092c045024902b601980ac820f00d408345378a3614da2a9c51d0aa5154628e855083bf00dc0ef41e5806e07920f1c03703c50e7e01c839e873b00e41ce43a380720e8a1d0c03907410e9601c83a4866f192c19b43398c960ce219dc64b06750cf6325833c8a73146c29c46558c8e1952329c6470ca5194632386508c9f191c32750dd8c924372853c047214d402601c90088cb7196c004512181a244761e7910e811302242d14e87878a147c1c686029ad335a4707816d1d0d446e30180f5220944662cd8251049e180c889c46108c6009a882c59b2209120609a8031090144162cc808f21353be68828f0106f23be2882c37b06fa3db2872c38f0812006c23445418b5a150286fc5e90be218f23b5c51d04021daa847c60f0a3614dc31f822d1de1410e307856b0c7909762d381d504b9410615e8365093d407e31285bb0a3a158486f5011809212627efc5b11f17185c32c4f898a42166c0f182749eb7145c28c8c569ea70dec77e4f5185621cea79bc37906fa3c2279ac6170c3230da740c30f1d013cce5f88509185d1d16313830f2226190a35dc61b0b6a14640f585290d9e1b443ab86ef0d761d143bd908f050d14d6307901f0a69367e1bd837d1b3e059c76146458c4a126c2f586408c87190c2f286449e63370c73b81791e353c6620180bb011d36760a481be99e712e46794bc19b3a26ac5d784eb17813c160b281791af53bd609f813d0c813bc631e863f02960c42777c4bb0a253ba62dd83f708853a0618680709cff39fc0be81811ac539fe74181791b8d39ee3138577061a18fa71dcd871c5e061c78d4dd19d0237442198e7e9bd737ec7f484331fcd376e022804705fd36766ce84ef09da30426cec9c309d2275a6cbc627061e046417c4d818b7633c26bfc5190b62187c0f5854098df17ac2458640926f14743b5492f8d861ac63ab86b0914b00cc01c842c90b709ec4494845875a34da40fceaf1c5205b46c044458b761112402c23f21011e1611f90108ed715843118e448ebb09942d1474f8ac2445a3a5c73903ce0a8c141473b8b76173239cc5610e4f16e42e44701806a00cc01b8d968dcb117428284ce8dc31d5c38046d78d7236140b68eb28d7305940bc8d72890311ac3b540a18912180a029c0a10072148c49780530d6a120233ac1d51bb512064028037108a07541a7836119b1014e050874b0ac224dc2ab80390a4624bc029800f00c20c7440f8205108a120433a88050d5f075435c4675903e16c42f885990b36155c0198037007209e41a08427114a09ec440867506ca1ce233ac7d106ca103a240c84500be018442d831103d60c0c673440f806a00cc6488c6902f2330a13dc5a50c12145c11f82b9063e1b5c36e87710eae1cdc3a7852b0b1e103c2068c6e814300e4291892f01421ad42de874b0ac224dc18e827b108a20142d385570a2e18246ed834f0a5a216c39b873b0d5e1dc43ab82a30dae1cfc36186170b5a15040f38481053608dc1259011110112061b1888106f20ae416b427b9afe02820f4c2c70c05028603080530e9615840078205103e028449b85570072148c4978037063a211424086b9100a07a4313827b0e7222041a1835d1e8d07a6422805f006e01840f4427b8072148c497874b0aae207c28b88450d7220143048033006e0d94440823f05720d0c18f86d70ee21cdc35f852f0a5a0b5c2d28301114a09ec31380390a4624bc422860900be00cc21686750c82149e285906a89031d2c2b08937103e21140308053001e081402f86e50902216c18881eb06063d62240c0390a4624bc28b874b0aae158449b831d103e21140ea88050dca18242d8806100a6003c10280a1006600dc31387391102149c11f82b9068609d418f86dd0db61b843ab87670dde1d143ae877b0c2e1c9c88885e3074e114c3c284811de91ce615e824505fe065419f46e5903e1d2c2b089370b62155c01c8523125e145c42286e510b6187c0f5854121ca14a2372c0390a4624bc42281d5100a00cc01b83650a4e09ee1ae827a8a4f0c7440f8881047e21141a182b9063e1b743ab874f0dae1dc437280390a4624bc0ea88050c121d2c2b089370b6202840d985570a2e00cc15185c51cf60dfc18087391e0a149c78c4739910221141a180390a4624bc30480350cea0d7473340a18072148c49780a10d6a20143a585571b3a1ce442d8ddb1089365e7208eef02f2365a6edc5a70a2e18241a782b7060614b416b8dbf8e761d5c36147399b3a028435a85bd0e9600e4291892f063a1abc15185cc8d5f20142d385570a2e2114304834f0a5a1ce43b386af04ba08dc11d8881057a0d8c1b083369b3b02846bfc6b5100a00e4291911d125d1e162d691110cb2120447b84b112451ad6019803707530aa412082748143))) (q (q (ReplayFast.packedGroup 6 0x157e8a5895f12c6157c1c983950a4625aa2afc6512296257c32784f312ce0fc44b1845709ce484c2b8857d0b5216944a0896b232e157c4ac895d099a41b415c866309461d4c30a90428ae3193c279896709ce258c8a5895f0f1a1e3c2b8850512ca189425886410c7a15d428389610e761cfc289457187e2115c90984cd20da1cb433184a3222a1de42b886150c4625b42d686588ae3484c821863d201a25aa2afc34112c6115c909878d0f1e14144b286250962190431e85710abe25b428c8617243a14e40e7895924463a04910895aa44706f42895221a3aa0adc2f1521f8c4a12c431e8641046a126c3b18ef5062148768ac839d070a125a90dd1150e59486637e873ca42f08bc0f2521587ce0e92909c9630c162562908c30109461902907c23b063d48360e28202a41717d419e5209874e0e42903c57700a601c2902c6350c5e180a08bc0210036045c8e4520385a2075a37ac3f70b86461a33dc6f50cf548062ca8426a3ff10842d151fd857e0c428fdc2c3049e0cf28fcc141020d197601580cd0cb915162a2843d078547de2d08428a3eb0f8c2a5906107852b7e2358adea3e701bc0368310a3e3043c00381eca3df051c0df51ed8466190a8f5c595085147a606c8d9ca3cf0f4433651e58c5a048c35e849e85fb18ac2e082010aa50bd617e85f505e9478e4538507119d03c6078807f0662058a8f0c0f10c05477e03f80a8a3bb0e14782855f074102d603a80b4a3b717fc2f882faa3b310042725031a226472424b811f2061475e11581e2a3ab0adc18182d6a3a7189c17b50d1807243428e8c0bd06d5473e22e8455182137366e68784a39b050c18c51cb805a00c40178e428ab70144399855aa393444c24d51c78c02126a8e2c23f05093c161ef8f04a387090c2d151c18386075a8dfc26d03c125161a1834f06a22512148c29101ae0aca8dec0390066109a8b2c2ed051a45928dbc245236e465a811c64b057a408a8ddc145021546e6122833aa36f17b419e51a3857a468a8dac2c5067946ce06c80aca36316fc0ff8554a35f19f434051ad8b6a19628d5c3510d8246a63058303056e469e07f82d8a30316948c051a585720d0c19051a386c6092c19f51a187e2106a8cfc0ff08e912a668684a8a33b42ec345519b8c1a18f28ccd119066d465e1ab8650a32b080417f409f819a1144381809ea3270d040e782dea3230af43015155894645528c7c5bf0c520efc2a8452d83aa1824296518d8b1a0c9a8c5c60d0c81462615f8204a30f09042d1518583aa0b5a8c1c457099d46061ca8530a2ff0cc4301517da15a168a8bdc70b0ee545e688c833ca2ef0fdc8adc5bf22b516262c484cca2eb01f4013517382a21cba8b8c1eb050545be1ed844ca2db146430f86d8a2d7094419d51698cda19e28b3c2bb06411b1e06c84268bc71b1c2f15165844e0822810c3452041458e1228336889b44042265161810241428afc14700e143f61fd90fca2bb13c4288515b877e10fa8acc3890739455e30586d88ddf1bbc38251558aae18f28a9c01d058d45462e08550a29f071c0ef514d870a0f028a5c4f70c9d45261f48550a28f08a410151458c22193a8a1c3e107c618f229ac5710a690e6e1cd9026a283092c150513f872a41b289ec60d21b60fa4320513b8296131289cc245067944de1188310a26b085433651338286041a898c24b066d3e262d28f88a0db13a48369096a25f13dc288512d8ee6428c84b512b8c22409a894c3f7087d121630e87770eea438c8758755090a155c2518642a24f14ac892c46d22431c4439e511d89ea193a370c6e10e5944461f884cca1fb13c426e50e98456079286dc60d0c7d431e22b907387ea1332836c46d205b1c34395500d8aae14aa803c45f09b93e261ca852a9ebb08fc1934f05870a0f1266dc041224131be020911c93f3146c7c447178a321c5a3b8c3f121d11db632490068a6b146c29a47698c3a436a3b3c5b520e51d96024900c8cc316a433045418a3215023b1c62d20591d862f98c6e8ebf05f478247598c963d7235cc17b0d711d5e01e89f88eab14648884749808e43f239fc23119b51cd609e906c8a57145c2954101805a040229fc5190a7d075e01781d6872f00c41cb409f8056027a04dc02b01350276015809c822700f40894111807a044208ac03d0229043e01e810e816300ec05840b5807602d2059c03b016502de01d80b683df00fc0f741f1807e07c20f6c03f03d9040e0168102875f01041d746ad8eda1ab2385c76d0e1519c63b886708e0f1dc439f46c98ee21b22004c75500111bc63aa86f08d4f1d54353469d8eaa1a72379c7550e0d1a963b286a48d071d9434146ef8eca1bca368c6ef0da11b1e37786c68d671bbc35946918dde1a4238cc7350e311c4639a87108dfb1cd437e468f8e6a1a3a392c757218d1b063b386c08e1b1d9c38646e38dc61c9237ac6e30de91cce39987488d531ccc354469f8e661a7a32dc7690cb51a863b486a08bc71d8c2f147538ec2178a3a8c75f0bc519c63ac85e28b1f1d4c2c7466b8ea2163a028c67100a119a633580508cbb19a402840098cba0022891c3950b4a181c20d809104f2073c298502f8b6a40ba394c7730eda1ca426a452d8a2e14b2297c5170a5d14c628b8530a09316a48244e458a3a391218ec647063943d612090f4814f036c05350718092) (ReplayFast.packedGroup 6 0x193c8a584f318c52b26002829704f60d5c2f8851b0a3e17a4327914b0c8213cc1d18c5d18c63264695837919f209bc1358c7119c6104c1688ac898c731746318199032a348c65b8c9e98c717c462e851b0a3e0e8c2f4864118c632dc65a8c91033a31fc2358ca0992332442358d1a996b17f45708c0f060614145918763196932de2f485f10c8217f4086849b08fa32d628d851f0746272c6028c3315d233a45db4c639a5e326c65a846b18bf2704607815116d131760a0810a971b0c840c6868f0dbd1bbe097847d095312a40884005852e09ec2f885910a36147c2f4864f2296142c1d18d0b0c8234242e38d0307aa341c2c8851b0a3a09542e6826f0466318c9218579019a027c1f180051a0a11ec377429784f617c428d851d0a42147c2f482971976452c1d18d030062447c6a18cd7197209bc11982a9171a318c1028d07248619040658ce707a611448dd803f041e1c1464481310cd92e3668180310a361474290826f04660aa46318579040a449c683924301960f2c6738d0908a200fc107813922012bfe0748108852f317414b827b06ae17c428d85210a3e17a4327914b0c7e13cc1d18aff0216042403580e903c60dec28d8cb7198e32ac2928b8d13c205446214aff8a36147c1d18cb906f609ac65b8cc719de149457f4c5d852e0dec66a4297a4a609ec28d851d19860a5c2bc823319710a5e2f485f10c82350c8dd91cb0a3e147425883c5097616442bb85cd195e09bc14b8c8318ba325c6428c95193604dc0658219086231ba14bc29706f632da14bc13304320b443c7829706f6317a14bc179199633246638cd1052e104c066804108621132929c5f1227a0f9c1f4806d1a86042c1bd8c8319de333457052518a36147411a857900da0c62926c51b0a42216a922d0350d7d490e6838d030826318a91ec12b022146f600d8106a28717c42fe849aa24f164428d851d0b8e173415783e90af1437e05c84429de30c942c684d29a87146c2908d01845e078a67ac5a5072a449a666ccc708d63332674c0ff072a324a661c51b0a3e0e82399c73300a132be15885cc8f1f1e4c3ca80708f1b1e343c7807094b300d492249f980ba017c0df440f8286042a13dcd4304f6103c4fc826f19ea0de41be8d012486330a4fcc59119e209ec4fc884514b127e62078067056227e252ccef104f6103c2cd9143195e2964661837b1a0129660a5807104622962657c40f0be2147429085e921be190411a8e81040a32bc67489db12d207ac4c551438be217a49218d9d0c81103e02e805f037e103a778c27b055216442cd851b04ea41bc14d440f881e1eda52cc22d04e909ee2c8884519e209ea48cc5f10bd2450a45ac15b02ae426a422c5f10b2216642fe851d008a010c02489190942111c47488451169216e11681e284f709ec3a2c5910b9909ee13d923d0bd20d5c1a085f10b2216642fe85ff0a3a148428f864704de08c43a4873510b618f4778874506d246f406b84430786296216bc6090a4a0b5a2c9c9390b2546f6180851b1d02442441b87b71026182415c87850db61b0416c80ff11a5216e11887350be216442cc85fd0bfe146c28e85e90aae18ec24d82a905623a1c1b5843f061e3a044599109106e46f440985b310b509ee91e8357068217c42cc851b0a3a436c2ab924d24a200cc48b8911106e1ad42d6881304f646f4449524d8bd217c432090db00ce08cc6ce8cb899df32ec65b82d1190532e66778cbb06f232e2677c37b06fa33ba91ec3570be2191c4378871249a48f486d913d0aee49462c885cd0be2147429085e90e920aa4158836b00e23bd48ed523d8b22171c43885f10bfa17fc28e85e90aea18ec11a873509362dbc743923d249f34dc69f847f195148f65b785910b3217f491e850916f22d5c27281a5088d49361ab887110de26542f885e9195e436c89e8d010aee0dec1bc8cc31a2233d2657d24319860df467a826f18d2059c0bc8caf020a3242921d24323dd492e15485c8a4930aa42e64cdb8866336a923c23506214916074807f2135490e03380dd01b227e2920c5e90c9d48fe39890e70641350e2c88d430aae171a6a1c51d06ae2e1c57d83410b22146c6a1923f07c615e415785cca47f1474628923f17de490461688458a122112920c5f10bfa128424b83e9027e131291fc5910b3210fa6a1c51d18a216b430b85910b3217246a182a305522a8c3c286dd20ea438c8e28755015e0e9c21b844717dd48f62828b6ea1970f8c865466f8cde129a377c3d908620ebc377844aa47704fc2478124a4730f8426150cb8452432a91bc38507411bc63788720892b10042214493892612543015235844e081a2a7c54b0a9e18f2919c1c503bd48c606d9050a45f0b0c1278336a28f15548a38550a45b14e41179026a457051482a522981b6109a913c045008606c2912c15d201a484a90ec3fb09e21382909c15d23220cfa806c601201946462d0824f04a21db288bc0dd1b3925c630691968abf25a42af8970a143075491047698a321da2836c60d0ca140362728407214125be22f849692db0efc314849692d707fc17d49678c4e25824b2d09102ba168419f496380fe0cea4b0c64b2321257e200843e92bb08ac159495b824612622afc55f0c1a25ba4acc2bd066d25062ae91168abf157c4b74751837612cc289457d8cce1aaa2b8c7250ea1)) (q (ReplayFast.packedGroup 6 0x4a6622f876292b309144ac474b8e9624da94bd00505fa0f8c1e050b7880242da93fc45f21f9412e2da823f0e4a1b74396904b064d258e055808112c5436612290d8a41f0ae41a4920e99df146467752078aea481a8bcc64b22f146663259198872f0f541cb4ca9826232a288cc64b22313a1e0248e86996b039465a4cd780f2335a08bc05f022d44fe303913ea4d30aec907521f89ea49a266fc0c919bd33960648ce48a8f08a42a3471d825e1c72638c20f18e1327e06b8c9ea407086490151dd87ce4772248c13f09214836117921e9fff0f8c93f4d3f87fa3ffa069c0d31a7d01de0b380768a8b0f8c2a247698b5e1da28dbc357236d46c631591b0816b030c05a51bf845646fa2a0c6170a811d5e09487568eab185c3aa4749844a1d2266ac07d19a9088e111920ca52b050482a523787be48da07dc0d301f54a4e1f28cc2a29b0f7c8a6507187be41c219ac03706694a3e2e180bd0541304e0bc8e58820704d4081439b8ada0e6a487c9bd121e304c1a38b65183225c460b4c13937a243c2bd8581182e30644b8860d16ca19443278add05720c7c873877b251e2eac27c85a5182615ac2918089224e09ac39c85c9182a16ec30b8bcf0cb214245ff862520fa423a947c64f09ce44749478c08a523141c2684fdf86360d62487ca2f0b522eac2d38c13183218448a28941182a26f488e8c09208e0d04273851b0c8e4a3c5b2890f179e3f7c54485bd0496168c20f8523182d3f7e1528c190b522eac2d38c130c224474604850715ba4514273857f0d76185c7ef8b210ece1dcc0f390a3099a11748208bfe921f28bc2d48bab0b4e304c60c914509ce411c1a08611223a30244de928f16ca146c32385bb0e760fdc83085c7049615bc48782b2a51f15fc2bd858102a20c8c36e86df20ea198c2688507179e3ba439d80af017a0a8c1428a88a51b197c32c528b8c561552944c3e9098943ee11890faa50f08ac0ef449189220492942c75b0d960b92922c3432489487e1f3921ea50700f4097866ca50301bc03485bd056502263078536810f035c05f8087011149fe2a583c2a4fb16ec2e5527b8962126293cc0db24c149de2cb85a1088d49d62cb8272a4e7189425052718ca21402937c08d0116168a830c5bb20c1491615c843d248a0b62378c76d02be009a1cbc6f1072d49b6306914aa4d717ac2f98640853f12643128761092d0a6614f8597053149a61fd84dd0bd61952933c2bd226103b60a0810720aa03b4271526586960c82931c0d924c301fc82852138c02484a92fc23321a210927ffc0a31ff7091c0474e0b9c163ffc2198ffaa4bb17cc92dc5eb0c7932060708c80a4b30664270525793be13ac60c5255a19e1c8425551e1878233a41e240f381e6478204ec0750139494e0358067037d0276061809ca4a30f840384cdf80f2337a921c6330c7203aa919c14b1a39151e2a385bd0409487e29985788de31bc425351e787ce0e828edc3e30789475e0a5863b07d2130a8e0c0d9015146be06c9050a24f0e141ef839ca2030f9425f5069819a104c04e4cb58256334c0884c81825232d4640503b8ad617226a1c3e107810bc603e80d301510bae17882eb0c0534fe1b380fa9a7b08bc82b4d1d846a0c62684c04123cd341e006801500e134160e382c699fb002c009807099df1d6c3a0854299db08d42bc4ce98b7e154a673c0810106168a672c4350165338e111923299bf10cc0594cd7850202c266ac0d320a1332e01980d900e110f61a18784852b10ec21e85a285170a2c14a85a28e3b11fc0884263804a0eec102425b84b6160413141e380d2019c1d0802503c5040e081871d094d33260a28106996f01a481d4cb5a35e040a043c087051602fa654c1b920d2040a64fc28f040a007405f4c9b80f202c235cc6b91a9a05a46ab40058bd200143284c99810a426a64bc59b192d3226022804723b530066008cd719fa0b4c6444c9784f2318c13b4c9582523206070810e98ff17c42ff819f03360bfa564cac91a620f4c69e4c7185a64702637c037006609e203bc0cb00ee026a631c51b0a42475a600cc01191a0b346424c01859e0b4466c4ad9806200bc66e4ac987b60f5c694499d933a05ec0b48c80933b32340b28cac9233004c02a80a881f701f405f4005800a03ec893827b8b2218ec2e340fb81f6144c13d48cb82ca038c24044498e4a1b74192429780ce019418c41d380da01bc18c40fb8bd209ec5648005028e49342c885990a36147c327914b09e60e8c20780fb052e112421f81d31a7634a464b8d3308d611ec5fe85071795112628e851f078a01bc48c8318852f17f42f4921f0ec60c4a0e9c51b0a3e0e8c8e585910be216642fe843f092e0a5c224899d192a337c09a81d308fa328c0ce8d1c83a7232c0e9499d886211ec5e544498a36147c1d191cb193634dc67281350082074c23f8ca9033a348a0e9c3d9174e2b646008bcb03a611243374297933a0a5c697846b19350a5e218847b052d267664a846b1a4d0a5e28d8acf173226bc6748bda81f74934207851b0a3e0e8c8e585910be216642fe851d0a4217a469c8ce31a7e34ac64c82970c7a487c11a85cd055215d41378205078a31c4676843f1a6a0334209820f086231bc5cb80fb13390a5e2c892510b8d001613d85e9052e0014564c50b0c9d001656485e904f60a5c69c800506ae) (ReplayFast.packedGroup 6 0x4fbe1c2839ea31b4054851918ca49716f492553ed8a024c9a8bec5bb22f912a609784a8a4cb0544932518da31a13529f5c5170b4a16d411f8724a7d310042dd873b217210fc1579056a7cf0dac0d6512da25a19629c2d3dd0a0e4e129f2c4f30ca54f8e873877b0dbe198c22e85050cb2161426a516782a2459a9f0c2a90e754b3e27692cea7bf0efc250533789d64cda9eec5b30a0e196226fc4df0bd6193a9edc5b30a1219629ecc4af0a254f562da93d4a7af16542e453d58b662a0a9e9c4a30a251d4e28b83950ea54f4612282b2a79f3e2422a92c8a79b40d43c253cba6e2193a16cc0ff06960b629e4c64b067a17fc83053c7802a015c08353c581fe3a0a934c34d24d14f0e0f586db0d9a0b929e0c45708aa30829dfc7750cb14ee607f867127714ef622f84e5277a419a944c11b25114ef61fd8500a7774be43ba53b98d7e0b62971c23b25c54e261fd9388a5c70fbc97153b7845208229dac15d201a25929d9d26f02c54ec603f91c0a75f444c24e502d88e240b426653ada17a168414e53aba06a1cda9d4c0bd035d4e9e300930f080a1392989c51926254e962d68542a7473bf49178204a7430fec80343eb87460faa64fc225193d4ae695c935100e14a7628c929ca73f16f4924530f857e4c3a9ced2150b954e6e96185cca73305748335025a04a02ca9cbc9a3072a27628b8c239054a45c29cac5ed0ca94e4e3b786aaa72302646d952f794a20d4c4ef474d8a3216c40f5874ca2471bec88a85170b4a4bdc891503386d240ca9c7c39515ed41be1b4906ea71b48542e3537fa6fe2e229c5c34717114dd69ba8b88a18f141c8634589a14616229b9c3fb26e54d8e80a9362a70316d49c0538989ea401a82ec6490b7a41729c3c1af017a4dea9c2c65f20e54e0e0d781ab010a02fa9c0c5b314fd4dfe1a18afca17f16f485f51878b7a461a92bd25718814df61f18498a6f7126c24c846107854de607d81a8a6ef08941595375868a29429b9c4f5223a4dc62f584dc82bf05840af909aa6d30d0c9b4536f82a243c29b6c78515494dae11985c6a6d30d1c4bf5343a6860cfa9b3c3330b454d9680a834305724d8e9a0875aa6c30fdc213535f872a4c429aec395170525661ab8958a60749bc981535b830a35b28a3c3bd228d4d663598730a6af00148c3535587ca0e929a9c6110a714d4601c80370a7144fe22b913ea277074c89d41c5838a09d2090c12108c603d22aec55d05f94d3e2f882bd06ca4adc0ac8ddb02aa426a88cc62d22314d3611c82a504bd4d2e04c8db9065a370a9a4c5990c054d1e1ee9254a68b057490e5343848a0d829a0c58b0bbe0c7a99fc36106754cee307922c89c717ac2714f1ba6763c6a99ec16d1b194cee1968f129a43057495b4c919922348299cc24b06ce0cea2a8c6230aa10a1e01f803b050d4cde0a892f0a61740d485d845702a24c2a99ac04700921552999c5a104e94cc60f686a78d4e1a12978c45725e14cbe0a791a28e071c0c225441d806200ac20e532d86ee3c6a995c02d006211d2994c19105ba1b0434652f98a324be2075c0eb02114aa615f92a8a64f100427041e9804600940f453258e221b12991c40121794c868908530a63f0da48ca531d847e0c8a90cd21926214c6e1a3823f26094c6638684748ea711b43888752a60b05449829317a1da0c8a98ac45f0c054c4e2d78666a62313a48d0414d896605321ccc025073248b2987c2c1004d4c3685190152617134c2c6c58d06454c262e184010b454c1e03f8162a60b05449694f0d9e1a05e47334ef1a17640d4778530381e6058a980d21d254640da97fd2d3233a064297ecf9d081e39b297dc1651da54be630e86d8a187487487e815b02ae430a97bc2370e494bd61f2839ca5a713a496952f388ae13ac978c3f509a54bbe1a3834512ad4bb61fb8428a5d71b3429452c789d24b1a974c6291c89097e04c85a904bd4b9e035806505654b967368db902f23c4a971c5a90e494b8611882b2a5bf06140c38f12a5bb079c29452db87ea135296ccb0506062cfa96bd191201a0cf296ac5190c3e07ac94252c78c0e0e5496392d388ae4b3a6d7ced31e0e059c6d752d182f605fc6b252cf87e2134a966cce701514b2e0bd817f1aa94b263388736a58f486c29852c587ee42f2961c0db0159499e2ca8424870f0e1c1d14f3184620c5a757c3e50741395676781711cb538a672a8e2902fa3aba2a9c6230aa53bf61b192669d9348b495c839c9d5f38a40b88eae9c773cc471d817d03023562714ce1702d638a272acefd1caa059476452399cc23b4c0b68dae877b01241de8026a293130c91c9148a32b18ac8ca52c1808a010c0d752bf871e11a295ec11d004d4aee261813f02960bd295cd22d00de0f9c0ef8536a45b14e491681dea56f0af41b2833ea56b0aa484a52b38c323012958c5bb07ee3ba421f8cd5246e109a85ec5c32179429612590a48ee30fdc7748cd50851163e1f8858f0e4a439c3968770a55f01fc05552ad85ca0a0c83a86cea55702e422252a9849207ec0e652a793822eb404c8a3288cf137c2708467080e009a952c1ff03994a8e232840509b94a861fd90fd0bfa168a94fc5bb088509ce1228272a53b08fc2d88448a5370d3c152823904b9252e1a8834f1295404e2d2851703aa08e41aa86670d56404a837c5bd04820aa414d906f04e5)))) (q (q (ReplayFast.packedGroup 6 0x42d427c474d84720a943a650b5923a24840aa81592136192c1fb85bb20c2093c85a4585831a27742838bef0b0a1a562758c168b0b27748918a4f0d2a0d4c2c24695a2461dc22c2c9dd2246293c5e192af269506360c689dc89a342ec3b784d1099e16142ec8658831b053c8918afb031a0fb41fa83f117de2f0c39d9279084e305c21483930c16115c07f84eb0d2a43320c6cc5515f6448c5278353233a2f0c60b860b08ae03fc27584d50e561cc4331870d0d821a443bc8475031a06441c9837b01224d848d38bef0bb64f728cec3530b5213b404c919d09a20df439686fb0d62106c12d8393039e07549a98c4ca33b13b4268919d031d42262d79088a39b14149128c3ea36b10141c8518f87ea4a428c1c60b01fe0b7289ac10915fe46d2891d12306ae3152891c9dd15f6192c60b80ff226a17b42fa85ff01d6448a89acafb13ba305c07f8245067a2bfc891c9dd15f609141a8908316720c4c1818e58a1a301fc01350cd89ce460c60b50698c924c5281ec1cf23013d762f085d9207a3d727fbc4eb27893fae0d58085035d3fa62d8853e9fcf0fec27884249fc7165c04080a70b993da62f585e509664332786c0d7051e4dda755cf0d1b6937ee27f85109a4b0fbc9f54d2387e216cc86391230e5909de12282769a13036c8ef443b8b4210ec1504cd38af2173a654c5bb09292e4e22b839509d211d25c8d2750b992e2e2f585e509412e1620091d903424a7a2acc3f109d2115c2d283950a2e21e484b913f0e5a1cac88a86fb0e4a1c347c4841b083216b423a821b07b6033409a85588dab0e5490c91808d3b1a7436a4b7d872a3fda5b9c5bd20b52d9e1fd84e492db463c4b6928927bd2d6e016803108ed2d2e04c8dac9577141494686e4932f189482147338ad6173a2acc7330ab1256e07f809925fd21e684b921b230121de21f871d87c20f1234cc4012071127e5c28b9316ce127c5b9869916fa11742828b910c1a49b43278b4b09ce425c4cb872b0e1a1c7443b80ff157521de23a860b15751c761c983950a462e2a34ccb851726127c5b9937309e62d2c9519145132e2e2c5b383a309de0e547fb850916b63f8c20092590a21127e5c88b850962189424f90431715127e5c98b6715762e1424f86990c1a2e4234cc6072296193c5a584e709e60e544cb8b7d01fe141c84b84570d2b4c64395469384924c22256c2b70c161d6a24fc49f170a2d6c5c98ee9017216ec1fb887909ee44bc0dd925e893f2e1425686930a2507d6091862d0b8602f41b49033035e1a5424f81fb03ea1a648e4895b0936022c1d98601053a1cfc17c4699829201c41f08444893f0da48f2849f251e0ee4126930e8d2b02f42e180dd275912b6349850d095a2e4c89384f309320f045be819d03362d6c2838dea8d2712c45c844ad969614342568b5b172613cc5be8b67132e13bc863872d222a2e4429186250c1a2e2c31e85571f1112b60de875110ee21e41e083b3095a01c22f3c401032e4a7a256c5bb26d61cea1e0c499033611121cfc01d0042058a179c6830d4a47c2093c075016102de30180f309b2058a059c37d06ea0dec0d98f871f563f1438e80b700d2030406d80d71b8a3fa46fd81ad00ea041473c813103721a4c34a85ef0ce602cc04e9069085e37ac2058fe5070a0e7c83840b783664b0438e82311fd2033c05b8feb07b2502473c82f3027a049a179c02d027206e434b85fb06220b842f384ad1d5611ac1798fe51ed2434401f91351fd902de1188d251a46052c05b8e79239a490c08340b782963fa406781b325821c74118802d026206e434986970d3217bca0580b719523f941e983c107d20f847f68fe71a12086c10a8f551ed209ac67143c199fa01c405f8037051e3d547b4820f007e433a05bd2c11bf606bc05b8deb07c2123c0388011078102de05b80b304fa01d466982b2a8171a6437986930bde052c7f48231085e502c6fd844501660f8403a807100663712a05c42f19523f941e9844ea813041481f81aa99a709bc6e2439f92820e7a64ac60d0c9d179e09881b90bce3252654c3e50072010c06b90fa8e3b1c742078e788e3b05940bc8edd1b8a12961379278824f3aac09381b3035e334c05e828f1ed21294654871d02f233546e24ca9819e3fa238ec0e1037232a4349846b0cfe3f94088871d08f245347f344a581c200f4016826f04d637147aa80cb02f2083c0dc8ca90d261a5c33f866d094a0442669c1b3035e3aac070812700ca34946919383056609bc13282951b8a3f9c065817919a61c72a03cf89072a486237cc0990b521be2a02cc5d2376144aa01c34f2141500605592af04a20cf2004c0090d12054a9ffd0a50bfe43bc85f53db88ba140c83951a180da06fa662c4ed234101de6628076a17f192c85f534d86a64d3296fc17925bd4c263249308a0b7192482d4cd7818e335a08bc057022d4e9630c93daa303181c8c053578c2e4e929a7c64726ad4a962cd934e9f13181c7c442bf857e4a92296c5a70a5943661ab90d8838f071c42d53fda0ae01c49fdc04308894fe69c180d7035d39fe73f8f2d1c6e061c6c753c385764f0c40251eb885210b48f583f923ce171a192c72b0e621b64873858b0649497e2e3925f0b994fde61484eb139940e605e9038a7bf18a49ef53f5868e0d0c4be5167868e459a9f9c24304054fc61a383431309) (q (ReplayFast.packedGroup 6 0x564231802703f607fc64a84f920c21f640a784530a820d0418089232702313430584d10abe2a7c54b8a7f13d603fc97981d51859134662884d113662fac51080ff03aa3902268c507270a134430b86ab18964a6c5264c51948230ec6f2929b0d5b1ab435b4c4d95a62be45768c3f8c2e4e1260bc3610a83063c31682bd06ca376c86081230982420c8cc85410bd618e424e4923a08218b415e83651bb6063c952860d2046118c88c92b702b2118401381ff03f6338c8608d97044e079c4b28335145e30545448c090c2e1f643b3890d0a0e2f3c95884f8921b1d3c9d18c9506c11f662b5907a8fa3429416182048e034d0c19c454f804a07fc1e1454182aa05640c7904106ca43041138333049e0ef49d14335824618b493d84b10ec617ac31e922320ad063e82083652182089c3ec890d0a82053c02f805d00c641041b290c1044e18b415e8ddb031e1f443c787a712b2183460b87890f7a1edc0ea85a724da4b1c3cf418f86ca430431682bd1bb641041138541029e153c77e890d02461c048ca806309624e1c0d987630bfa114c2f5801124f60f0c96283a703ce248c4ac83350c9e42fc27383ed09a61cb439890e30d224d5c0c7889c92471ad41b0470180ba47bc491883712b2183460b89110fe607543804c2da16a1caa486c05f20820d9486082270c5a0af46ed89650f6224344ac87f110660c643068c17120223ec467926d2092224260bc05f00ba003c95c454f86ca430482082270a9e1f6602f83188a9f0d94091800f20824304113820500ba18b480f8561270647bc258925b0ec51506007904106ca430411382bd0246429419f82050b42017400581b122b602fa19ac7d90fd600d41b2878906a203fc7328335204620043c482bd06ca25943f8814f08a641040f381230c5a0d843f9926d24f618f43f2854f0aae4b3c3fe872d21c6150219ac36521824104091851b254a0cd43fb8039006a20043ec87890fd603fc6498c850a4a327431d9142978715d42bb8070970f17942f586d0967313cc64a4afba00238342198ffc954716ec024804307ee1102527d0bd216527761f0843e88cf4a8c81b8466923f15842a8491b806e34f23a3c23921c11b8630d85288da3011402484a08ccb012492846218b6e0aec31081eb12da1d043a390150cca1b44402908d2115196e7e18dc3030a39da2ecc2b924c9116e3b99015241d116615b860b06064a12141c5b1050510e630c93e287e706cc897439988ae182c9dc434d81fe39f217bc2f703460bea193c3f527b61b8421c42e782f236ca12fc50508ba4f8c8c683270ee643e20e8c45d25b5025662a85d9187e025488e85d9187e02541fd8c5509ea4dc204acc5513ba0e6438886fd05ce2e1c48f891b17862bec15c834b04be0c7c36e86db222a1b0460b84ef0c1603fc16c82dd04320d343088c4d0b4a0e540e88f8908ea11dc1ee845508b2116c09d84ab24aa1c6c04a865b07e6106a1a6c2e7170e2bec15c8c170c1627741a5825f063e1b6c36080ff05ba073c16c8bc309de176461f83990e220c0c59c834d08ea11dc22a84a3253230b21a6c393072a0d3212fc25f05ce2e1c11f8aa2869b14e4626425f93ba2f0c527809905ce2e1c1a6823b07321a3c60b84ef15f6483c07f86dd03261ac41be825e97df155c3b4496d8c3a4222490c6492692139248ec3ef27d61dda34ac61f278517661738b8713ba05446a48c2d1242247477d8c510c522bec8d286db21ce1b343bd85d927ba2fbc1df85bf0aaa079c294896c8bb317646d182e7170e27741cc866302a21a542674efb8c2e14641738b8713ba054457d82b9234a1b6c60b8ec788ae455a6d1c50717de35246168921123a185c30d8c5112db2ce41df91b10b7e25b48898403880602ec223458d8a0a186422e834702a213549f1858c9a9327741cc866305ce2e1c0a886950dc92d2e28e851b0af1138e88e83fb09ea138a1ccc2e7170e0e6436f8afb087a2a8e9cf8aa287331b7c52782e7170e483c57d4283900a07ac6a4828285870b0c127833e85cf063417391a316722bec181831306ce448c5278921123a27749ff85bd17864e6c5a542e7a246293c5518239054a43342da82e706ca2ce430d8afb056e0c0c95681eb18a20e641bf86eb0d624a6c4a08c4c87332a8c17383651672448c5278afb0b6a08e4181861b054a0adc95681eb18a216e42e68f6d15460b9c1b28b3913ba192c0c69123149e0a9430d831315f60c0c2da8239056e4ab40f58c510a3a16e41cc8da302ca4b9c367810b1aa9368e7618d710d9f339c053439985ce0d9459c8aa315f60c0c4ee9123149e0c4c152818d02f2059c7618e1925ce042a173d123149e2a8c152818d13ba0b9c1898297256e4b848f782511d8e3bec82881671b450b9e57d8aa3219a448c52782a5031a0e6436786eb0eee467461690c116720adc181861b05ce0dfc08681b3035546765518921123a18648e691ac8733315457d89dd154616d48669123149e0a9411c818d1242247435890752536097c1418c4d1786079c3088941073231440f58b39256e0bd4128824f25793db6551818d09822ce48fd90cd2246293c1528afb06260c0c7b68c55250e411c79e81d5189943368918a4f069e2bea85ac6c105bd06360c6815d187d3c0e1fc90be8b0b36b472d81791e050636263818d0a0e14145f78c2d0b0a) (ReplayFast.packedGroup 6 0x346a03cc07706f6340a03bc07719ee334468d811319d601dc67b8211016a1a6c0a4803f027a00b40cc8cb1033a067c6508c7b025245a466b4077816a1a6c0898ceb029204f4339802d00ee31ec03c8c6b00ea038c66381471a36040404e809b1896095469681e1077a337413e820f20d606742858127194234ac9418678820305b40cc8cb081c701dc63d807918d601d405a869b022633ac0a4803f027a19cc0168131040e05e466e820f0cda1a5c0dc407980ee31ec11880b50d36044c6758149007e04f401685910b36146c29085e9237e036c66e820f01c609bc25282b3196209f415080790202331c098866d0cf202c2080c147037e46cc1b3914b06bd038e290851b237e337403b8231022633ac05a869b0cfa16442cd8d1305a631c412a923100fe32c4071816f020204c40948cc719420ef439a82a080ef02d433e8043249a33740f68cc7026201dc019807d2136037c3418d1305a605ec0804077805a044c67580b50d36493466e820f027a00fc0f68c6b03de344c0f88255000a01dc1ae832d1a3507c611882911a3507b608981ec83df096463841ed828e08c463f8310829334a428d852101a203240668cf718f631ac34191bf0d4a344c66e825518e102d605a81139b460bb468d40b5805a33ac01f8113016a32840948149027a19a469480d1019e33dc66381c38462338209ec3cb0a36147410a8d28816b346c05a8c6b08820f7205ac6771a3607c41858cf707a20f2c03180b5027a044c798804519d600fc351802d0a3614848df8cdd0386083c0f78bc31a6214f469383e11a5634a409a81ed0cd1110633b81f10186049a1e8c0b5046204f40228071033a069c0198cc718f631ac3698126816b147428f806901ae036c63d8d2918d602d421784331a910c2e151874483e3346c67581f119ee0a041ee421587b22b24695863b19d907c668d82310e6907b606780c9198e066c63d411382260bbc68d41498a3614841078211042a337467b8d310fa246fc0a48c6a82270b843408ca1025203840898d2f03af11e428e851f08fa120c695871d1a4d052668980910bd219441ba8cc7028e037492690d7192e337412c82d30fb6481a028cf6d00a2447a047c30b0d3a075a028c2330be217a4028806d00be015c6888b4a80a30c042c8859900a20f440218049191234a463d84411096349a028c30102923a1c66e81c315b20374047827d042616442cc83e307d234a46938d2b03da31ac02880c918f601f421f80be80a300fc0289255221e1aa40f841ed807e19740f686a124aa443c0f8c3ad03e10f4611980dd0be217a45a58641240e149c3274149846617c428e851f0bd20f2c5a58641029234a41e78d2723b612c483541ed819a34a2047c6a707a207b401a8213007e16642cd851b0a420b8c6508d1b008a039c84d8f6d034e068c0478cc718f632c48df81370da6326c56c916887a30c041e88ca105c61a9a1e8c3cb0be217a41e88d3118a219044b28d29079e349a369c0c507bb069c63d41ed83da0dec66343d187960f741e889651a4d07b66318f6d192604cc1098cdd03860b440f686a10da60c2a353c21318c633740e181ed0d421b4c1bd8cc70d4e39dc6498133061539de6318cdd06f6331c3538213038607b435086d3207e3284096830a8d4f0b44353814119251a9e6318cdd05a2324c0e1903f020e328406f82e3025a39dc353810e9edb0b8c650819d1a353a1e3e8836f1a251a9603e92308d0701f405342078fa20784689825502fe026a003cc7b0186024401d80071a363db40d18199194234bc66380e10256324c74386790d4a1a0c1038cea9d0f01d46728d288d0700ac34181051a051a0e34185f10bfe17dc28e85e904260b8c0f8866d022a0f2c23c83ab1d0e349a7b6c0df1962038c0728c93194200d402291049cef084c17181ec840f346c06f80910a3a148402382071b4639dc0308d0319ee44140cc8377198d3bee2f885e90c7e19040a28bc29cef14742908225040d34f669e80470b22166c1b390ff1a7b17fc69e4e0d806a148428f808501d2009a6f2c32d06b9376e0a485269b87142c32043dd87ae0f746954da38a3a148491a4d498786349a69eccf9214933366668c8299f305540ac909a921b243467c4ce3884e13fa670c147062133461be8cc681a71cec0694c9d81ba47ba64cc52d2756483a643c0db18db33f48284c6187d231461198b4a83c3146c29081e0989b3384630841319b9312e63584151a5130b606d85cc982f319468984131a2d2a7e1148204949b342c1bd8cd093d717c42f4864092cb147428f848f0789256605d8442924734cc693841318d92436643846b19ed1f662f885fd0bfe17dc2f4819d0332446a3e8c51b0a4209ac0f0c22b03c101de6638c6b1962032c09880768a8303bc64c43358962466a0ffc5970b9106361b2833520824304113831903fe1d440c6425184a2056495b43bd81ba4b820ffc3652182050c0a5818f2082089c31682bd1bb6048c19f87d10242094431681ff077a4eba19ac18f20820d948608227057a25946cb854112b2042c3ec833513be2bf492b84fb01fe39da3ecc54106ca25640c782bd1b2e43048208c19044e0cd22a0c3652082430411384d109ce2432268c18f057a18b41b28ddb182e183488c92a50c96410486082271b2e0cd44b281e719c6042c81192b708c2))) (q (q (ReplayFast.packedGroup 6 0x174031818f006600dc936888b0f4e02646cc425d84ba0a6218bc2990072148c18b43198c46158431e43178d6a1fda14cc033006e0c5c18c893d0c8e237445088010856090413c8005053224241a086f50f9221f422b8841117e13ac0a882b90a0e133a18cc93d08ea018402f88410632075401a803711ba0d3c21d866910fa1f2407f8e3d0a820d8c720466984aa3f7a215c033007210aa23ac441125510ae1fd84f5085510ee46e8035006e19cc71f4317927a1104495843b08ea23741ca806100be0c5c01b80390a8221040ea8f4088eb2374030805f00ba018c0c786690ced0b2e02f805d00c2018c3de87b10f1e145c1ca8457212e13a443c872b0e1a1b6416584748cef110449588411212181c1ca8457212e13a4395870d08ea19ce07f87c88cd319cc33484ef0f9119ce27980948cd3110401a803912561f241ca8e7d01fe210216bc2d7201d17be28b87148a9b3bac1698f008a8321041818856899f48fc26745279c6a4cf475d44c59aae38b40b38e1a88771ad440043dd875a41fa17ec8750882220214cc35707b9097601c8522831f0bf421d829900e2063c99188cf0a0a232212cc5170cce1aac12e418f85fa02f41b4829900e233f46838123206606bc0c78259037d0bf621d829900e2478c14c807100220da426281230bde149c83e83c305fa150468e44c588760a6403888a70a12232221dc369053201c4008843b024615342938669098a15041e1907d0a7b14f447d466980220da409185ef0a4e12c418c465d8c0e33d20c7c18f02c517be31682f905ea180410083c30941153614c80710876063c1b48cfd1a0e02f4819854d04b2058a2a6c43b053201c405e8369024627e40d7454185fa080431d82f48a7b141c45945278c5a048c24d937b0c024c7a21dc29900e200cc01c843b0a4e15049b0853d006600e49b08509115e3f9c45945418a0a14244489323110d149e446803300724d8429e88e31fce239a21dc29900e210ec2939323088223dc22085091185149e293853d11c61424457453d8a0a1532293c55d017a00441e2844488770a64038801108760f142938541053201c429e88e30a9b141c4554541853201c421d8011078a1a6429e88ab11d623bc1f783950b4a1ad43f6854126261cdc807882e8a8308dc11d8d2110cd14f614c807106d2142445c83950d6a1f9c01b8039104e07547a74527817a111221dc369002217048028201252e10ec85e44c9872a403a220c61126a10f761208c6e85ff011c02286010be60bfa1e8c047008616842ca82a08533011c0218045077a0f441b4829905ea06bc91382a3060206cc0a783dd115a1414458815d0f4621841a3837f0dce40548d2882887bb142428388e911ca23e459c88f287a3012402380450c5a1284300836905fd0ef602493fa851b3ffc146854b004a081204ec09d08661c0a1d7c3df27dd0c2e0aa82c521490bb61478295193e1534043427d8c8e441a12cd01d02464a6405e9078842b099c8b0420f933218344cd42078a022d9c27d41f183e23fd42198ff083e310dc21a8fee83df09bc1b041ed800e0e4c648409b8066148428f809a83c311ac64041d787060eba087d331021d06e64dc89bf075a26b20a4c0e5095104f602b81be824f30043ca40e78b2216642214007800e164407385c68227115423a41018b2231442e6405180a234ec2198d3681db493c076847b08fa328a076cd3509063292074c04501de01e2073c51b0a3e479a071c4e70a19014621a84371a65001e07180510a22001a028c0e30b3210946968051192617a4076864f1781038e0718cc71a3606740738cb1000e038c663850b1a5634a41ec8d2f1942075c09781010d0e1b8c25540e781c6331c0cc8d1a81c7014464980e3196248ac07340e39a5e038c073c1b30a26001a071c051192640fc6648d291942006c06781d7196a05a40b38d1318d60df40538cf6816b17c42fe80450092127204dc04322e902468de9050800f16642fe8d2f000e34b426e80911962132404d8c6b02ea273a04dc0070b32026c21282f081370144649903f0122014464980e7035102462cc85fd000e13746978051192617c42c8809b012231ac52c804500921b44650844703ae24e4472409180a2324c04d80910b32001c2158c7b1a5a34bc2c88d290886312c21a8b9c8137010c70640079a5e014464985f10bfa17fc2f48d2901c6331c06780071962248404d8ca10256075c0808cb50d0e059c3718c6b016a34ac66484fb081e006c00292311971026e028903f1925001e0718cc71a5234bc0288c93006a03a49158d2b0272026c05a871b0bde19fc00380450a82426c63d807319c9001e695813900a2324c07485f10bfa328424d923d022a23a417080791c1a001a071cd291a5e014464985f10b2216642fe851d0a3e05040df806901aa038c63d8443196210d41e181951a4e1284650848317b1001e0038c6a81c7014464985f10bfa17fc2f4814f1242038a080c0e503ae0442073c14101b206fa071c59923f213ec27c801b000a109c3639050816b34a4697805119260f6425581d70136039c650409b9a5e014464980350b22166428e851f08f2075c23d8ca11a4e01141e48959213501e6290851f0066434203bc225051e429a028c05100f2331a028c0771a0604cc28e852100a233dc03b83791a0501460288ceb0e92) (ReplayFast.packedGroup 6 0xb0409045718c0e1d4a2b1c4ed25fd0b6615c82d88ab3182c8d34555a65a3e122a0c649254114f600583e90466442a1c4c38923cd057e005815f21b913466c68f2708263c8223bc049008a117c93943779f1a3c941bb8fb488eb425c90d8f8888df0aa466a4441a1721cec11985bb07ee4bb421280db0726001c85490bf056510ee0038c690826347a215c5650e4d10362928ade861b0c348e94403801617cc31e926b046a457a1edc2f523120be21b1c0bd0b860d9c8a042fd8016170c31483bf0aaa40e420181fd215a444c08f84a08593185c6224283a43a0bc213fc3d307b63fca12cc00b02be41a212bcf49242e3f32011c01f0046058a102c247014609d2088c12f022107c623b85d308dd018e005807121f608cc31f40618ad6022202fd16721da4b3a02ec38b23b5014e17c874905f500e62dc85630b8d00de2d08426806b37a41408f58806705e40b28d6e805308fc14140118c124612007c1eb12d900360f88dff1c0210c46fe400b80a600441b1800f001a00a4005881324da202a014c00f06c6014c220891124da2262006c00f06c6014c469926d1115002e014860900a60d8c007825712e2017c02e8035001a002c01987b7112606fc43780ff0856491447d816306f6054470a40338052182428b805306c6183400782570ca20d0464a84e712e249b42a0879f10be115c0a887850572133c36d86570db1003e00788d30052014c22089110c12017c02e81bf0f6e00444098363006a00e41ca904901fe1fcc718897106f64914437400f80a60d8c64a84f309ce41b41a080290882004402f805d00c2018c00788170f1a203c4088609209203fc3ea8b9312e21c249858808801f014c1b18c9509e618340148441002200d4019800d001600e400787b11202233c07f8609072a41246ad8e730fe225c40b1886b06d6387c922862702ce0c046e18e30801f16d41b18053192a139c22083f1001e235c3d385170b4a14f43f5897108ea2192007c3f10b6a014c1b18c9509e641b41a0840b0c1a00a40088035001e00e4030860b006e465c724874f040a096407f82fd072a0b24726827f1ca50bf60088e4900a611043fb82a508750b261f885170b4a2e4c388866a84b316d4014805308821e243de8239054a169c12c403788ae00a430583f10b6a0d8c029906d06821104006800b02c61d3c01b87bd0f861e7428b85a50c2e08fc15c8570806f003c0308011040a115c30583f10b6a00d40198037007203fc98d82fd093e145c2d283951726185c70f8d5b1c86393438787090e26059c39286710dda09fc164837e86c700a40298441002200d401c881b0f920254495835109a2228446e839509de412407f88011cfa399c1ab84f306c621f2014c02910810d8e11f9305121100a60298029104a134441b40298052014c0088c9506c61f5472487f30e9e16d439d84f30ffa1f9c3f587f10c2e141c896436380a641b41a08c9506c6169428b801112e2201c41b8793104616d4279823f0b1e20ca1b1c053088220ea014c0530882095412b80291075095e0088e4900a618340198039192a1d3c27382571126245c21593610c2e234c47d825d1165095e27380532296150439d888b113a115c61f88868053014c008805f00ba0184031906d068200a412b82a50f1a19844074257802209547248033006e00e479c83631b2500a60298c95081a004412a8e4900a600a415282570efe204c39d84f3101e203440886070a0e1562206c011100e017c02e806100c61e3c11c85b50b4e145c00882551c9200cc01c934d01321aac6d28667081a369a029c053127919a62dd895e8b0f08fc9b7457b89d6431a2a0c4f709e6224229ec3f1013216a411c8517202619ac41686fd26bd134627b88a4869b0e541a6447582a2412a21dc035006620ec3de88d7113203fc04c8d5286c70e5404c87a6862f136c0b142998b72247a12ec4572709063e3b786be80230a64029818f0532017c02e8035006600dc01c84410c1a0044215926d11f6244464a865108ae1ad49b0860709ce0d043f9853d116606fc3db90730e561b0441b81d501fe389c1bd82de80230a643068441031e1ad464a865109ce097444c88930fca13cc44884570022212430d9385110e42e42ab8675104900463cf87e50882226414c860d031e00d40068011006e189c412835903aa03fc64284d108d2258212ec2990c1a19441a08c9509ce1ad4220818f00be0174006801100c2018c12e831709e60d648d1814f09a211a44b38007072a1fdc41d87bd12b6240a18bc6b508820c5c0c7425d8532325435a8441031e097427983178f6e24443f99049106d097614c8c9504ba0c5c27c82990c4a183402f84b1066a491c32043178532325427386b50882063c42788eb0fda238c30d85a508ae4e143d588ab013242e42ab940684bb1ad4220818f04ba1fc448087b1209220ca12ec6190532325427386b50882063c28283f1212e1cb437d825d0f2e1f7c42982cb8b52435212ec18f212e1cac360872d0df60fc435a8029225a161c2bd825d062e1df4303855884bb0a643068651068232542738441031e097441d91a90f7909760c7860721aa0b2a0c7c8e104ba235c35a87eb031e213414c88d324da222c3d38099105a017c019803700c2075418183111b29063e469825d11ae0a6441686b50fd60754470806100be)) (q (ReplayFast.packedGroup 6 0x194c41f860b005e00b41a0835710f60ae416e86c3222a46048a289288327096c16d926d0c1a14640188007005600bc64a865109ce13cc1a081930fc61e1c3f783cd0322115c3fa87e10fae182c30b92210fba189c4b38523036714d48ac41938c1a19441a08c9509e6139c936802b005e00c4016897108e620c43d788690c160ae416e86c50d1e1c440c981f103664f4a239c341005e00b4239879b0afe1e42239c341005600bc0c8885d079a21cc030856b04d6173a0c8c02b005a0544265858303210b6e12d860d005600bc01687e912e23254328882b10c6139c279834105721e94466815109964ca212dc47324da325483684e709e60d042c08c9509e6139c936802f0062096c447845705b6225c30385a70a62448499542dba086013c30a93851109096e8368341192a13cc273802f0062096c3d786610df223fc36090430c4e214416d883084b716a48368341192a139c015802f00624c441e686f70dfe42ec359909704b60a8c39d8505218e22dc4cb88a88b0300ac0178031005a22243d288cd0b52331437f86910d66064c1be825a88e749b40158031096211cc46388890b52325427384f30f4a23341f8845d198a1bdc28290bb099911ce251802f006200b423986070b4e14c439e871103e2139c64a4473a4da11cc251802f006200b444b8c9520da139c1a081f10f7614fe38686f888e7128c015802f006200b48a2904709ce0d040f8870f0d62096c15187328097098449d804b094612c446f88f50c3a11cc401853f125a013c46083ad0a1241fc38c87790ad6171c8d685bd103914fe46f802f0062181c2d3853122421602239c2610f0611cc29786c7055e173a297c2b10b9d11ce3c184bb083a230446f84b111ea115425185570ba510767a8804d8f7a42e2025c93b04c2013446f893b0f0611cc027804b1ea2144c85c81bb0f79012e4968607006200bc40185a70a621cf438886fd11ea24ec217867d2562139c451804b083911ce22a86170a3200bc018802d009e24b442186072172155c29787370e7a1c1c33887110eaa0ae40898473074e21fc273847b0cd21104485887911450136460853f11ea013442c88df274a1dd4360884305b700bc0168303056e182c16d404d9182098429f88f5009a189c2d7860f0c7916be421861d0c860c042d785c70b7a207428491ac8b5f24b4304802f005a16ba29fc04d04c2230431290430c8633fc49688df060217ac3028617108614fc3b188588b5f1dd436082df06a21f3a29fc02f005a0adc16d86c30d7e44543b7918127ba228c93f890a809b15ac49685571182098434687370ede1c1c3b488f50c4a013442c81230baa0f8c93d404d8ed223d42d7861f0a7e0e9c02693dd12151a362ab802f006214bc30388de8d1706ec0de80708bab048c9bd45d38b5a0eb42848716809f15ac85c404d8c4a25ba025c04b009a013c5ad84ab0e421bcc2274581806200b425184b108e6115447a457f857215fa130c93504c2241448a84f3192a24ca16ac2b9005600bc016920f0dba1b6c35886c104b60de416a426184c2236427587c084c309843e0457f88ae182c995932505b90a7601780310c1214c2130c26106a220f2130c02b005a09842c0857f053a127c0a881910d1642ec81a904c853b098414e87fb0b52226c49a85a7124e18448a58914853b24d4015802d06ae46dc328814f0c0a0a722c1c68d08ae1c34995426184c22364305883c899717542e9802b005a05440c88ef10d150986015802d04c20a760c8868d0e1a236422b932a84c31f6445d814f02a2127c017826110aa160c476829d0eea1b048ea883c853b186c0a78935005600bc14e84cb0e7623648db82a326561fec38786b104b50a763c091ad103224541b3829c8b07053c0a8849f04c2215430d802f08ba14143f286590b06488441e47e5806200b43ba870d02262362130c935005600bc8d184c1256e063440c8357046e23b42da87fb04c2186428293930cb11f660a8849f0fb221540c688ed0fbf11743edc61927091f6630d938508ae23623eac70d0d824cac2f082dc8efb19241fd84f123861df2104c209041601bc01283c28017002c77d47d1801634f23e4c00b19f11f0e00587d88f7b002c5e1466580161992233c00b08cd07d600581f48f6f002c9ff47b180164ff23d5c00b22f91e9e00591468f3f002c96b479d80164fa23cbc00b261d1e5600590368f27002c9da478d80164e9a3c4c00b25491dfe00590c28efb002c980476d80164892378c00b0de11d4e00590fa8e87002c909473f80164642393c00b11691c96005900c8e2b002c8184713801645e2381c00b23911bd600591128dcf002c88d46e38016441236ac00b21391b4e0058e808d8f002c67946b580163442355c00b22151aa6005873e8d4f002c87746a5801642b2351c00b213d1a86005909a8d3b002c3b6469b8016417a34bc00b20ad009e005802680e3002c03846878b6a19d2341c5f50c810bf60f582fc8d03023420442fd92da1d0c9d2429d801616ec17e81f5217a02f42d0829d0542111415582ad0766413c0dd811b035d19f6258850c8cef145c30482b70eb50bb60dd8eee80ef01dc17643278a060c9a12fc61904bd19d630c8aba8ce716d47ae466b87ee437a333c6071725163e2d29406879b169436a42d98c160b620ebc3cd03ad0b0628f8f028243) (ReplayFast.packedGroup 6 0x2314262482f84de4b0a293c0d700c513162628526905b4cfc1af481982fa060c0b58e1a90233ab47dc8f6b1c0e00060968000901b4a4c413417f82fe20346dc81671db1062e0bb818b1ad905fe0b4818302fd1ffe40887fe8067206401981671aa520ae0b281791af1209e2cc84248daf48bc16286d68ff317fc2fe87f8904b090c34e482382de3aea3f7c5ff133a1fba40ed22f004d0b8e02d8057097d0006171800080d701bc035406580d20194261406b80d6130a40dc4d909f51ae609f8124898b1d7c71181671ac10a0635c8281098a4d6c70a48198066385a40bcd7102f23862409c15116b920469688dbd02f239c2407c16502ce3592406c18102d635ca405c233019505fe0bf8d7a901336340b98eba84f3166c13c480781e60cb49d9480384ce168a400c8071002200c6a7818b1c69201e403817f02f6060c6b04807a5ca05f40c08d569007062496f8d8c9003361496f8e2c8fff3c5c71c81851b2104ae77281651d0904a609581288ffb0f841e3473782da362a295c30316390b36304852b279a1cda09bc1371c4e38ac1668e2c8ff73ca46ef84371e4500c601680310056356a094c1291c1e04b4715427f879e09fa0f4c1e907851fe607a86a083d3147c0f4454d807a15323fbc443078b11141ff83c48dff00f437f47e5819e1f92095c13102551fd619486028dff010401f8e8e8a9b00fc01d8dd2859f011c1128070826f153416782d11dd904a6099813102523a2a065c0430dfd030e06580c3019a03246a240c39b16030c6ef40cb8196033c0628d4a825704dc0958e1086e70dcc77c47f38b824cd23f8c1291d311bbe02483df00e1039607286ee824b03bc0924385870a009a3f7ccab1976320c2cd8cbf067a0b3c0b78973068a00149f8467b8b32109a0ebc43319be19ec0eb421d807e00ec6ec4217843a3de410b8f44843b086410e8f3a8fdb04fc33247eb851e089410146d7a2d6009a35cc28102fe1ae21a2c94512e60d144a144c582de05cc6a742818dae1312000c28100011fa61bd837d1c9d1f9e65b8d9c8fcb03146f947e382c646d401347e18d460e4401347dd8962144a3ecc60b233d1f5e1ab90988fab17049a747cf84ca0a52299c42323bd071e29981c70f830e24301479188aa1e423ddc39326751e962ab865c8f37115432e425f82a2097a3c8c4ef0cb91e1e27984de8f07276c8a589a68f03181c30589808edf387475a81791ae91c8628290968037007400d44179e3e105c6c547199daa38941688ebe8e2f05ac0b28e828cfb19f4520470f938e14144e746f785721bda384d2ab0f611c1e0b681671c5d1bfe06b80708df31be46e38d6302e235f237cc6f91dc6061c71246f982da05d474142c7808a011c17a401b80360b1a37bc2b716151b7e023822900e11b1615c845702a23bc416a43af875e10fa359c60720564b4a348c0f30c06454c0b1468f88ba115c515468d830a05fc71b467d8a0a28e21a4c65f27b90bce2828507135d0b9e1738d871e16061471742e785ce05ec17942d786920b5a33ccdbb1cde05e478a46619f9639bc2358fd68bab00446df900e8ba718949be863c8b5f0c0486d42e583ce186c172458382a2463a16bc2b91932483c2ab86dd0db6190c88a86c106020b5a2c0ccfd1a0e058a2bfc06f00d612fa292cfe51fda14947aa45358b6619649d282dd0c362ca20f8c73d0e2207c21ebc52507ae156a298cf471f260b4473242e785ce39920e5c1cb0b450b6e52a8a5705b6292a18fc2b906860c7a16dd06d05b6282c4a989f706823254306926d09e628545218a310a6228ec2828619212e1cac33186c10ef246a48d68a0313da1e2418590bf257e259a298ca31192a13cc52182db141614c44a942db8a6a290c525926d142a28c416d89528a6b32542798a4a85b713ac0a883470e5e28ec22b87f925a64c6c02f866313da280c16d850703ea288a298c4eb08ae14c41a089f7031a280c30d82b7060646a49c283990d7e288c28c86c914a61b840f390aa8a6327dc298818d140514c61a880ff0c360adc18183991916103c67d44cb80ca0c42162c2c502aa0ce2256ce6f05a23d32179ce2f02fe3562120c1851b0508461018227045218fa100c395224a460208ec2010239044612093f2821f04bc2558d0d022102c628d860f0c05000e23a9155227d000610882f30cf202c40008003021d09360a29100823b16fc94583bb017a0da4150824d04921e5c013811d263d11ce1f884ed09991106256877285b71de436f83210bc20b6a191c35721721cec11982b301ae3ba216ec5ad1f150b6e26783230bb643e216ac7090d7e182c07f82d9242211c214ed31725e1098632385b90b45096e7f58796832708cc1128e44832300ac0178031005a391c6a884231c85012e130804b0326236c130804b0326096c483829d0ffe00ac0178191113e13a41e689290c22411c8cb834105a9064684c834106ae1f1c43d84eb03210b563e3819110f50a7612d8907005600bc14e889f079a24a416e9046853b13dc84c9145068220fc49482d50b4e0a7443d8737088242ec3e3857b1179096e279825b0ffe0b6c44f865305bb0d040178031005a20fc3e3860b09de1f5437c42dba43e0d0416a934510f50b5616a883e84b7185c28c802f005a20fc305825b113e49fc4788455243e0d041ab887b0572178c16e425b89e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5946be47e98b721e4e0d38cd28aab007495480be8203164408085c6888f4db457e435b8296435a12cc5551f51078e2dd8446834f0fa42e740638c4a078c2fe86d100c5030646a8913072a2252031c1e300c6030400285990bfa17fc2f4862506b20964272415f8b321c9c18a40c180c6078c92084b503c6330c2c885990bd212dc31284f90f261732031c1e30bfa189436884b503c612dc3f4806302be0d6c3a24063a4ae1fa425a81e30b3617fc2f484b70c4a11e43a2911706b6018c41b8ccf0f920cfc06081a71966329c4258cb48fd314040f184b5198612dc31285990bd21d143c9d22900c51a4629385cc83c712dc31284b503c61a443f4860d20d21fd41ac83290f251fd623b82f88fd31a440f184b7096a1fa40ae886e816702cc78e469183c6211c3fa91170c4a183425b84b50a4e1a42423cc19124a31043fa84b5096e078c57e860b05f2063459d861b14a2115c1a088470b76407c65e8f5b2142313a423c7f5031a2cec30d845717e2495c9c247f583c612dc25a911706b20abc15882f90196341c67e8045108d1a4632581f10d22122c3fa487585f20d82437c45f0c96424423b87250b2a48142e3486388ae40b2348c64b0d210a760a8829c90af0aac15680708fd311dc1adc35b05f30abc158807084b7096c17c46c59e6e3dec1bd8efe8bc30fbc80945af8c76173a22cc3930a45078e0f1864b08b2117c0ae909108ee1c94431445983c6063422c8c190e762f3c39c8357121e30245908a2f182a17341fa85bd0e9a2a2222cc1e3031a18941a084a308b20d5c39c83210e7616bc5f68b1b17c62fac5698a210a32185c22b8607214116be1908c9509ce178459789cf15da290461d85cd109e16f436185af152d178622b90c70e561c3436085c9166e262c5578a010c0e17822e4c61b270911660f185c9031a2cec5f88c410c36407c84a845718a62a9428c81eb08b22bf22e4c7391882141c92b90c70cc61de416e8c528b5f1ac494d43218ad6423a0f8c1af065a06a20f1c4b70c4a12d41ae860d2376078c9c4906908ee172442b81f1179e18943069069056a191c9c4873906822d944878c1517560fbc1ac8583062a461c0a7929d151107c69c482b5192a139c1a084a303e21b142e785570c76160c18a814f06421b7488a8f8913b22bdc07f85ae8d8b128c9c48c9509ce0ad40f883411346173c563863b01fe160c18a814f0b5f1fa45c641f1992a139c4ca8b4910d22e0c2e78ab90aae03fc0f88f888b0716542e641e386ba1ce464a84e703c62d946048c150b061cec5e745838c2e4f743b990a30b0626f20f1c35d192a139c312860d096e0d040f1873b13662f8c5ab86c515a5078e39c8c9509ce1834312834109f2102c4378783139e23f42e685bd152e0d640f185af15d921ce18092448f07115c86393850e62176c30b90e7064205443c1486f8e7232542738b79093e21ae22b8c3e8b5f03fc30585af248921a69ae8b4890cf48042e645c98b76100442885c883c715ac3de80a503c632ba2e4c7bd0b91215e31280610a46215c4214865808a06a2431d20527ad1e4e23b879290c3405c8d645e181fe075423885e12305078e900859703c609d22acc2b70ab1217e3cb836a8b8317049814691835e06b4960848b0246208c34845278086149a42ec3b9004d216621a84311bb90bde31684a10c020bdc0d4428985120a4c2d141a7808a047c0d386e290af047c0918d0490ab0c5480c8407017d214e9de84fa8f87335493081b0891343dc22241e9891207a21e7c79705f102761e7809c8d67067c3e142cb89de0b2a18bc4e90d650236046831690a316ec86f428d84660a32427c3512351213631d923284c3147413045738b7644a219ac22d03bd0866312833483bb15cc0ee409d819a0272047c219011d1e9e31487a68f3b3d443ce484b82d6059c63940ef835e4b04077802690930a6c07d4843a2b2449c25042098a960822420c64706ae21040b1483b8c9645fa411c64b06621f2430143f9a28a0f941fc9354903f10c421a8dce89a33c5479681891c6d0bce17989b10a12271220bc4170a0e14145ef441797ce142461344118a3e14742cc859110ed060e5dd8505176506062688411082d033e41d80cf02d606046be40cf9d7a05d46c740c5819e03147044169903e05a475e81831dc505a60b481771e59207e78a8edb02d63f6240cc843103e206471a81691c45206640c81771c29207e421881f02f6208a421c8431c5a20647364843903e3c4c0b28ed88e2f210c38b8ebd02e238da38bc71702fa3892421cee31d060594796483b9b8e3b8c0b38f2c8ebf49e440044c5898a1d7c41d8d6d030e385241dc17502e2353a0eec1dd011110de21b8ff8825704ac7974817936e2f542758be886e70dcc40b482b8c9e0d7240bc83b1df1054e18d8152886f10dc7034737902e059c0b28d54882b1054710882b1d71105620a882b02ce357a20ac7371c65104620a84111b11210600280f2907f019c188481f831220640b88eb287f310b48a2842907f20e823fcc0a30ff209a613485a2806700cc40f483d8bd217fc2fe86e68ebf1d7c262816b030235321a9c24304e90d161a293f1128a0d4c4f741118222088c13a48119f1e20440638e0690770dd41b78ef68cab183432a480982fe2024789481190223e3a41bc0db00c520ce2fa80f49063) (q (ReplayFast.packedGroup 6 0x32dc2bf80c520da325427c80cf056616f4814813f19e212fa067c647000a09bc13291bb0fea41842c940c58afe32dc0208031034e1f9c64a84f9018a0acc2de92c519e232dc17181a70ea601043f38031018a164c526857f196e0acc2de8c9509f2033c31785c6819f16f43068647019e03cc98182c108d1031664a84f920da12943068647055225c4002826504d6008c83080611d5e03149008cf0818b15fc65b82e3097e1d4c09f80c503024fe42ca8627100d060e15782f9019621920c0d3f902d30cb41b540cfa0da183441d8358808300c40d387e7008232dc27d9257019e164c0b492ed1062060c126840f03020dec6d741698afe05a409f8145035606a440c826f052105a62bf8cb70cca22cc2b982f0819f033c0b4871704de0514048416781b6013404fcaa31231010601881a70fce13ec92b922b11060102039d27901b6477c55182f8808339fc7968e83094a05ec7ec4037895a3e7a018c1a70c920b8c65b857f006226f401b860d20da22fc04f89c70c32128c44f89b3274a1d3c3ba89db21d60f7201bc9df006315fc65b82e30c92069c3f38037040e0104306906d117e01cc018809f8b7610043ae90bd056501ce8db8725214a0aca018c7e7034e0b8c65b857f006e081c02084e30e9e1ff4836882f0c1a22fc324828b0c0217cc8dd846509ae10543fa92f50b1a00c4144837680631fd483683410c1a22fc32482a305660954132875d04d616ac2e2863f04fe0c041f291650e6a1bfc0e681a90d3a02bc039809f00620dfc37586e920ea1b048e28a8905b2297a018c031036e06d40b38165101e35441eb8d5a813f027c45086331ad2120c75b409f9a9a387c209809e8c6705e44508d67090635da1f2c76f0e0e361c0b28d58851719242728407116a48143de878d027e06ac814836a840f46ec42240418a02081c1fd85fd237601042dd85bd0b8a22c43a983e5084e03ec0edc1ad0e6a06a2020c3fb0c92416c39f804106be4584140404184ca200c14040378c92069c3f3815d02ae056c393803720da325426c84db0c6601042dd8d810eba12fc973813f05124ea2020d06d0c1a15fc65b8041097e04fc0628289051606ba062c2b327061d741b585c51261010689e8cf10c4e16f435c836b270500de9158727196e0b8c0d387e7006e4a8c23387e310021d7c8ef83cf03b6236201bc7270afe19240d384db0a0201042dd90610ae642e47748a4f1006477401b404182ba4e2c020814b0fce1f8c7998f1506f63e7a020d22b09ce140426d857f196e0b8c0d387e7097e1ef433283e51b02171c21387e30b7a4a0413680fb0322221479980411fb639bc78a8fcb1e9a031409883d68723215c024869886ef0a2c0d641a78fce069c39d88cd0b9d069e1c887e70946069c25f813f029606a446d8377192a138c86d84e70aae15ac46389c7137a268c3cd89d8918f1f9c1c881a7097e04fc0d4837709c6236c0a2814b11ad0dde0d384bf0296231c1bb86c5264e227a463c1a7097e051465b88c71089236e2f9862f27ae1392422d0dd1089231e0d384bf028a081c28085fd0e763ccc3fa8cd520ba03ea1bbc9c7040e119439d889f1a8626cc4638376917f17f42f888be91af44f425f813f03520bc40198d9f06f2217e7158d8302da3ac2422c4c5079e13821c8c7e70722069c25f814b0e7621121c8c72702b6057432487e711ae32549b984d909b61cec0d384bf027e1ce465b82e30ffa173c39985cd240a4d542de839110be4e0a46cceaf0849235e3f3815d034e12fc0a588d386ba0dca3f1c15d06b91a3603f884124c118ce30686470afe32dc171814b0c6612fc33280b707ca47f43f146798d1a19e2467d017263922ce2bf88b2919b18ec42248c986f23d4a463c299075a276a422c5930d8919f646292af1fb219f46dc42eb85d606ba393c8450e4d1a363468d8f02f6358a461c0db04da31b2460ccd5050122ce65b8665088916364598b6e851f021406b81a1051e02fa12dd2c104b50d2630c83490b191ca639491ac917f17fc3938920917b37dc7cf8ea51f0600047b2467d8306026433e4001818e000245dc1f919d122e67d583791f0d22de7658da902da395a45ac5950b8d16762ce8442914322845ff48b38a122d5a458c5eb0be618fa457ced71cca05b46d948ad9b5639640b68ecc879f19242ca83fb25990b1e16383ce8cf7001c1c9867a805700b40158d5686db3e147e1836d1f5122ae2b7856d00e11a6e34d91e0914722ac451927c915716ec221927d0ac20f12020c04100763812454c6270c8217b417d4631825e04d409d8e108c0718dc3188602904b19242008825215d229e5f88b3b154a0bf462948a5a41a173a451c3e30889228607f8ae6913f271c28489b2851f0a3c17a489d8ace188c1da9150913736140ba8eb291330094029489784da43a2268c4d102f63a0a449c6190c36261a3cbc79712d522465ea8a8d180e2c9417e8c1c911f11749e08bfe911b186430d8b269117145c15c92c9201d22264a58978910f18344b3457188aa15c2442c9df06a22bf20edc1db00c122063de863c87af086c1eb4267a0c24bb42cb82670b9921fe32490c490fb073c030487b8ee2164a43bce791f560b447aa486f9dba39e40b68dc49097335405580830885211e05288668feb1fd471b8d8f02da3af23fac7f51c4a059c6b147f582f2) (ReplayFast.packedGroup 6 0xb5c3db41b7818200c407580950c1a0c644ed8519138e26f422a81a70c32172c17f889f1366262c2208534834f03044ca80eb138e1864018897f05724da404a860d20da0c641ac89db034e1c3c4e7818105ba11744b487750b7a0aa42f7903b13b1069e2d680050572191c4e38619137a1154305820725f21dcc36d8659063e227c11b90c481d7277c060c0c10516093407587d106ce42fc1e887b681d706dc0e8828b048e223c0608095049a41b43a78323034e325427385e1270203ac32c87750ee61b04851907316362f3c4278ad281d741b4306864b06ca0af43c492b70c4e365c2cb8fe301d6173483587f4848f03040db81d1048e0a2c04a824d20da1d3c19181a7184223f45768a41181230f43db93c101fe178454b8be3235a0a941d686bb090a2cbc20783651cf1093606081b703a20a2c04a906d048e1d3c1918c950c96053c0aa815915fe0cb41998331080a12f43e882c1217e0f448308469004e0f2420f8583116a148c8748603039a327c12644bd812a3254273906d064617849c08675114239e2202caed18120e6607f8e788647164c962832285cb197c16e428b83a206dc14542d7a17e183444386271cf61b5482181e525510a2e04a84f91929091e06085d903a306dc0608c5511060744123836126721304446874f14a2314c59d8aa503d61d9a123c14f03a206dc4418c5501820d8412385890e9e069c6178c41154a11748d686870ee6139c8518404848f0d8497b84fd0cf907460db888318aa030412281d1256e2234123874f124a2bf459d8c530f6e2a9416e81eb25d61dd2123cc2f18822f1422e84730e561b0425e41d19106053c122864b051630bc49286190f9241840e886630ef246b4123428b918a30bc6208687048f4e7c55241ff87ea421c9ed41b7818205740db85cb236e091c04a82ff0e9e07fc1b382b483ff22340ff828b05ae2a4452f8a7f14ca2a8422a860b274a0adc9dd42d7a35a1ddc3ba86b10d820b5c9a68ac7109e2c4a16bc9f5109e2802145d38105160b5c548850914fd0b5e16b850917662c9c26c8c2a85af2e7458d84d917d90a2e51c8509144106de060828b05ae0d840ae809507321d3c27a84c1036d0b5e1cc8095048a101c690874f036d0a2e060815d27da3ccc0188c5505ae0d8499c91fb27020cd414542d7848a0b5c690888d185e2bf45f88aa5167646b418182b705fa1dd462986cd05ca24da19ac56b00c20cd432141d1985e31040e88bf08bc30c8c83645d992e202522e5c15d0c9616ec20091d9056a17f42d1832b20da02522c4c7d106160d9c85f922f07a21a8a27ac15d15461e7a25ecafd1676213c60c42d782ba192c3e8830b06ce461c16182d6880f057485b85fd23b11016620887b029e13541fa8bf109f61dc21ccc7d104962dca187c6590eea1dcc2c48ec685af101c20282d685ff0d943c4888705fe1d0a16bc3d1004d0ad60ae92270ed9030601882d701822dbc30c809520da12f41ac8c9509ea2de43068319093e1464836834116ca21c4323800515720ad458586f706060e6215ac6270c8218f48218301061e15d41cc82f911020ad43e08846897b2d9404a860d192a139c22a8619097a2ae226cd34d0d5a45c225ec319093e146430584bd0c4e2c2c37b85e3109d12f65a4863d2086155c5c188691f1244843ec40c181820b5c01880950c1a325483684e709f20c641a0840b097a2ffc6108c2b27821e0c0a8930d17b21d0485c85570eaa0e9c2b944bd812a183418c81a720da0d0464a84e722e6302461e851927822bb415c860b07ae19c425e862705a9030616b80c1048f13d464a809481830b5c060809520da0d64018860d063230ac1a38bff15ce22843058247164e0c0c34a939f1521091e573860d0062189c9cf864110e62a42060c2d7018202541ac906c83ff243c5448bab182a2c845178bcf07de1d32060c2d700624e7c0028647012a183464a906d0632139c1a081ff0182091c2dd8401059b1d742e64247848e297c57c8ad30c422aba123c4550c32081c1eb8773274a2c6a060c4550c32189c73d86410c7a410c18785570aea172c9d282470802214436991090182225440a88390b4a0b32123cad30b1a29fa0ffc3410c3223545448add182a060421e85090dba2f3c87185bb080221fc3ae8247048607fc81d939d104a1e542ab84d924123fa22e5c7770ee644541038ac71f122bda103c455040d16369e682d48aff13340b584d489c713b48b944d788ba0c9437244bd965e2c9c557815108721762256c15103a1111e415865485af00c49c58095185e2e2460c861908aa0b5c59d8afd07af0aec305884f208a1afa16bcb890c4e2bf41ae90430572313c16b85ef14a21b6c83783d6882b1a541bc802888274b7449b43d7a6fe111a1bbc1e712d900ce1bc803285b31cdc42f4031806212f2145ca51178a2fc457e8aa50bc2313a144c24b27a109fe2de80fa849b37ac43b8ad283fb07f435242078c164d920b3c36106e5027e7a885bb013e059c90385ca836f229c61741b5a3760d7440c41a78c32185c615418190c21e12067d1ad27264d32062c2af0b01010646793a48063069c0188041138e273c30c845d196e15fc4de89df192a139c27c80c505664b149c289b2818b102c64a84e720da0d04306864712e20014132874f132a41843c189b2808300c40d387e70082))) (q (q (ReplayFast.packedGroup 6 0x170c44e81f70d15046638e850c804304940108c4902a22aa460f85b509d619d461c40b98b764b34178859c8043049401881b7023200840dd836b068e02e4108850d09e22f2465486690f3a0bc4782835f1f8102e620085bf092a10fc0cb83bb076a4874141839d17920d747e04021880219241de80210b7632a433482a101760bc4289841123761c74012869d034a0b9c166835e804310041de851d0b7e125421f80bb01720eec1fd802103e60bc42898cc906d610720f9c4f1243a1df493084288233049401881b7023207cc0dd850d09e2098c65486690f3a067c1788f0506be4bbc7e08bc884c706ec0de8401077a16fc3158495087e02ec0cf819b07760ed4163868b046a1a6a0f9c031036e04942898119877a046403584010b7632a433489dd01761c7401282630d3a069495d411988020ef42df862b2292125421f8119029602ec1dd879707f5049601881b703e604940c9823717820cc41a38377082a0aec61b825f188d04960db8031077a07cc09281bd037608443de836c875f246c13a436d8bce49748ec42118a164c9c95181970e3a1112092c1b70062064c1b5821105da4574092905505e20b9c3ce835e842306b40d5903f05060f920f9c2110b7e188c99a844103e6107c34542118b7e0ed42b3855083e711040dd81bd080a16fc31193350a1612e43638569075e07cc674855106d6084411382cf20120d748698bc106d9110628984050b7e188c99a84bb08820dac09280b90d8e15a40f98ce90fd6089c4694125835e04940d644418b7e188c99a83af0d8e19ac6fd441f8ad233a41138642883b0d741734405880216fc3119335092a10fc05d83bb076a0fec0f9868b0b7e125405c8401087e188c99a80bb07760fec1e381f38c4615a40f98ce887f71e5434e43c78d8e144a1d7c6230ad222ea1c3cc49179213b41a38151070d07de0fb85690aa50e1e3978c3886ef0d1c54a8a9d09c629da198cb2d14d22cd4193c1510d0d0c661c383ae832708dc0c942d7817a0ef417688a31b02215a0c9c193058313fc28881bb037a0ef40264193995202e433483bd0c4e0bb43de841d0b9e4b8415993770c7e22c4037819323c217b45c2889885430ef42dd84f10a821dfc1218770846f16ec33583bd05da481c85c42238d8e18f20ffc61916e9047631587f3023906de0188223036e167c160831916ee2d7c22e81ff161a0b5c2e441ff96ee16cc5ca83690b7a1dac24f8cbd06ba2e3c8378a0d0b4e0b5c1d6851908ba41cc19381ff0e5a02bc11b90e306ee0a8218cc2c106620c645f08b2d0c36459c80b93dc86330d2418c4331858216f41988be118721dac79a8cbd15d60d749ee906f08b628fa198c59f06320bfc256431982a216f421c9021249228a2160cc2917d231245c093a50ee640543bb90e306322cd49348a490552492c39c82c086332e042de8cbd15ea0d74837920f149106de0188223036e0c645af432388ba186418fc4ed27090c665c08b7708ba18649c282d789d62daa0dbc031044606dc0a8859f05ae2f8454a83f50ce60d1c2c342d78c320d2416b42ff8cc61de49d242d795060d1c81741b7985218640db42c18aae1da4623428b8bba175c2ef832509a509263138b08847715ac821852f0d8d088e111823b172a09245a78b6b0b7a32f45c78abf273e4124506423b844608ec61c8223047618645fd93a50ee6307c1038b04847709242de828b05822f845968bb90b660fbc11d8cbd186908ee28b85a5273e08ec51f42c1849216f430c82d705fe16cc9d287770ee644548719015068e4d0497182c108aa0c6418f8cbd05b50c7e2de82a924961ce481d85570ed2315a18cc6071f124d8c2ab82bb2496281a160ca350552492c39c855705810b5e30c8b17175e0d1c22a83d715950a2e12485bd06d20a2c5dc8c07197a30d4575835d20de412451f428b851614241a3835d1f890a2e3b58f350b7a2f545d28cbd08aa13bc5fb8607072a0a2c2ab8575242a19741e38fe508f63f72145c5bd197a2fdc9258ad7111628a2111c2d706d60a2c5bb8b5f14e22c3428482fd093e2e542dc8299126e15848a68223197a14945c742ff8c322c7c5ea834708aa0f5c56b42d785162ddc5af8a71172a186428491ad0eea43ac3bb90e30c4e2dac3a7849f075a1da483f855709462afc1ae863d0a2622d41a88fc50bd60664272428b851630e41458bfb1552142430c81a716090b063b48c1c85170a2c16082d707de0bfc54a8c07068e2bac15c87850dba1b6c9f586c1186a0c3e43e918285ff4f54187834705fd0c3e30c8a8d274a1dcc1038a6285ff142430c83ef047e46b40c0877720ea4fac3a58b0306ba2c041d68523229a3f4216bcbb914ee1864284834703022b2a160cbe115062f5430c834708aa1d3c5fc851915ae0a6e15c860b1b990a3e1c983950a462d6211dc23b210a2082124c5bd0c9243f41fd84f10a8217f48c384290492458402a877e85173f9c87e83fb09e248748ae8465085214349318eaf00c209b4399424d9fa23f3c23e8e9c848f07ec14d828f054107465f7863c836f167c57a8a9d034f0d2c0c040eb87161a02060d3611e0a15ca018c0c112fe069c07580c1138e18640188095137a183464a831908aa139c4ed85ad036e1c3c4e784f903a2262c15b830e83a325c44a8860d0f721e2431390430c7a27642ab86af12d2) (ReplayFast.packedGroup 6 0x3e0018031001e167c108836715ea0d449cf83611f8908460078af5185218645f4859f153a46b43ba86cd04222cd417e8529188e079c49b8c488423003c1b282bd18922bd42cf8d9702160e64608400fa68a0ad41b38365001d017e5038a69019e2c5a007c00f15d62a546038b2d109e186c35f86c90a52079c0f58c39126e30da007c211274a1dd4360800f25b22c1459f8c1f06a21562007d3a50eea1b34360870d0eee438c30c805f001e097c427874f1605003e29d800f1122213c531425f95c6104c60e405f964a2c5c55884ef08aa017c3ec84591679084630c93d515ae2f545418b1f0c16115415b8303109e4b5436186bf17f62fe483a86710b161d2a08ec11d08e507ce0ae879e80bf11544278b17072a13bc3ec405d8c362caa010caeb06aa28fa001c0310042000c02f81f3053a01745048b4501321cec85c8b610aae08cc124825f04462db4159858f017a42f45b889410ada0f1202ec0310042000c02f81f30c8e0a7412f81ff017a170c425873b21720b5c22283bd217a039c15682ab00ba0f8c34585490a2614448dd87ed20524c0c3268b7f0a0a19e20ffc73b2172092410841f789d63e420f9c1f304922dd20f9c24903e62dfc9f081ff000a191c0fb850516d22d3453785b522590926124873a8423088c85841f789ee099a08ed3592699017e018802100060a2c0a8826308ae13ac39d90b9049208cc11181f704220a7415980bd217a11141f6805d09a604743988bb721ce017c81089fc84231cec15484eb02a22ba45498347057203fc98d8b8d07e62eda0fbc73b0492088c85c8233077a13ac22b81510c321414372872b0cc607dc8758779235a084415980bd088a0e9c1f1907f0d164f4a108c2a90421098e018802100060a2c39d824902a2131c60283470a0a098c21c91731516408427692c50552284214ec35921310a2e145825f0e76092411190b90466155c1de829d056602f496290bd088a0f8c02e868b1282144c62184a3184e1e445df429d8552309c22a8619051f2a6c57983470536145c28c8c4312823112124d0b904660ef4124428b84be234439d90b904660924607425f89e610049e54249a17236043a782ed0f7a1c2402e88508477189c8f9422380ca488a0f9c4f320364f942f5882a82af2bcc1818b328083184482391930a71000e01880210082000c0ab8b6903fe2d74275825c82af07cc5b08b6d09e64a8c9b984df228a0e8c5a2815716e213bc084834d156907ce0f98b6904464dcc5bf42238a122dfc27984df02ae042411184ef1699088e74180ff157907ce5a88b5509e64a8c26f9373228a0e8c0ab8b4116b20424277834d1565000e306926d03e6088c5a98b61168a141c22b857b09d617243318b070ef2189c3a78003093e2dc430b8cbd235a16f45354223a4da186422e8223047613ac9c2423b88ba186418f8b42844711742828b51168213ac14784730e561c343ec8ab283e708ec0f98b3916d907ce0f9860d0c32115459c906d0682097c5bd8523229a0a6424f851906b201840e7856b10da07742978ab70446182c910824884bf49b45a3906d08aa142430c8359072a13bc9cf8ab714da1f648bd91ac84772ce45b141f396722d520d3c57d269901060108031008207cc0db81a717be30146138151266e2ba439890e7234907de1a582b90c160c920d3c04103e606dc30c81a715c2115457984eb270a07da0d3c04103e606dc1a582b90476182c12f8be70c32069c9d2425f8c32054427584d684770ae412f8c0e840f4e7c1ac41f783ee2b420dbc5bd036e41b20f9c04109e616f432981b7a4920d620d3c2070ee501ae30684468083010403581a703e613ac0db821194b607de1a39172836f115c275815106960ae430581f70af642ec0db83250c1a185416a41f3951e29f430c93a50ee6081c52e41b789d605441a5860b0421069e53c8a8706922a12035c1a724da13dc329914506b247ac13785cd0b9e16e493383e70af201ac28641a7808207cc2739145036e08ec27584ef1762186428481a7158908ee11f823b02a20fd42838673068e43c211dcba917fa302c48e93a4836f08ec5e88b97179a16941a381b6847713ac2778b9a83e701041a3823f051607cc14e823b184e2ec457282b9087a1b7436d8d250d820c3c611423b847e186428493a522e6069c3b9901521022bcc9d287770c1a2b14692906d06b22ab441a8aef0c4e39ec11d41f3851608fc150861908aa45cc0f9860d15a216341eb862716310a2e11f828b058e2e9c5fe83ef02a2141c33990f0858f18642849173034e2b6a150cbd7260a2e62145cbcd064e2f2a131d2b3205e303a0f9cbe717a64c145d14041a6e6010427992a3228a0e8c64a8a81151629d45498aa709de14245be404183e62ce427984df029e4c7436e914527960fb41318041176e3494619426397464fac5fa42119526298430c82b909ad06de0a883f109da06dc82541f794f645cc53e41f386824f920dbc5d10515064e1f188b4804300840db803103260b5c5ca4193804200c40db8193046e2e520c9ca7116ee2dac2da8b4f02322e040f9849f172a29c40c98b0d05da13643ce8a0c83e72ddc53885b516d62d3c08c8b81080a2e5208cc6190a0a44b2010c1b7006204640104125835240fc40c4119a58a4c8c1c392c5017a111499184ff217a0ffc1de85110232)) (q (ReplayFast.packedGroup 6 0x2b8422e92b3044647ac032805f27ba1dcc59186771835088e3ef84ed1759084651984eb039f073c513418fa28a069c5238c0f17ce05548a5860523d6019402f8157184e4e943ba86c115e603fc0c782df03aa2cc20aaca4702aa303a0ffd049184505565798c4320922efa089c05f00ca47aa020c00f00060d0401881a7004202f427384f70c9a044c0ff804102aa073c0e8c7df0133141c5db8c0515d2026422b80ff0b9204742b18b2b265e2a4a0e7c68f0fb628f20aaca47181e309c067c5090c322bcc5df80ff2092063c04c80cf18862ccc54d851b0aba468c85f8c4520062bfc1d68d5c80832f9c5138bd317be2e8c282845707e202642d48721023a1cb439586fb0d82106c165839315aa2a045fa860b01fe213c12583670b7a48b40208b1d256e0c041234113801e193401884f709ce000c1a081a7004202f43a781cf022616cc1fa850703a205542bd872d0cc61bec3bc821104460b745da422385fe15ea108c0990b520b2c20d83930a46046416e8c3082ab000c0078031034e139c27b81cf022605543ef8ba682ab000c0078031034e139c27b81cf0226141c1fa80990fbe300c0aa8a8506ce16f49cd8dc483a3141c1fa868f0b921334396872b0cc6438c38687790422098c30580ff0446218c50989fb142e128c31381d084c74e944f8422381fe1f6433383930a460b6a108ca11064628aa089c2670516115c1118b9915822e8428280ff022629cc3e890bf07da439426688870e5646ac58741139582182c282861908ae46b434382110eee1dd40a78b0f0d621c341b2929b02260b0c3dd8b9e84470fc41318acf17ba41240aa8bdb044629ea131c5a901320fc4390872d0df60b2c20d83930a46098c5f9428b959a2f2c5cb861908ba1414067847314f21cb43e890bf116a44542ab856b0a5a2f42133ca0f1436287451282638c3214142d6912c839f098c14582bd039e2b145d88bbd01fe063c1d682671621073e131828b057a0fbc0e78c2515ca05548248a8f1846088e3e88222839f098c1458099057a186428480cf039e297457887d106ce42fc2de83ad0541073e30c8509019e1154824818f039e2cc454c8789110e439485f42bd97fa2ea460686190a1202641d680cf150e1f441b390bf0b7a0a86801939b1b810a2e4f98a2d146e291407f818f075a27fc133c3650f120af44438d97021639d41c683c884c72e6c5688a1f179a2f5c8248455039e2f92111c56b116a42fa0e7c52300c20e4c0e7853f0fb1063e427818f2749019693080650a19017602f805d270907fe05580ad105e4e6c00f801d00d2019c2e785b91d9215e20fdce631b62061c7de417d9cc63b540b88fbc82d707ec0ff817d02d638620ffd2fb1cc107ee7588f0702e238aa05ec357048a44d49f2897121b246dc3eb8199017a105c33c40bda3be019428940218062000c00781fb004202f40ff40218062000c00781fb0042088c0de82378b761cec85885c68447000c01080310006003c0fd85bb0e76171c289824904464b9c11983e90f6107ee0fd8357048a25c486c91b70fae411c3299083029e05640cc8223226a139c05486790a26128c02e82370a0a30145db8317186508de5998c0f15e6309c5df82371885097e6d58c131e010946262832d1c7508de15b857083f713cc0ae9326834f13cc0ae84de817b0ef43c4864b017905562d48519047216c40d340bd84960c2c1b181fb0f55008605e8363217a111482c88b4801f00c40078003046e008415e83650e02055415a87890b760ef485c873b046609442d083f707fe1a94841836104d60afc8ed8445032e37ea010c05d18724b6418985bb04be00845828aa918920d442da845d0a0a3e7c32c8d0b06c21dcc85490a308e62f2211bc031001e000c11b825f877a097a108c1eb0b5a146415b861904221d6c67786cb09060ba20fec4b90ea500861de830b06c600840fe425f880e0d840f9405d8c320172128c44320c6293a11bc237058107f61b392b5212a0d8c1b082ab201644c201cc1eb056e0c0c956402183fa42f2007c00f098e167c001803906ce09449cf8021147e0d842c4896327222ee2128c3670496117412883f5273e4cfc0a782ff09a909461b38ad706a24e7c1b08a290b12258c9c88ba480bf094495b859723ee48c42e64039801e131c01c8be100be4fdc603405f80be115c603405fa70a3cd43a78c388073003c001803104be13ac54684c70b3e017c1b084c708ba205c1fa84eb274a1dcc85184d50afe053c0ba817709822c9417e826718b624fc2dc80390b9a171c97382330d16321c6c2405f898e167c40b824504c6091427684c708ba205c02f83f509d6139c9d28773214613540a78b2505fa099c62d851d0b72250483185cd127e1a9c19e826f23d5099e3a78c1c84c70fd430c845d256e053c394405f87ea186422e8acb06a246b43b9877b21461bb426a857f029e098c1b08a1909820a9402f830306fd098e22e83f50c3246b43b990a309aa053c2bf877b0dda0d4412292b7162e0c0c17e837f178e2f24151873884bf1864007845d098e167c001826306c24e1430c8a83145246b43438777029e2fec83a84c10e9e2c7c12f8bf884c7186422e84c70b3e4e14122861908ba2b5c54191ad0d0e1dd43b9814f0d9a4adc58f86e103d619dc5fc894117ed097e2d89170842316d415b916d277d) (ReplayFast.packedGroup 6 0x4cc3ee802102660dcc0698de525820d740ae836104d206340da81e904a20dcc1b0802106ba06340698de5036a04cc0ae92c103d20fcc27f41e98a22046c28985cf066213fc30980a5115506d61b980d31bca0d740ae836103e209fc1f984ff17820962069c02102661f74069802102660dcc1ae836104d2063439d824703d206d2123c02120ce0d2c38b41e984fe06b4194827104fe06b41b3811f008a09140c685830a260fec848848b2476073427f84231a7e1f82069c02102660dcc1ae826903e206ac010818d01a61cec0dac7f505b20c442c1909082d706d4287413380423154312816b0266018c1ae83f50c8206540ce8412826705ac0108c55026607a431286450c8206540ce85ed067107a60108c5502d604f409981f324ae13ec1db91e904ee101c1ed4133808205ac1319253027a008462a83b70266046c0ca819d199622ba099cc55063a0084020816b04c6494c1db86250c8a1cec2e785610c6a10540cc90c9026607a483b8246882b47a4429824b019f0de4067416b82d60dcc1ae8de502ba13ec92b825882d7008462a83b710a64ef40b592571191104e2f68700880f0de47c0427f8e7609fc2e64405808246e438f42d585aa100614f86970c8505e67348db702f23c3a1c5c85310310b4642984c484d31d440854001800222b2013cce704d20e2c013408d8c8e18a42dc82d101190fce2e685b907e50ffe258864487eb018c32243f39eae0fd21c2c02307850afe1c283fa84070fcc10141d79eea3dcc7618de303ae3dc2000c0cf076a0afc0b68d6b1a8e00046cd43fb8b9a173c2dc93b683d312340f443f58b9e219c906827487e710ac10543ef9036126a1f2c0430932126c9bd85f90bfa02ea144c289078b482c1e24087835212643e7808687bb40a40d581a906d603ec66a811305e1086e22887050bf619b4253802f1e850616154835882e7086c0b981851c31086e6aa816f1ae10726110821b1e7903ee23780fa838b07240e2434d8a962a7a0c3ce5b030e36b2088c31321ea04441a643db9cb236ac0c38f9c84ef010413b871e87af3984783817b1f390f3e53f8507152d05fe010817f103240fc08481a90bea44e466a43c589360ddc3008712876f18940844385a1ea4584879431f8a3a16e41c240ef800a4ec4178807f00460c7c07786810b7a0eda12fc3130cf20c44120c25f259609021ddc45f0932126c3148764876f4d3c831836a876b384c7258dcb00023942120c2411e010eb605e83110cc10e9e16c83110fe90e8e10a831111590af67c982bd1ef90e6618a815f079d04ce31683da825b04cc096412f827604bc748438d9b36392c0bc8ef2870f192c9b343858c5a0634981412d825a384a1bfc81f1cd10cce91386d706760ee493b430b877a217422242438932012438140bb877202ec14a82430615079624d84630c0249bc9d988410e060ccc0f281cc86ef17942f5849a83ff36e40ff8ed886db3e74730816f1da50d8e00f83c283bb48dc0ee86ee86bf1a8c21241f980920edc0fc868a817b02f457043558df20c440bad23906aa05d40b88d5486ab35c40c38e1886a70d241888afa869b3e146fc8fa91d5200047b3434b82d60c461a58156821f0384087418b8246046c188417f901205fc0c5889a814312340504327864e10da1a5c507069314ac56a434782ae13b427580bd15850cc608f84910916208c9834327886210d4701432590b21fea191c1230c5a096a18fc1af035a047c983431788d60e5a187d333040a0d4c1c2842686171bd438a8833004d0bfe21a844c85d3319c6608179191d0b761ec82dc85bf45dc3ea80be827318b409c429381b60a4c966407784d601dc0e6428b87b2112c881828a85bb0f547e342db80fe058c00a82d6843f087c9a342d7873e1c0c08f816285ab12dc25a807081df008c1cf836b01dd0b4628e85c0807b04546ea403b807a00ec6ea42cd81f64f9a165c123058206aa163c1b1023e3fec01341398246471c8494131826238b409a8f10826304e40988e6a8583048c1b4937883973e6474f8f7f039637ca120c2411c550afe7448dd700023b0215ecdef1d3600047af41cb80023d82079c0ff017901061a8804080bb37d402e8ea2816f13447ec408d8a3a49bc07980b70f4e02340e542a187b219ba01fc03f007637820b2cecd1cb205947804109821604248dd811685170f6425542679cd60b447a5426380d24682125cf9d1d9a05c472c424789f6495c7e142239fae11fc75242159db639bc0b68dba8423036c10a91fe83ff05b473641cf80ce132a067ce511b4205b476240bd86062c8a04cd1ef028e20fa010c021001d01061a38abe804300c40208003034e008404c906d0ca6139c5798ae90fbe2b5204cc031008242648238003034e008405e82110ca6194427385ed2802073c06781ff06a202640c741ff976207fc60740cf819e1f7c0c740cf981e033c5f341cf839e291a108c04120d900e630f8038827b015409e40398b6200e20e8c61d07b9063e5fa8bd320922e8a089caa30b76091485487c90cf609bc9e440658b760fdc323906d000a1d7439d405f88f6120c750405d9f0200047b14041801e01048a28003068200c401080bd192a063c108805f09d6115c3278605022607448f5806500b9044e5ef84570c322fd456a8517209242845d181131639017e8a28bd3180a)))) (q (q (q (ReplayFast.packedGroup 6 0x12400081bb07fe1a2c17c822b0e3e01be2988b04807b0084026802b0a16126401e84ff062a064c1dd403d8042013401d802b0a16126402483770002037423c803d00de0f2c1cd83e307be0a242e388b5084e01042de928101f6225c12a80a303620dac170862d0e06070403880731d9a3e6c7498e591f2a11ac0724073825a01cc2558f4b04ce023a039c12d0e461c6c34f867f022a384c9018e8c80e33f5c76d8ea50cc2052201ec50b093201241bb80dd03761a2c17c82cf10ae08cc11585c70a6e22d49748597246e4dec0f484270c5a0dac3e1403b98ba00ae0268001005600ec0ae8159007a0d840f882a9056202fc0898dfa807b0134288802b00760574010818d009a000413483ff09fe00f412f811301a500f6026802b00760574010800104d213fc1ff8513095e04043a8840b031a192c09480db24f214cc0398211059e0abc13682f9239603ec2e2854d0cca00dc01e8f011bce3e647d08f970fca10cc0e4916e807b00f41ba8137064a20a201ecf0902f6398a01bc311160a0d4401b403b804200ac0c6804d000209a41ff81a920520f7406b885505021fd426282d909fe0c440898360805701342888001009a01c4020835d004209a409483ff018e49fc68482410a2612bc259802b072219a4654802707720694191402b82f200ac33c802108be11e407c82e10c5a41f4368884310ae3aac9fc83d3034a030c01d821304420e343ff854f069900ee01d90cf221e1a1421a803c81f3009c1a482ab055a10c421a8665019637c2063c001009a01c401084ff0ea2144c25780c5018e034e95883f71dd242e42b78a4e818f0d7402080210002013413480710ea2144c25780c705d2008c1cf83ff04be0c8c06983c3063e250430940d3834a2e2c17b831f0e91031615880c4818f036c062927880e30d740108269035205ac14080fb00fa0a0c27f8751246215cc1d98182809b00840008c55076e0fd43229117096e12d41c5804d02ba13ec92b83d706de0dec78d404d87160134400875f01b6477c15793a10b01013631284fb0a02117c0ad847709b6128417c874f246200b4428804c805b41c4213402786d60b9a000c0210266034c0dd81bd000212c420085770c8500060698021000209f41ae8361031a09140139399005a01c4022811f207e06540cd819d0dc61be40ba82c30f560c42038c02d00020d74010802727320d84122818d0266034c0de81bb07e61cec13a8c5d1782143425785cf018e08bc038804306a604441968174805b0084016903f004e034c0ca800106ba06749cc818d0e7604bc050ce551f5100b6010813301a6009c62e800106c209c41ae9399031a09fc39d850d0b9a160c2e785bd0b724edc0508199276204bc2129071005a22e2050c00101a617342dc85bd00420d740c685cf276e04cc2578101004e4e6413e81bd037606c4194819102fa00b402480a11156184a016c19f005a2c1407f80f90396085c0da41cb902e141c60841b590223de46f68cdb1f65067e7308e5d103e205a0c8c157062202f47fb8b04804f00041ae8361048a008409980d3037a06ec2858027033e06540c8419f804e034c099850b00020d741b08245004206f40dd819f033a1c040639064833f009c06981330a1600041ae8361048a00840de81bb03231264063c3af0b9d009e000835d004e057406993b1004204cc28581950932139c0dd8c5d06c209c40c881bd0a66065c0cc818d08f2173c39d82bf0d2e1534097820d01a1009e09980d30a160084000835d018e06743809065008a047c13e85ff06c20b0c01381bd0732066c0dd8c5d04e2063423c85cf0e76432410185b90d2e41c410691cb025e00fc068cfa51f46396c7b78fa701a204d423582a0825f0c4445c40c7804204cc06981bd0a161264024839903763174000836104e2139c1ae818d08f217342e7827f0e7616f42dc820907c61a5c83883c30a9a4dec10684ff23960e0430a840b019e031c09781b5033e03fc58241b58c621fc20cfc19f1f6e3ebc06883d30435067e1cb8ed11d2e06d47d6412f9ee23ddc0978316818f397c6e48e631c9e39741ec8631018e0bfa067c1570692097405e400181a6000481f8195033a101406781719cca3b5c0b88fc2819f034c0008195033a101481f80cf01a600040ce8195026606f40cf805d0675067e010813301a606f40008045032a0e640ce903f024606ec020850b0e76173c455819f08460eb47c9419f8b9e47048d9801d1a022e4202ec24522c1000606981330042017413b81cb031a0944000929525b20f6a000c13301a609dc0108251037a06ec28685cf1eae12bc36f833b2376067c00042518a163d5c0f4819902b248bc19b85f5048507a624c80490789072e02e82770266034c0de81bb0042072c0cc9295032e07a432d85830a1a173c80384af0b022f042b791ea83d306f40dd850b0932173c1f186df0579072e02e827701a63174067c0cf115906d61ec814880bb04cc06981bd0376008413f8c5d036a07a40e5802120ce04cc06981bd0376173c7ab833d00ba17d4300871f0942246c13941cb804204cc0698c5d0082072a0f4d263276217342dc9275114a499a0e5c1bb037a06d413f906700bb092c28685cf0e7612bc36f81cb117a01741da881702e210d46eb41b58a1612642e78f570e76246c34b83e320a615941b140d38042) (ReplayFast.packedGroup 6 0x1d40dd8195003a00fc08581bd0076139c28584990092449c3e480eb217e020404180a11b623eec7d88e6308d64a9a01fd14b09ee10b41fc8376805f017400d819500ea0004010802f006b0d6432986510a160dda017c0010036008c02e819500ea06ec010802f0a1a193c2578b8b018a00aa017c021000201d401d805d0376042c00d814f033200740178035032a11e42858377093202341e58e5b1d2a043c7d34035817a0c440ab836f068e033c22b8e790bb6186c07984cf155500be8a584f70c2247aa00ec02100ba006c0ca800100ea4ec4931807f2132452c3eb80a71716008c015401b8002006c8db802100ea01740dd810b037a00ec00e835509ce13dc285802f010605cc01f88ad00e600d41598233045614dc05040358042000403a805d0376042c0de801b236e007401d835509ce13dc285802f010600fc7ab85cf006a246c8939353014305542838a27031e2b52041c0bd0622055c06784570c362c54502811d14cd0206455912a807f36c476a816d1cc500d624c9065033a0cfa017d0a50b7a41942e385cd05561a5a00ed1b320a2452c27b801f07fa184446c850c80370084000807500ba06ec085803b003600740b988ad06b24e7c1b58e5b1b5a05b4767401d86220dbc1bc886f042a22dc0c2836a80370084000807500ba06ec08581bd0076191c00d850b248200d405491b30106194c137801d230e00ba01ac021000201d401d805d0376142c84c829d04de00740008075053a042c9cf802f86d6028200ec0bd0622055c1bc81f680370004323805d00ea143427b91b3000a470404080830b46006c00e801f12320bc401081bb021600ec23c918704c20dac10581b1017e00fc0178035092619347678e5b02de3e4a01ac2f1006a20bc2e2904707d500d62e788b907ce075c01a8fa51bd210d4540402f873a332c17c820d0b9e0344117802f1e7d02fe1b5831106de22e44178fc481570f0c5c5408f8b7a215c2e6405d817e02ac010800100ea2bfc01d808f00ba097c196858506220dec78e40bf8042000403a80ab15fe00ec047805d04be44bc25984af0c8e008c1ac8681000a03148c381690d8a0c442c2405da25e12cc257805d23be246407782f900ce32bc8cb86110fd102ae010800100ea00ec04784af2376091c1d384f705e206b43238101017e0b348db939b015602b496185b9003e00740338793073a077c9a940bf85264322047c51300e90236046838480eb0004010802d012901ce3268c5d09be0d52038c62d02460ddc24c849b229611848d9865104de00aa037c1a706b24f9202ed12f255d01361968358807b1d5c21a80750192409201dc6250962462a016c6250c1a41b403186408057173c2e683e30b720f0a013c62d0246411c2e785cd0ca217ac2f6910d0452432c3f4849c80030084000802b008a009c01684b1053e190c11983e3006f1a2c3ee402d804200b4013802b207e046c08f8123008a000401b81950336067415a8701058600ec1b081ef065e00f41aa850b20ca21d41d883e3116a0b1a01ecf19061500ee016802b006e067415a819b032a000406e8021207e048c1998405067601741d140378042009c015811b008a000401b93d910e900de0108027005640fc08d8045000200dc0d182e724f24f6417c4037804200b4015804503e6192c013903f0236048c00087ef02fe0a0406d805d09fe0cf421182112792144c2f685c5095e409c0c188970e3e00dc0b2402d804e0084015811b008a000401680dd007612c48f682d4807700ac016819d032a01041ae903f115e0084015802d033a066c0ca800101ba01041ae903f024601141cc81711f262c1407984ff1cde3ba4188402d804e00843ee8021000200ac08f903f004e0d7401681a305ce036c983927f23bd00b60108001005640fc1ae8041024601143f781650502206406d8399160a03cc27f8c8f1cde084418885c52171009e015802102360114000802718aa18940318761092e190c1f18874804f0004010802b023641ac81f8045004e07cc62a838b09f600b44004027805640fc010811b024601140008c55071600b401382ab055a0b52016c0db24f20abc16a402b80020084026802b037603740168361055e00ec85c83bd0d2e14f424c403b800200b41b082af00420d740c6802b03de00ec06e804d07fe00f49cc8355033206440c38fa8807b06ec28584990dde1a5c45a909119c500b6015800100e200b41de853d217100b6026802b0376000406e802100e212bc167803d00760ffc016819905ea01bc0ae819100e61c7c3e183da80e70abc8b186650bea1af2037c02b005a06640208f930082013401581bb000203740108071095e0b3c016819905ea065c01d83ff069201cc332822b00dd01ce58280f306fe39ba016c04d004200f401d83ff20ce00b40c6819106da092c0bb81891c3100b6010803d20ce00ec026802b0376000406e8071095e0b3c1ff80410496064431682fb0c021b44250853d05f222d497483c3003e46bc0168bc103fd01c601e850d009900f6000802b009a00842858499009200f41d9868b046642e201ec021009a00ac2858499009200f40cc807107960ec41ef8073058a056440e40738042013409c803b07fe11e402080731f363a4c72c8f9501c211ac254407380822c140798e6480e30084026802b0a1600f40cc803b0932)) (q (ReplayFast.packedGroup 6 0x7683d912b03be00941ce401b8b7215e2000c0210002006c0a3801d004e00cc2588219037a008c091924680670084000801b23de036400e8625004e183404c818d00660d640028063253201ac27c863d0c8e048c24d8463027a327424c830f038e211a019c02720da0072013c021003a0edc000801b028e00cc01384b1037a008c091819d032a491c67f85ed0e0201041ae88ae804f00cc010800100360c0423c91ef0132327406a8123031a01041ae8035004e4a6201ac4fb24ae3a8c7e98db91fb24bf401e8df480670084000801d0036051c06c91ef0962008c09180348047189424c8377093601242e98402803b000400d81471a3a435c2e7401b8042000400d802309620072011c01b0046008401980012276006a019c06320d9008e000801b02960084011862509620edc03186390c7612d41c58033100201fc2e79137106e48c40c68477018900ce010801b004612d40008639096218940a584fb0c92117c23b815f006608c4293913703160baa019c023003616bc0004027909a173a011c00100360076426835b0b9d006e289802100020074118818b093201241bb802701ae006c32380230c4a174c31e849b0da617f422f846120da1514019808510820c8478681e4806706ac81480870521008e00d8647003a009c06b8021000208c40c5849900920ddc18981d321ae18b40c69299022e126c2fe865106b220ac13582650f9e13e42aa937b0d46098200dc0270042000400e823103161264024801b18aa18941db849b05a217e4300845f010a008c12182d71002093c03b8360804f0084000801d0462062c1bb81db0066191c01386250c7a126c2fe845f0ca207c42e29302804f08c40c5849900920ddc18981d321ae18b40c69299004e045c24d839f01160c7c2fe87ab26f500ce000801d046200840c5803f18a90076289802100020074312801b076e00cc026860d0c7a08d40c58499093611842a285cc809b0b440d281a1004638ea019c021003a189400d80010066014c323860d0c7a08d40c5849b035e17f422f84630ca20cb4026882b02c613e41029303038e4802029c01d004200fc0918021003a00fc08d8001248e173a01fc03300420edc00d8023035e3794400403380420edc312801b0002076c11a863d0c1a0b4200ec5130129006e0008021006601fc0138313039e477c00e851300350076312807f034206941bb84990936090c31e85f90bfa117c230839f049e48bc2a28295094a47d4424401b804200cc000807f004e0c4c31281cf23be007401f93a105b6192c0299257110a102c23c805d094a03c40f880e9003501766fa8fd3016e04c47ea843501920a2a01fc07f004e0c4c0e7803f00a7477c312860d0ca24e24346403f8626008c08d8035a48e44dc2e74027824618b40c69299004d00ce00e8001004200cc18986250a2600d466a81db046a18f43068361071500d60008021003a00cc01a803f103209bc13f403f86260bc403e862523e6073c21088530c1a0b7c31e83e50236491a01ac0210002007401983130c4a073c23c81ad0352076c022811b046a089c118822d073218f42f5860d10a6049492b84970e2e04ac714835d03ba0d9c8e5809f079e0df41538f2b043a38d409a821e8067048c31682cb024206a424c849b0136010c66a85f90175009e1cf8242804718941f7401d881e000200dd0430b9e160c301838908490006010800100ea006c0c6801d06b200cc01181990272424c28593948047008400d818d000201d400e803300de0e7c01183590c5a048c01d825b06d219442f68b8b221a0d341298027116a098402940338042006c0c6801d06b218b40918109006623040d440338042000403a801b0246063401a801d80ea008400d801d024600ae39d90b91ea20abc3a887b10d2e12bc24c401d8002006c03a8021006618b4084818d003a00ac0cc805c80570634011862d0246053401581a504b500769f284f3003900ae28984af031a008c1cf80c5024600ac2e685cf0a8e0bda019c02100ea000400d862d021200cc01f805d8272424c28585ed0c9d00fe010800100ea006c002862d0246042401f803300ba06ec1b48071095e142c32785ed170e2e2c88682f9038a0d342e7407180360da4010800100ea18b40918109007e00ec01981bd03761e1c0c6876306ee1264229860108c2193c3288049224e443401584e701020a340fc826b00e201cc32b8083270a2a045d18bd326362d72041cb7f051e303a039ce251dbe1c647708ebf081a3b9a038cc5f00e2185c1648151093d01c60389385102501c61478b7e80bb06f4091864700e202a496684af0a16007c2dc80ab0c9d00ce09181ab03520b0416c814d0086144c25782f9006500fe3168123229613dc2f68611170e0ddc5c59093221a12bc91b854f007e0664288403f82420d7a00dc021000201d401d801b005f1cec85c8751077a08cc01781bd0a7a1a5c1e0402f8e7642e411983bd0ea2144c25780cb0e12215c244848f077e0dac2bc81f1208d006e010800100ea006c0d393e509e601bc00ec82b170e1e1c27992a31ed2179422f801d032a12841bb83e105f200aa00ec4f30a21006e02e801b0332000401790d9004201d40dd8195003a00fc085803b00e64514920864f171603ac85f8083014207ea041c347010501ce000805d0036066401790d90042) (ReplayFast.packedGroup 6 0x7e2e788b5014210a421280ab116a028421485cf0152007c31380db0b8e16f405b85ed00660acc9709377061a067417d40338b9e22d4050842901b60abc05a401f8152173c45a80a10852036c21285c70b7a02c40198089003e0abc36381c30c85007e94083a1003e46ba019c0db006502de31e81fd0c7d02d6363850c8163173c45a80a108521094055c05b003202ac04483a08157015c02c805b118502a62e788b5014210a42128515097612e4054805900323abc46180608153173c0508515097612e417c88b50852109406d86c704560224051c3a1003e48c2050c0a10c86028c0a385128147028432185cf014633fc2f580a78ec644da051c4f109ce42e4936809e814342e425884f124da139c04fc00f013b27344db89d7239e1f6a04dc045202100461a7929b125e004204cc001137902463798688811b189c29181b30161022e8a584f70b9a18448f592670b9e16e48f383e7003e15e4033905080e7191c8a5909909ee1734308807323d5021e2e791d70d8902162dd87f680bf17244da401d8ad6018419a90430c86076431391f30039009e126805f0445000e00180268043000c010408380060e1a040c003017101fe001869280fb000c4014079800620ea03bc003259901d6001930280e7000c3674071800642fa037c00324dd01b60018ce680bb000c4b040538006259a028c003240901364eb89cd136e263c22e85c8807f165c2e3403d8c32272a01ac5ed0d0500b601d802c800f13a469140058c0e0802001c003000e0e4c41380030bd2193c002400b93520e544f040038006016c00581008007000c00580948007000c3a2800b18c2447a002c00b000e146c5e48c59072a307a001c03509ee144c01f810b0bd2194400291b30be2001c1c985fd0a3a147c01e86b3032a208c0cb81ed0936000c073899f079206e4491403f801601b4080403d800a46cc01e803f0d6607b421d899e807f46cc2cd85ff0d66066c19f86e3023e000a01ec5910be217a43288005236617f42ff85f70dce03543a285c706b208cc3ac82b2806b00f433d85990bfa13fc272803506ba325c33d800b000e0e4c1a28c17179100f62cd803f0bfe0134074833d0bfa166428984e509fe00f41a2819d1a1d00f605186a100a600f2026c5fd0be2126c007803c807f144c2cd8051007e03a4026819d1059014e08f800e80a303640a08091009b09bc3a2403f807e12943a2403f8bfa17c424d804d000e17fc28e851f01ea026c07383c901da2f840288c7d18ee31d400780e108d6040a01ec9e90017002c01e8053000200fc3dc400b80a6002c2c88ddb0b99014e01e80b50092011400080ed0f5900fe258803e807b447c01e800b0b2214f42e6403f992a001c1c988270002104403b403d8be217a4320800b0e8a03742f885e9028e2202005c00b00ae0054083805318c600fc005805d0002049a005c0530be217a401f863f007a0fa402e8651000201bc631800b00e2051441b807280e3001c1c98827180201c2005c053007e017400080070726166463180752452002c60085e90ca2261203ac06f0bd20174938406f80a617c42f4803f0c7e08cc01e83e900ba19440008007072616442cc851d0a3e12c425d86c70e3a1a4417c8837245201bc03a4071800e146c56e938f158d017602e803d101a01c203bc5990bfa13745e082f31a8101c60388001010101c602e803d00a612e425d8c95000221d4003851b00ed017601e806300e2103c915803d0b3217f420884e500b9018e258806280e300fc2f885e90c7e00f401f83e900e2014c00383930b321294213807900c601f4002835905c600d427c407d800e0e4c2cc84a500f901e601e8001000e17c42cc851b0a3a147c2f484b109761c7429381e300ba13cc03b887480e300f403c806300a608cc2ff83e90b3601fc0028359067e0a4403885f10bee12fc171813f107901c6002823300e21f44159407f800e0e4c2cc836104de01f6213850080f3014c01f803d07d217c42cc85fd0a3a147c2f484b109761c7429384e503c6017600082f31499014e65c803f84f600f64f5803f020a00042898053007a166c2ff833d0bd219449268279000e0e4c2cc842713464dd460b403d800e0e4c2cc8053084e00fc92685130002146c4bf89a313b231340ea8951000a00f2029c03f0a2617c42f48071028600043dc8880807f014c289807d007e00043dc80810cf601e493c80df000a221402e403f8a2600040038393137a1ee4040803f121a19ec1b8807901be017203ec0530a2600040038393137a020401f867b094a0df448640538a26166c2ff807d067a41b49bf805280fb17c42f4863d0e8a144c000807d008a3bd403f8081800e146c9cb89bc80ff001c1c9859924521ef203ec7450462144c0008007072616442cc85f70a3626f44ec87b9072a268c33d92290ff240a415940778f7e1ea41ca87a080eb001c1c98c171a2e319463c809d1a2901ce13c859b0bfe4154039833d068901ce13c800707261664213851b182e33644d2897503aa251a038c591185901be003851b1112278c1ca89aa80bb00040038d1909023232029c007197e346464688cb1959013600383d307aa34e201fc0070726333201ec5f10bd218f4899801502860d849038591195d00d62cc85210a3e0584378403384da2572013c0db04224b32010c5c50b45))) (q (q (ReplayFast.packedGroup 6 0x411c1ab801d00c627942d68457005e04644e5402f89ce0634017805f131900768a284f700120072020c56b0012006201fc0090a25002e00589c0806b002428985cf006315dc2ba8058804f325430686270012004c32040258a2600c2010c2070ca100660098642802b13cc03540138a26007c009801501ba035445140158b76051c02285c68027144c0a3840f0006007c2869223008a49742e788b50462004c0008015003213fc272819502ba00f4284802105c20d740208e6f1fae3a9401381e10dde3f2a010c5132446051c02281c30b9d006600089b6802b183411d8056801f038c2738511097212ec2738c95000606f40228bc10b9e00fc021801500fa004c01a81cc801b1444004c01f09ce003c279874f003200340048001138a26e44e4886b135d006602a873a801b000417940098a16007c043800f0e9e012c25d84b9001a13cc836860d0a16000c00f805300aa00842e385ab001214dc115802480134b0c273800906b20cb405940098c32128c1ac806308aa46ec87487f50abe01743c086590eee1dd483a870d21d611b4238907f090e03841c1810d03e20a8c14380af01ae0a1400c80090e310086029831d0c5e17144058069035a0d64194832b00a24394010406980de01d40418079071e102202ac74f097212ec00f8085101642e2007c4e7097212ec2518003003e003c02a89c3139a26ac047845500a601a202ac00f09ce12e425d84a30006007c27f89c3139a26ac22a850900d226dc02a8053009e32a42af895713c602bc2da8607072a1d1c236870b0d6d003e00f800e811f270c4e689571356186422a806900aa157c3b385b5235a079c3bb8775126e41d487589e70e8e07440578085136d01a639985cf0f4a278a02ec98500d225dc2d9806712fa00b402e926d003e25d44bc811912f501a6016806900ce25f42dd898509ee171c4bc89750aae023c4bd850508ea2604027805c811f007c02e4069930a325402e4067930a017464a84f30059006e96180ad2736173c03480670035023690a85ce804b077c8748025073a148a024c13b268d00d601a85ed0bea012431f408b80921432011c4b100450226000815306b10056115801480fb089400a402d805a277a01ec991139a00f44e58249138d00f618d89af12f600f42af81b7139500f62db842f007a0bcc4e384f3192a272a01ec23f068610f40c086dd0c2e00f483a874b139101ee27b807323d6022c94080a324cd018e0318001138101c60c6802e80c7016c03185050132007c00089b880c702640018063003e3254273874f00b600044df89b908ba0b94888406d80ba10f44cc40658c0e4c84236400980f608fc11e800880c700044cf405b800226ea006c00d011d0166006868a80af00344404055801a215a029c00d05f10126006853c808b00343de4043801a119a01cc00d03e900660068752802b003435540138d52003600087a900ae015400981bf0fa6014c0cc87870f6a00340248043008a016c222850d0f46018c27487a124da452c5c584c2801b004c02a8057037e1f4c02480190086011402d850b09ee11143d493c709320e743d187ad0a060032009c0130f9a41b43e9401380721f4c00a8013008601143e68c950f7206a427981628073014c3e9805700aa012402c805b06ce0d941ab855f0f321e2c3c782a5047200e403287cc80a71f4c02b8055258206fc00a80530026489c0b184f300d9014e02983d100e1014e15a87b500aa1f4c024804300b2157c22290d90f461e2c159850700a501b664a87cc80cb0a643e24063864e2bea030c457053500a622a81eb0b62146415d88050d2a00a436e86db060a0c1c15390e30db235fc2a186070756156a020d3f10082266a02ec0011305014e1528f86808f16e4039402d8062026404a860d0c4a41b464a874f005a018c27389db0c7a410c30b8235008e273c27c8457270a26cc03292b0808f018c312845f0316126a01bc0610ad6148c3078003063a410c19092f5011a39ec00c86c70a5e453a019d0970e561c3443c82d30ccd007e2588513003e33fc2588643028e17ac05385cf003f007c2ba8577006d007e258809a8007007c2bb8575000612c43ee809b0d15000e0198003003e15d42bb874f24da0c74007805d097618bc31a863b008e014c363868b106e02940b3405d808e014c345851280a7004c02a87990f8a1e8c3d6905105fa01369cf855e808f0fdc2dd873b00da01f49184033803e15d42bb80330a261a2c00f856b23d649b4278803300322a8c04d91e7001e026c9e3804900860bcc3d4800d0f4500ce00f856b23d613c427380030e9e49b425880c1001e013200bc98f139a26dc17e89e68007007c2ba85770ad61d3c9368003002e1a2c8ae87dd001e47ac27380c10139005e024804524da49ec01940038006144c00b926d096200ce00787d2802f007c0018577078e144c31a84b101b61734313856b23ae005c933838900ba20ac1b94017803e49b40018577078e144c25880db0e76139c278809e8007007c2ba857700061a2a006c00d1ba211ac70540038006173400f856b0032005c28591e724cd005e02480150026005c00c804500063d5c06c801f0ad649b4019885b0c6e1434278905324f60d7423480528007189c00f85750aee49b400186b500021f4a001c01f0b8a0c7431a80030a1900ce02280471151) (ReplayFast.packedGroup 5 0x74013801f007a002401080050c4e188c00b80230abe146401c4009803a007c0058033004a00f4002804f0b7632a42f9862700220c648e891d920360e540d080091fca3a9c23e8fe0801700f41f8845d0a0a00140078623099a0b940114005803e00f4001800f004e00dc006801d0022017400580050572182430c80130a164d547e480248027145c001801d0026190c2ab93cf004900e62d993a50eee4b8c9cf802e800b00149f84017800a005a01ac00513d100ce00289d6805f00144ab402b800a263a014c0051399009e002899a804b00144e14023800a279a010c005136d007600289aa803700141b04011800a278a005c35d000b000400240078c12500a002c02d0046004400290990682000402e80070fae011c9cf804b0abd001e0118005003a01ea002c005280a008c008801d004200044d4800b0ca6009400381d3052e0c4c1d28fcb1f7e141428382ef139626d401c802b046d001e4f085a509d2002c3e387cb00ba115c0038955003601040ea8db51f2a3f2c12b8065012e0c242828048800f13a400587c713c21f2c22b939f000e157c4da85b50b763d4485c808102324e342ab8db51cce3e547e3865d019a03f418482dd24a90096011801d13c201740088457068600cc4cc8505005e272a002c00506b200740118011004a0fc4000899913c24e7c2af806d27d61b72012c023004900160118005004b00044d440058002008c00e89e100ba0044263806306ae008c1ca80050e5a44548078954800b017400884c700c613a41ab80230e42431c002894d00e22522002c4e9218e4b4c1ca85a507e2115c0ea84c9079a001439e809701261bf438884190cce0f6407b844f01220222011c023192a0bb400480350032009406e80448047086401d82350962144c0de818b0045008600884c700c500360068512802b14442c1808b1169004600e8015034e00044be89d10042262415b83030022253c4b889d48023016c1a780110baa157c1ca85bd00e62682010c1a70002009c4ea4015804216d42d98001005213cc00a855f008601fc4da4029804216b400089d30e9e2752010c00100a20074029805b0f5e27549fa87b30c1a007c3a78027004200f444989d3131200a42af40538002191c9b984f316724f9403389a906b227044f083410f0e4f2c15c85a50a2e053c1f68595234a112465786dd047e01dc88a855f207a0ea2028c0011326000427993e5041e20aa020d38d074a4a04046401d803a411c1a0914509e618444a0804100020174010855f13aa012e4f289991382146430b8060803b00048a2904706ae007427b89a9228a13cc8238357003a27548a2894109e6)) (q (ReplayFast.packedGroup 2 0x44007804f0b920082005c02d003e00d2001c02d001200cc0058003001e00b2001c00b005a007c0018029003a186422e85052222198c3bc91ad0099002600580130012142c01880188013002400a84e08027144401f800a801b3bf4000855e800f145c003400b800200d2004c15d0002001601a802d0006) (ReplayFast.packedGroup 1 0x20014001805d003600b40048033001600a4003802b001a13040a78035001e1a1a003c45d0c32000c0178007006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27259 : (runProg 6 (evenMask 217) (s27259,get4 s27259 0) p27259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h31 h32 h63 h64 h78 h79 h90 h96 h104 h106 h111 h118 h120 h127
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s27259 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4178 u60 60),(R (R Z7837 u104 104) u111 111),(R u1 Z12 1)⟩,⟨Z961,(R Z5095 u48 48),Z961,Z961⟩,⟨(R u117 Z1911 117),(R Z5755 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2944 121),(R Z7013 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4414 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5265 u60 60),Z1135,Z1135⟩,⟨Z2200,Z6106,Z2200,Z2200⟩,⟨Z3424,(R (R Z7160 u104 104) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z461,Z4626,Z461,Z461⟩,⟨Z1394,(R (R Z5406 u62 62) u90 90),Z1394,Z1394⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6498 u31 31),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3684,Z7434,Z3684,Z3684⟩⟩,⟨⟨Z667,(R (R Z4793 u78 78) u90 90),Z667,Z667⟩,⟨Z1659,(R Z5564 u62 62),Z1659,Z1659⟩,⟨(R u53 Z2725 53),Z6781,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3954,Z7648,Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4248 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z5141 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R Z5789 u48 48),Z1959,Z1959⟩,⟨(R u57 Z3015 57),(R Z7062 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z254,(R Z4502 u60 60),Z254,Z254⟩,⟨Z1181,(R Z5293 u48 48),Z1181,Z1181⟩,⟨(R Z2241 u111 111),Z6202,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3498,Z7252,Z3498,Z3498⟩⟩,⟨⟨Z535,(R (R Z4664 u48 48) u60 60),Z535,Z535⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5466 u48 48) u106 106),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6582 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3729,Z7464,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z742 79),(R Z4841 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),Z5658,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2751 117),Z6819,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z4004 u78 78),Z7695,(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4302 u60 60) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5165 u48 48),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2026 u104 104),(R (R Z5821 u48 48) u62 62),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z3101 u128 128),(R Z7086 u31 31),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z334,(R Z4545 u62 62),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5352 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u106 106),Z6312,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3566,Z7322,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z583 68),(R Z4751 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,Z5521,Z1500,Z1500⟩,⟨Z2635,(R Z6690 u111 111),Z2635,Z2635⟩,⟨Z3786,Z7514,Z3786,Z3786⟩⟩,⟨⟨Z811,(R (R (R Z4865 u60 60) u78 78) u106 106),Z811,Z811⟩,⟨Z1813,(R Z5685 u62 62),Z1813,Z1813⟩,⟨(R u117 Z2845 117),(R Z6849 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z4029 u78 78),(R (R Z7735 u31 31) u104 104),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4380,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R (R Z5205 u60 60) u90 90),Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3333,Z7124,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4582 u62 62) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R (R Z5379 u60 60) u90 90) u106 106),Z1341,Z1341⟩,⟨(R Z2345 u111 111),(R Z6378 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3596,(R Z7389 u111 111),Z3596,Z3596⟩⟩,⟨⟨Z645,(R Z4773 u78 78),Z645,Z645⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5542 u106 106),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u120 Z2697 120),Z6744,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3840,(R Z7591 u104 104),Z3840,Z3840⟩⟩,⟨⟨Z913,(R (R Z4891 u60 60) u78 78),Z913,Z913⟩,⟨(R u68 Z1853 68),(R Z5723 u62 62),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2928 57),Z6960,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z4133,(R Z7771 u31 31),Z4133,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4198,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z968,Z5106,Z968,Z968⟩,⟨Z1919,(R (R Z5761 u48 48) u106 106),Z1919,Z1919⟩,⟨(R u57 Z2955 57),(R (R Z7024 u104 104) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4473 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,(R (R Z5270 u48 48) u106 106),Z1157,Z1157⟩,⟨Z2217,Z6126,Z2217,Z2217⟩,⟨Z3446,Z7178,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4638 u60 60),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u32 Z1405 32),Z5423,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u63 Z2418 63),Z6514,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3707,(R Z7441 u111 111),Z3707,Z3707⟩⟩,⟨⟨Z671,(R Z4805 u78 78),Z671,Z671⟩,⟨(R u65 Z1694 65),(R (R Z5570 u48 48) u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),Z6785,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨(R Z3978 u78 78),Z7660,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨Z35,(R Z4272 u90 90),Z35,Z35⟩,⟨(R u68 Z1006 68),(R Z5146 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5794 u62 62),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3039 121),Z7070,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4517,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u120 Z1212 120),(R (R Z5310 u60 60) u62 62),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2266 u60 60),(R Z6222 u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3505,(R Z7261 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z548 4),(R Z4681 u60 60),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z5476,Z1474,Z1474⟩,⟨Z2580,(R Z6606 u104 104),Z2580,Z2580⟩,⟨Z3735,(R (R Z7476 u104 104) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4846 u60 60) u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1771,(R Z5664 u106 106),Z1771,Z1771⟩,⟨(R u53 Z2763 53),(R Z6826 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z4012 u78 78) u106 106),(R Z7701 u31 31),(R (R Z4012 u78 78) u106 106),(R (R Z4012 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4322,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5170 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2034,(R (R Z5835 u60 60) u62 62),Z2034,Z2034⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7093,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4554 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1290,(R (R Z5360 u60 60) u90 90),Z1290,Z1290⟩,⟨Z2299,Z6322,Z2299,Z2299⟩,⟨Z3572,Z7339,Z3572,Z3572⟩⟩,⟨⟨(R u68 Z590 68),(R Z4757 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,(R Z5525 u48 48),Z1505,Z1505⟩,⟨Z2647,Z6723,Z2647,Z2647⟩,⟨Z3799,Z7523,Z3799,Z3799⟩⟩,⟨⟨(R u65 Z849 65),(R Z4871 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z5705 u60 60) u62 62),Z1817,Z1817⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6890,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨(R (R Z4038 u60 60) u78 78),Z7744,(R (R Z4038 u60 60) u78 78),(R (R Z4038 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4389,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,(R Z5220 u62 62),Z1110,Z1110⟩,⟨(R Z2131 u106 106),(R Z5994 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3351,(R Z7131 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4596 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1367 u31 31),(R (R Z5387 u60 60) u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2353,(R Z6414 u31 31),Z2353,Z2353⟩,⟨Z3616,Z7399,Z3616,Z3616⟩⟩,⟨⟨Z655,(R (R Z4777 u48 48) u78 78),Z655,Z655⟩,⟨(R u79 Z1596 79),(R (R Z5548 u60 60) u106 106),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2701,Z6749,Z2701,Z2701⟩,⟨Z3866,(R (R Z7602 u31 31) u111 111),Z3866,Z3866⟩⟩,⟨⟨Z924,(R (R (R Z4901 u60 60) u62 62) u78 78),Z924,Z924⟩,⟨(R u68 Z1864 68),(R Z5730 u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2932 121),(R Z6983 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4149 u106 106),(R (R (R Z7784 u31 31) u104 104) u111 111),(R Z4149 u106 106),(R Z4149 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4222,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z5128 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,(R (R Z5766 u62 62) u106 106),Z1935,Z1935⟩,⟨(R u121 Z2977 121),Z7042,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z228,Z4482,Z228,Z228⟩,⟨Z1163,(R Z5278 u48 48),Z1163,Z1163⟩,⟨Z2225,(R Z6134 u31 31),Z2225,Z2225⟩,⟨Z3458,Z7227,Z3458,Z3458⟩⟩,⟨⟨(R Z515 u15 15),(R Z4650 u48 48),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5446,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z6536 u31 31),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3713,Z7448,Z3713,Z3713⟩⟩,⟨⟨Z677,(R Z4817 u78 78),Z677,Z677⟩,⟨Z1706,(R Z5578 u60 60),Z1706,Z1706⟩,⟨(R u117 Z2742 117),Z6791,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨(R (R Z3985 u78 78) u90 90),(R Z7682 u111 111),(R (R Z3985 u78 78) u90 90),(R (R Z3985 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4281 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5151 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1982,Z5802,Z1982,Z1982⟩,⟨Z3087,Z7074,Z3087,Z3087⟩⟩,⟨⟨(R Z302 u15 15),Z4524,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u120 Z1224 120),(R (R Z5325 u62 62) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2274,Z6262,Z2274,Z2274⟩,⟨Z3531,Z7296,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z557 4),(R Z4688 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,Z5482,Z1479,Z1479⟩,⟨Z2585,Z6622,Z2585,Z2585⟩,⟨Z3741,Z7490,Z3741,Z3741⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4851 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1793,Z5672,Z1793,Z1793⟩,⟨(R u53 Z2819 53),(R Z6836 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4018 u78 78),(R Z7709 u111 111),(R Z4018 u78 78),(R Z4018 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4337,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z5176 u48 48) u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5844 u48 48) u60 60),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3206 u118 118) u128 128),Z7108,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4560 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R Z5365 u90 90),Z1302,Z1302⟩,⟨(R Z2319 u61 61),(R Z6338 u111 111),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3579,Z7345,Z3579,Z3579⟩⟩,⟨⟨Z609,(R (R Z4761 u48 48) u78 78),Z609,Z609⟩,⟨(R u32 Z1512 32),(R Z5532 u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2660,Z6734,Z2660,Z2660⟩,⟨Z3808,(R (R Z7533 u31 31) u104 104),Z3808,Z3808⟩⟩,⟨⟨Z873,(R Z4877 u78 78),Z873,Z873⟩,⟨(R u4 Z1828 4),(R Z5711 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2916 57),(R Z6898 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R Z4042 u62 62) u78 78),(R Z7751 u111 111),(R (R Z4042 u62 62) u78 78),(R (R Z4042 u62 62) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4396 u48 48),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,(R Z5233 u62 62),Z1119,Z1119⟩,⟨Z2159,Z6010,Z2159,Z2159⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z4609 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,(R Z5392 u90 90),Z1374,Z1374⟩,⟨Z2376,Z6452,Z2376,Z2376⟩,⟨Z3637,Z7403,Z3637,Z3637⟩⟩,⟨⟨Z659,(R (R Z4782 u62 62) u78 78),Z659,Z659⟩,⟨(R u32 Z1620 32),Z5553,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2706,Z6768,Z2706,Z2706⟩,⟨Z3881,Z7635,Z3881,Z3881⟩⟩,⟨⟨Z941,(R Z5079 u90 90),Z941,Z941⟩,⟨(R u53 Z1879 53),(R (R Z5736 u48 48) u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2936 121),Z6994,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z4158,(R Z7800 u111 111),Z4158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4233,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z5136 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R (R (R Z5772 u48 48) u62 62) u106 106),Z1945,Z1945⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7057,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z248,Z4490,Z248,Z248⟩,⟨Z1176,Z5286,Z1176,Z1176⟩,⟨(R Z2237 u111 111),Z6150,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3472,Z7243,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z525 79),(R Z4656 u48 48),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5456,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6550,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3722,(R Z7453 u31 31),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4823 u60 60) u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1744,Z5654,Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z6803 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z3992 u78 78),(R Z7691 u104 104),(R Z3992 u78 78),(R Z3992 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4288 u48 48) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5158 u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2003,(R (R Z5814 u60 60) u62 62),Z2003,Z2003⟩,⟨Z3094,Z7080,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z316 79),Z4530,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),(R (R Z5333 u48 48) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6302,Z2285,Z2285⟩,⟨Z3539,(R Z7301 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z564 4),(R Z4704 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,(R (R Z5491 u48 48) u60 60),Z1496,Z1496⟩,⟨(R Z2611 u118 118),(R Z6654 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3778,Z7504,Z3778,Z3778⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4859 u78 78) u106 106),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1802,(R Z5678 u62 62),Z1802,Z1802⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6844,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R (R Z4024 u48 48) u78 78),(R Z7719 u104 104),(R (R Z4024 u48 48) u78 78),(R (R Z4024 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4361 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,(R Z5185 u62 62),Z1093,Z1093⟩,⟨(R u57 Z2091 57),(R (R Z5860 u60 60) u62 62),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),Z7118,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4569 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R (R Z5373 u90 90) u106 106),Z1311,Z1311⟩,⟨Z2328,Z6362,Z2328,Z2328⟩,⟨Z3591,Z7358,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4768 u78 78) u90 90),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5536,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6739 u31 31),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3833,(R Z7579 u31 31),Z3833,Z3833⟩⟩,⟨⟨Z894,(R (R Z4883 u48 48) u78 78),Z894,Z894⟩,⟨(R u4 Z1836 4),(R Z5718 u48 48),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2921 57),Z6933,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4126 u90 90),(R Z7763 u111 111),(R Z4126 u90 90),(R Z4126 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4404,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1127 u118 118),(R Z5258 u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z3385,(R (R Z7142 u31 31) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z452,(R Z4616 u62 62),Z452,Z452⟩,⟨Z1390,(R (R Z5398 u48 48) u90 90),Z1390,Z1390⟩,⟨(R (R Z2396 u78 78) u106 106),Z6474,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3674,Z7424,Z3674,Z3674⟩⟩,⟨⟨Z663,(R (R (R Z4789 u78 78) u90 90) u106 106),Z663,Z663⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5559 u48 48),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2716,(R Z6773 u104 104),Z2716,Z2716⟩,⟨Z3885,Z7639,Z3885,Z3885⟩⟩,⟨⟨Z952,(R (R Z5086 u62 62) u90 90),Z952,Z952⟩,⟨(R u117 Z1903 117),(R Z5745 u62 62),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2940 121),(R Z7005 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z4168,(R Z7819 u104 104),Z4168,Z4168⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4181 u62 62),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z964,Z5096,Z964,Z964⟩,⟨(R u117 Z1913 117),(R Z5756 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2945 121),Z7018,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4416 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1151 u31 31),(R Z5266 u62 62),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2207,Z6110,Z2207,Z2207⟩,⟨Z3425,(R Z7167 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z462,Z4628,Z462,Z462⟩,⟨(R u32 Z1395 32),(R (R Z5410 u62 62) u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2412,Z6502,Z2412,Z2412⟩,⟨Z3690,(R Z7435 u31 31),Z3690,Z3690⟩⟩,⟨⟨Z668,(R (R (R Z4796 u60 60) u78 78) u90 90),Z668,Z668⟩,⟨(R u1 Z1663 1),(R Z5566 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),Z6782,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨(R Z3966 u62 62),(R Z7649 u111 111),(R Z3966 u62 62),(R Z3966 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4258 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5142,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,Z5790,Z1968,Z1968⟩,⟨(R u121 Z3027 121),Z7064,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z264,(R Z4505 u62 62),Z264,Z264⟩,⟨Z1182,(R (R Z5295 u48 48) u60 60),Z1182,Z1182⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3500,Z7253,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4666 u48 48) u62 62),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5470 u60 60) u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2560,(R (R Z6590 u31 31) u111 111),Z2560,Z2560⟩,⟨Z3730,(R Z7468 u104 104),Z3730,Z3730⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4842 u48 48) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u106 106),(R Z5660 u60 60),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6820 u31 31),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨(R Z4008 u78 78),(R Z7697 u31 31),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4305 u62 62) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z5166,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5825 u60 60),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3103 u128 128),Z7087,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4546 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z5353 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2292 u106 106),(R Z6314 u31 31),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3568,Z7332,Z3568,Z3568⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4752 u78 78) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1501 32),(R Z5522 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2639,(R Z6702 u111 111),Z2639,Z2639⟩,⟨Z3787,Z7517,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4866 u62 62) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5690 u48 48) u60 60),Z1814,Z1814⟩,⟨(R u117 Z2848 117),(R Z6852 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨(R Z4030 u78 78),(R Z7737 u31 31),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4381 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1102,(R (R Z5206 u62 62) u90 90),Z1102,Z1102⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,(R Z7125 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),Z4590,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R (R (R Z5380 u62 62) u90 90) u106 106),Z1349,Z1349⟩,⟨Z2346,Z6382,Z2346,Z2346⟩,⟨Z3613,(R Z7392 u111 111),Z3613,Z3613⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4774 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1590,(R Z5543 u106 106),Z1590,Z1590⟩,⟨(R u120 Z2698 120),(R Z6745 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3841,Z7593,Z3841,Z3841⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4892 u62 62) u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1854 68),(R Z5725 u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6971,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,⟨Z4141,(R Z7772 u31 31),Z4141,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5109,Z969,Z969⟩,⟨Z1924,(R Z5762 u106 106),Z1924,Z1924⟩,⟨(R u57 Z2956 57),(R Z7028 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4474 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,(R (R Z5274 u60 60) u106 106),Z1158,Z1158⟩,⟨Z2219,Z6129,Z2219,Z2219⟩,⟨Z3451,Z7191,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4641 u62 62),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1418 u60 60),(R Z5424 u48 48),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2493,(R Z6522 u111 111),Z2493,Z2493⟩,⟨Z3708,(R Z7444 u31 31),Z3708,Z3708⟩⟩,⟨⟨Z672,(R (R Z4806 u48 48) u78 78),Z672,Z672⟩,⟨(R u65 Z1698 65),Z5572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z6787 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨(R Z3980 u78 78),(R Z7661 u104 104),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4273 u90 90) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5148 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1975 u118 118),(R Z5797 u48 48),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3040 121),Z7071,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4518,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u120 Z1215 120),(R Z5313 u90 90),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6234,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3527,(R (R Z7262 u31 31) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z551 4),(R Z4682 u60 60),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1475,(R Z5478 u60 60),Z1475,Z1475⟩,⟨Z2581,Z6610,Z2581,Z2581⟩,⟨Z3737,Z7479,Z3737,Z3737⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4847 u62 62) u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1773,(R (R Z5665 u48 48) u106 106),Z1773,Z1773⟩,⟨Z2806,Z6829,Z2806,Z2806⟩,⟨(R Z4014 u78 78),(R (R Z7702 u31 31) u111 111),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4328,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),(R Z5172 u48 48),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2052 u48 48),(R Z5838 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7097,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4555 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1296,(R (R Z5361 u62 62) u90 90),Z1296,Z1296⟩,⟨Z2308,(R Z6326 u104 104),Z2308,Z2308⟩,⟨Z3574,(R Z7340 u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4758 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1506,Z5527,Z1506,Z1506⟩,⟨Z2649,(R Z6725 u104 104),Z2649,Z2649⟩,⟨Z3801,Z7526,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4873 u60 60) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5708 u106 106),Z1818,Z1818⟩,⟨(R u120 (R (R Z2908 u104 104) u118 118) 120),Z6891,(R u120 (R (R Z2908 u104 104) u118 118) 120),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩,⟨(R (R Z4039 u60 60) u78 78),(R Z7745 u111 111),(R (R Z4039 u60 60) u78 78),(R (R Z4039 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4390,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z5226,Z1113,Z1113⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),Z4598,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R (R Z5388 u62 62) u90 90),Z1368,Z1368⟩,⟨Z2355,Z6418,Z2355,Z2355⟩,⟨Z3617,Z7400,Z3617,Z3617⟩⟩,⟨⟨Z656,(R Z4778 u78 78),Z656,Z656⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5549 u62 62) u106 106),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u120 Z2703 120),Z6754,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3868,(R Z7619 u104 104),Z3868,Z3868⟩⟩,⟨⟨Z935,(R Z5066 u48 48),Z935,Z935⟩,⟨(R Z1865 u104 104),(R Z5732 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2933 121),Z6984,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4150 u106 106),(R (R Z7788 u31 31) u111 111),(R Z4150 u106 106),(R Z4150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4226 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5129,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R (R Z5768 u48 48) u106 106),Z1937,Z1937⟩,⟨(R (R Z2998 u90 90) u106 106),Z7043,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z238,(R Z4486 u48 48),Z238,Z238⟩,⟨Z1164,(R Z5282 u60 60),Z1164,Z1164⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨Z3469,Z7238,Z3469,Z3469⟩⟩,⟨⟨Z517,(R Z4652 u48 48),Z517,Z517⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5447 u48 48),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6538,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3715,Z7449,Z3715,Z3715⟩⟩,⟨⟨Z678,(R Z4818 u78 78),Z678,Z678⟩,⟨Z1712,(R Z5579 u62 62),Z1712,Z1712⟩,⟨(R u117 Z2743 117),Z6794,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨(R (R Z3986 u78 78) u90 90),(R Z7688 u31 31),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4282 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5154 u60 60) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,(R Z5804 u60 60),Z1984,Z1984⟩,⟨Z3088,(R Z7076 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R Z303 u15 15),(R Z4526 u48 48),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1229 u96 96),(R Z5329 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2275,Z6278,Z2275,Z2275⟩,⟨Z3534,Z7297,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z560 4),(R Z4697 u60 60),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R Z5485 u60 60),Z1481,Z1481⟩,⟨Z2602,(R Z6630 u104 104),Z2602,Z2602⟩,⟨Z3756,(R Z7492 u31 31),Z3756,Z3756⟩⟩,⟨⟨Z758,(R (R Z4852 u48 48) u78 78),Z758,Z758⟩,⟨Z1796,(R Z5673 u48 48),Z1796,Z1796⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z6839 u31 31),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩,⟨(R Z4019 u78 78),Z7714,(R Z4019 u78 78),(R Z4019 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4346,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1070,Z5178,Z1070,Z1070⟩,⟨Z2083,(R (R Z5845 u48 48) u62 62),Z2083,Z2083⟩,⟨(R (R Z3208 u118 118) u128 128),Z7110,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4562 u48 48) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z5366 u48 48) u90 90),Z1305,Z1305⟩,⟨(R Z2320 u61 61),(R Z6340 u111 111),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3581,Z7349,Z3581,Z3581⟩⟩,⟨⟨(R Z620 u15 15),(R Z4762 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1514 32),Z5533,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2661,Z6736,Z2661,Z2661⟩,⟨Z3809,(R Z7534 u31 31),Z3809,Z3809⟩⟩,⟨⟨Z879,(R Z4878 u78 78),Z879,Z879⟩,⟨(R u4 Z1831 4),(R (R Z5714 u60 60) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2917 57),Z6904,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4044 u62 62) u78 78),(R Z7755 u104 104),(R (R Z4044 u62 62) u78 78),(R (R Z4044 u62 62) u78 78)⟩⟩⟩,⟨⟨⟨Z175,Z4397,Z175,Z175⟩,⟨(R Z1124 u118 118),Z5247,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2160,Z6014,Z2160,Z2160⟩,⟨Z3373,(R Z7137 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4612 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R (R Z5394 u60 60) u90 90),Z1375,Z1375⟩,⟨Z2377,Z6456,Z2377,Z2377⟩,⟨Z3645,Z7413,Z3645,Z3645⟩⟩,⟨⟨Z660,(R (R Z4785 u78 78) u90 90),Z660,Z660⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5554,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2707,Z6769,Z2707,Z2707⟩,⟨Z3882,Z7636,Z3882,Z3882⟩⟩,⟨⟨Z947,(R Z5080 u90 90),Z947,Z947⟩,⟨(R u53 Z1881 53),Z5738,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 Z2937 121),(R Z6995 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4162 u48 48),Z7801,(R Z4162 u48 48),(R Z4162 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4242 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5138 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,(R (R Z5776 u60 60) u106 106),Z1949,Z1949⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7058,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z249,Z4493,Z249,Z249⟩,⟨Z1177,(R Z5289 u60 60),Z1177,Z1177⟩,⟨(R Z2238 u111 111),(R Z6158 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3489,(R Z7248 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4661 u48 48) u60 60),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1447,(R Z5457 u48 48),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6570 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3725,(R Z7457 u31 31),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4824 u62 62) u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1750,Z5655,Z1750,Z1750⟩,⟨(R u117 Z2748 117),Z6808,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3993 u78 78),Z7692,(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4290 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5159,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2016,(R Z5817 u48 48),Z2016,Z2016⟩,⟨Z3098,Z7082,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z322 79),Z4533,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1248 57),(R Z5335 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,Z6306,Z2287,Z2287⟩,⟨Z3540,Z7303,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4721 u60 60) u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,(R (R Z5492 u48 48) u62 62),Z1497,Z1497⟩,⟨Z2613,(R (R Z6662 u104 104) u111 111),Z2613,Z2613⟩,⟨Z3780,Z7508,Z3780,Z3780⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4860 u78 78) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1803,(R Z5680 u48 48),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6845 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨(R Z4025 u78 78),(R Z7724 u111 111),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4362 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1097,(R Z5199 u90 90),Z1097,Z1097⟩,⟨(R u57 Z2093 57),(R (R Z5866 u60 60) u62 62),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z7119 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4577 u60 60) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1312,(R (R Z5374 u90 90) u106 106),Z1312,Z1312⟩,⟨Z2330,Z6364,Z2330,Z2330⟩,⟨Z3593,(R Z7359 u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z640 79),(R Z4769 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5537,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6740,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3835,Z7580,Z3835,Z3835⟩⟩,⟨⟨Z897,(R (R Z4884 u48 48) u78 78),Z897,Z897⟩,⟨(R u4 Z1837 4),Z5719,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2922 57),Z6938,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4128 u90 90),(R Z7766 u111 111),(R Z4128 u90 90),(R Z4128 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4409 u60 60),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1128 u118 118),Z5259,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2194,Z6070,Z2194,Z2194⟩,⟨Z3390,(R Z7143 u31 31),Z3390,Z3390⟩⟩,⟨⟨Z453,(R Z4622 u48 48),Z453,Z453⟩,⟨Z1391,(R (R (R Z5400 u48 48) u60 60) u90 90),Z1391,Z1391⟩,⟨(R (R Z2397 u78 78) u106 106),Z6493,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3675,(R Z7425 u31 31),Z3675,Z3675⟩⟩,⟨⟨Z664,(R (R Z4790 u78 78) u90 90),Z664,Z664⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5560,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u53 Z2721 53),Z6775,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3886,(R Z7640 u111 111),Z3886,Z3886⟩⟩,⟨⟨Z954,Z5090,Z954,Z954⟩,⟨(R u117 Z1905 117),(R (R Z5750 u60 60) u62 62),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2941 121),(R (R Z7006 u31 31) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z4169,(R Z7824 u111 111),Z4169,Z4169⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4182 u62 62),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z5099 u60 60),Z966,Z966⟩,⟨(R u117 Z1914 117),(R (R Z5758 u60 60) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2946,(R Z7019 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z212 65),Z4469,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1153 u31 31),(R Z5268 u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2210,Z6114,Z2210,Z2210⟩,⟨Z3427,Z7168,Z3427,Z3427⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4629,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u32 Z1399 32),(R (R (R Z5415 u60 60) u62 62) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 Z2413 63),Z6506,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3691,Z7436,Z3691,Z3691⟩⟩,⟨⟨Z669,(R (R (R Z4797 u62 62) u78 78) u90 90),Z669,Z669⟩,⟨(R u65 Z1689 65),(R Z5567 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z6783,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨(R Z3967 u62 62),(R Z7656 u31 31),(R Z3967 u62 62),(R Z3967 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5143,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5791,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3028 121),(R Z7065 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z270,(R Z4506 u62 62),Z270,Z270⟩,⟨(R u32 Z1184 32),(R (R Z5296 u48 48) u62 62),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2244,Z6214,Z2244,Z2244⟩,⟨Z3501,(R Z7254 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z543,(R (R Z4668 u48 48) u62 62),Z543,Z543⟩,⟨(R Z1472 u61 61),(R (R Z5471 u62 62) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2576,(R (R Z6592 u31 31) u111 111),Z2576,Z2576⟩,⟨Z3732,(R Z7471 u111 111),Z3732,Z3732⟩⟩,⟨⟨(R u79 Z745 79),(R Z4843 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1764 u106 106),(R Z5661 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2759 53),Z6821,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R (R Z4009 u78 78) u106 106),(R (R Z7699 u31 31) u104 104),(R (R Z4009 u78 78) u106 106),(R (R Z4009 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4306 u62 62) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z5167,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5829 u60 60),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3104 u128 128),Z7088,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4548 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2294 u106 106),(R Z6316 u31 31),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3569,Z7333,Z3569,Z3569⟩⟩,⟨⟨(R u68 Z587 68),(R Z4754 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1502 32),Z5523,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3789,Z7518,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),(R Z4868 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R (R Z5691 u48 48) u62 62),Z1815,Z1815⟩,⟨(R u120 Z2892 120),(R (R Z6853 u31 31) u111 111),(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨(R Z4032 u78 78),(R (R Z7738 u31 31) u111 111),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4382 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,(R Z5215 u48 48),Z1104,Z1104⟩,⟨(R u121 Z2126 121),Z5990,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7128 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),Z4592,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u31 31),(R Z5382 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2347 u111 111),(R Z6390 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3614,Z7393,Z3614,Z3614⟩⟩,⟨⟨Z653,(R Z4775 u78 78),Z653,Z653⟩,⟨(R u79 Z1591 79),(R (R Z5544 u48 48) u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u120 Z2699 120),Z6746,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3854,(R Z7594 u111 111),Z3854,Z3854⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4895 u60 60) u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1859 68),Z5726,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2930 121),Z6974,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z4142,(R (R Z7773 u31 31) u111 111),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4210,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5113 u62 62),Z970,Z970⟩,⟨Z1925,(R Z5763 u106 106),Z1925,Z1925⟩,⟨(R u121 Z2973 121),(R Z7031 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4478,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R (R Z5275 u62 62) u106 106),Z1160,Z1160⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨Z3454,Z7205,Z3454,Z3454⟩⟩,⟨⟨Z493,(R Z4642 u62 62),Z493,Z493⟩,⟨Z1429,(R Z5429 u62 62),Z1429,Z1429⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6524 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3710,Z7445,Z3710,Z3710⟩⟩,⟨⟨Z675,(R (R Z4810 u60 60) u78 78),Z675,Z675⟩,⟨(R u65 Z1700 65),(R Z5574 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z6789,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨(R Z3982 u78 78),(R Z7670 u111 111),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4274 u90 90) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5149 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5799 u48 48) u60 60),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3041 121),Z7072,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4520,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1218 120),(R Z5319 u90 90),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6254,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3528,(R Z7279 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u4 Z554 4),(R Z4685 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z5479 u62 62),Z1476,Z1476⟩,⟨Z2582,Z6614,Z2582,Z2582⟩,⟨Z3738,(R Z7483 u111 111),Z3738,Z3738⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4849 u78 78) u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1782,(R (R Z5669 u60 60) u106 106),Z1782,Z1782⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z6830 u31 31),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,⟨(R Z4016 u78 78),(R Z7706 u104 104),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4330 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),(R Z5173 u48 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2053 u56 56),(R (R Z5840 u48 48) u60 60),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3203,Z7099,Z3203,Z3203⟩⟩,⟨⟨(R u4 Z347 4),(R Z4557 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R (R Z5363 u90 90) u106 106),Z1299,Z1299⟩,⟨(R Z2316 u61 61),Z6330,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3575,Z7343,Z3575,Z3575⟩⟩,⟨⟨Z595,(R Z4759 u78 78),Z595,Z595⟩,⟨Z1508,(R Z5529 u60 60),Z1508,Z1508⟩,⟨Z2658,Z6732,Z2658,Z2658⟩,⟨Z3803,(R Z7528 u111 111),Z3803,Z3803⟩⟩,⟨⟨Z859,(R (R Z4874 u62 62) u78 78),Z859,Z859⟩,⟨(R u4 Z1822 4),(R Z5709 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),Z6893,(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4040 u60 60) u78 78),Z7746,(R (R Z4040 u60 60) u78 78),(R (R Z4040 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4392,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨Z2157,Z6002,Z2157,Z2157⟩,⟨Z3353,Z7133,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),Z4601,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5390 u48 48) u90 90),Z1372,Z1372⟩,⟨Z2357,Z6430,Z2357,Z2357⟩,⟨Z3619,Z7401,Z3619,Z3619⟩⟩,⟨⟨Z657,(R Z4779 u78 78),Z657,Z657⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u120 Z2704 120),Z6764,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3875,Z7633,Z3875,Z3875⟩⟩,⟨⟨Z938,Z5067,Z938,Z938⟩,⟨Z1871,(R Z5733 u48 48),Z1871,Z1871⟩,⟨(R u121 Z2934 121),Z6988,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4154,(R (R Z7794 u31 31) u111 111),Z4154,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4228 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5132,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,(R (R Z5769 u48 48) u106 106),Z1939,Z1939⟩,⟨Z2999,Z7053,Z2999,Z2999⟩⟩,⟨⟨Z243,(R Z4488 u48 48),Z243,Z243⟩,⟨Z1165,(R Z5283 u62 62),Z1165,Z1165⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,⟨Z3470,(R Z7239 u31 31),Z3470,Z3470⟩⟩,⟨⟨(R Z518 u15 15),(R Z4653 u48 48),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5451 u60 60),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6542,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3719,(R Z7450 u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4819 u48 48) u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1729,(R (R Z5584 u60 60) u62 62),Z1729,Z1729⟩,⟨(R u117 Z2744 117),Z6795,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R (R Z3988 u78 78) u90 90),Z7689,(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4284 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5155 u62 62) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1986,(R Z5805 u62 62),Z1986,Z1986⟩,⟨Z3092,Z7078,Z3092,Z3092⟩⟩,⟨⟨Z304,(R Z4528 u48 48),Z304,Z304⟩,⟨Z1235,(R Z5331 u90 90),Z1235,Z1235⟩,⟨Z2276,(R Z6282 u111 111),Z2276,Z2276⟩,⟨Z3536,(R Z7298 u31 31),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z561 4),(R Z4701 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,(R Z5486 u62 62),Z1487,Z1487⟩,⟨(R Z2607 u118 118),Z6634,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3763,Z7493,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4856 u60 60) u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1797,Z5675,Z1797,Z1797⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6840,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,⟨(R Z4020 u78 78),(R Z7715 u111 111),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4349,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R Z5180 u60 60),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R (R Z5850 u48 48) u60 60) u62 62),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3209 u118 118),Z7114,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4564 u48 48) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1309,(R (R Z5370 u60 60) u90 90),Z1309,Z1309⟩,⟨(R Z2321 u61 61),Z6342,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3585,(R Z7350 u111 111),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4765 u60 60) u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1517,Z5534,Z1517,Z1517⟩,⟨Z2665,Z6737,Z2665,Z2665⟩,⟨Z3823,(R (R Z7536 u31 31) u111 111),Z3823,Z3823⟩⟩,⟨⟨Z882,(R (R Z4880 u60 60) u78 78),Z882,Z882⟩,⟨(R u4 Z1833 4),(R (R Z5715 u62 62) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2918 57),Z6907,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4122,Z7759,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4398,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1125 u118 118),(R Z5255 u60 60),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,Z6030,Z2161,Z2161⟩,⟨Z3382,(R Z7138 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z436,(R Z4613 u62 62),Z436,Z436⟩,⟨Z1388,(R (R Z5395 u62 62) u90 90),Z1388,Z1388⟩,⟨Z2382,(R Z6458 u31 31),Z2382,Z2382⟩,⟨Z3651,Z7415,Z3651,Z3651⟩⟩,⟨⟨Z661,(R (R Z4787 u78 78) u90 90),Z661,Z661⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5556 u60 60),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u120 Z2709 120),(R Z6770 u31 31),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3883,(R Z7637 u104 104),Z3883,Z3883⟩⟩,⟨⟨Z948,(R (R Z5081 u48 48) u90 90),Z948,Z948⟩,⟨(R u53 Z1885 53),(R Z5740 u60 60),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2938 121),Z6997,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z4165,(R (R Z7805 u104 104) u111 111),Z4165,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4245 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5139,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1950,(R (R Z5781 u62 62) u106 106),Z1950,Z1950⟩,⟨(R u57 Z3013 57),(R Z7059 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z250,Z4494,Z250,Z250⟩,⟨Z1179,(R Z5290 u62 62),Z1179,Z1179⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨Z3493,Z7250,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4662 u48 48) u60 60),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1464,(R Z5461 u60 60),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6574 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3726,(R (R Z7458 u31 31) u111 111),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z737 79),(R Z4838 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1760 u106 106),(R Z5656 u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2749 117),Z6810,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z3994 u78 78),Z7693,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4293 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5162 u60 60),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2022,(R Z5818 u48 48),Z2022,Z2022⟩,⟨(R Z3099 u128 128),Z7084,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4541 u60 60),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1274 121),(R (R Z5337 u60 60) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2289 u106 106),Z6308,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3543,(R Z7304 u111 111),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4722 u60 60) u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,(R Z5497 u62 62),Z1498,Z1498⟩,⟨Z2623,(R Z6666 u104 104),Z2623,Z2623⟩,⟨Z3782,Z7512,Z3782,Z3782⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4861 u48 48) u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1805,Z5682,Z1805,Z1805⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6846,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R Z4026 u78 78),(R Z7727 u111 111),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4373,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,(R Z5200 u90 90),Z1098,Z1098⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z7122 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4578 u60 60) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,(R (R (R Z5375 u48 48) u90 90) u106 106),Z1313,Z1313⟩,⟨(R Z2342 u111 111),Z6370,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3594,(R (R Z7367 u31 31) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z641 79),(R Z4770 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5539 u60 60),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u120 Z2693 120),Z6741,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3837,Z7586,Z3837,Z3837⟩⟩,⟨⟨Z903,(R (R (R Z4886 u48 48) u60 60) u78 78),Z903,Z903⟩,⟨(R u4 Z1838 4),Z5720,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2926 57),Z6939,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z4129,(R Z7769 u31 31),Z4129,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4410 u60 60),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,Z5260,Z1129,Z1129⟩,⟨Z2196,Z6082,Z2196,Z2196⟩,⟨Z3413,Z7148,Z3413,Z3413⟩⟩,⟨⟨Z456,(R Z4624 u48 48),Z456,Z456⟩,⟨Z1392,(R (R (R Z5401 u48 48) u62 62) u90 90),Z1392,Z1392⟩,⟨(R Z2398 u78 78),Z6494,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3677,Z7430,Z3677,Z3677⟩⟩,⟨⟨Z665,(R (R Z4791 u78 78) u90 90),Z665,Z665⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5561,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u53 Z2722 53),(R Z6776 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3903,(R Z7643 u31 31),Z3903,Z3903⟩⟩,⟨⟨Z956,Z5093,Z956,Z956⟩,⟨(R u117 Z1907 117),(R Z5753 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2942 121),Z7009,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z4170,(R Z7827 u111 111),Z4170,Z4170⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4190 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,(R Z5100 u62 62),Z967,Z967⟩,⟨(R u117 Z1917 117),(R (R Z5759 u62 62) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2954 57),(R Z7023 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4470,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1154 u31 31),(R Z5269 u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2212,Z6122,Z2212,Z2212⟩,⟨Z3430,Z7173,Z3430,Z3430⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4637 u60 60),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 Z1400 32),Z5422,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 Z2415 63),(R Z6510 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3692,Z7440,Z3692,Z3692⟩⟩,⟨⟨Z670,(R Z4804 u78 78),Z670,Z670⟩,⟨(R u65 Z1692 65),(R (R Z5569 u48 48) u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R Z6784 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨(R Z3977 u78 78),(R (R Z7657 u31 31) u111 111),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4270 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z5145 u60 60),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5793 u60 60),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3029 121),Z7068,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4514 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1190 32),(R Z5300 u60 60),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2264 u48 48),Z6218,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3503,(R Z7257 u31 31),Z3503,Z3503⟩⟩,⟨⟨Z546,Z4673,Z546,Z546⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5474 u48 48),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2579,Z6602,Z2579,Z2579⟩,⟨Z3733,(R Z7475 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z748 79),(R Z4844 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5663 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2760 53),(R Z6823 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R (R Z4010 u78 78) u106 106),(R Z7700 u31 31),(R (R Z4010 u78 78) u106 106),(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4308 u62 62) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5169 u60 60),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2029 u111 111),(R Z5830 u62 62),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7091,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4553 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u90 90),(R (R Z5356 u48 48) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨Z3570,(R Z7334 u31 31),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z589 68),(R Z4756 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1503 32),Z5524,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2646,Z6721,Z2646,Z2646⟩,⟨Z3792,(R Z7522 u31 31),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4869 u48 48) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z5700 u62 62),Z1816,Z1816⟩,⟨(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R Z6878 u111 111),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4037 u60 60) u78 78),(R Z7742 u104 104),(R (R Z4037 u60 60) u78 78),(R (R Z4037 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4386,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R Z5219 u60 60),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5992,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7129,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R Z4594 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u31 31),(R (R Z5383 u48 48) u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2348,Z6406,Z2348,Z2348⟩,⟨Z3615,(R Z7395 u111 111),Z3615,Z3615⟩⟩,⟨⟨Z654,(R Z4776 u78 78),Z654,Z654⟩,⟨(R u79 Z1593 79),(R Z5546 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2700,Z6748,Z2700,Z2700⟩,⟨Z3861,(R Z7601 u31 31),Z3861,Z3861⟩⟩,⟨⟨Z917,(R (R Z4896 u62 62) u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z5729 u60 60),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2931 121),Z6982,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z4146,(R (R Z7779 u31 31) u111 111),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4214 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z5127,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R (R Z5765 u60 60) u106 106),Z1931,Z1931⟩,⟨(R u121 Z2974 121),Z7038,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z225,Z4481,Z225,Z225⟩,⟨Z1161,Z5277,Z1161,Z1161⟩,⟨Z2224,Z6132,Z2224,Z2224⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩,⟨⟨(R Z514 u15 15),(R Z4644 u62 62),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1430,Z5443,Z1430,Z1430⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6534 u31 31),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3712,(R Z7447 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z676,(R (R Z4811 u62 62) u78 78),Z676,Z676⟩,⟨(R u65 Z1703 65),(R Z5575 u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6790 u111 111),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨(R Z3984 u78 78),(R Z7674 u104 104),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4278 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5150 u48 48) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R (R Z5800 u48 48) u62 62),Z1977,Z1977⟩,⟨Z3086,(R Z7073 u31 31),Z3086,Z3086⟩⟩,⟨⟨Z281,Z4522,Z281,Z281⟩,⟨(R u120 Z1221 120),(R (R Z5320 u48 48) u90 90),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2273,(R Z6258 u31 31),Z2273,Z2273⟩,⟨Z3530,Z7295,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z555 4),(R Z4686 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R Z5481 u48 48),Z1478,Z1478⟩,⟨Z2584,(R Z6618 u111 111),Z2584,Z2584⟩,⟨Z3739,Z7484,Z3739,Z3739⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4850 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1787,(R (R Z5670 u62 62) u106 106),Z1787,Z1787⟩,⟨(R u53 Z2818 53),Z6835,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4017 u78 78),Z7707,(R Z4017 u78 78),(R Z4017 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4334,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),(R (R Z5175 u48 48) u60 60),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5841 u48 48) u62 62),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7107,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4558 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5364 u90 90),Z1300,Z1300⟩,⟨(R Z2318 u61 61),Z6334,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3577,(R Z7344 u31 31),Z3577,Z3577⟩⟩,⟨⟨Z599,(R Z4760 u78 78),Z599,Z599⟩,⟨(R u32 Z1511 32),(R Z5530 u62 62),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3806,(R Z7531 u31 31),Z3806,Z3806⟩⟩,⟨⟨Z864,(R (R Z4876 u48 48) u78 78),Z864,Z864⟩,⟨(R u4 Z1825 4),(R (R Z5710 u48 48) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),Z6894,(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4041 u62 62) u78 78),Z7749,(R (R Z4041 u62 62) u78 78),(R (R Z4041 u62 62) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4394 u48 48),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R Z5232 u60 60),Z1116,Z1116⟩,⟨Z2158,(R Z6006 u104 104),Z2158,Z2158⟩,⟨Z3355,(R Z7134 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),Z4602,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5391 u90 90),Z1373,Z1373⟩,⟨Z2366,Z6450,Z2366,Z2366⟩,⟨Z3620,(R Z7402 u31 31),Z3620,Z3620⟩⟩,⟨⟨Z658,(R (R Z4781 u60 60) u78 78),Z658,Z658⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5552 u48 48),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u120 Z2705 120),Z6767,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3880,(R Z7634 u31 31),Z3880,Z3880⟩⟩,⟨⟨Z940,(R Z5074 u90 90),Z940,Z940⟩,⟨(R u53 Z1874 53),(R (R Z5735 u48 48) u60 60),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2935 121),(R Z6992 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4157,(R Z7797 u104 104),Z4157,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z5133,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R (R (R Z5771 u48 48) u60 60) u106 106),Z1942,Z1942⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7056,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z244,Z4489,Z244,Z244⟩,⟨Z1166,(R Z5285 u48 48),Z1166,Z1166⟩,⟨(R Z2236 u111 111),(R Z6146 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3471,Z7240,Z3471,Z3471⟩⟩,⟨⟨Z523,(R Z4654 u48 48),Z523,Z523⟩,⟨(R Z1445 u96 96),(R Z5452 u62 62),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6546 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3721,Z7451,Z3721,Z3721⟩⟩,⟨⟨(R u79 Z733 79),(R Z4821 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1734,(R Z5653 u106 106),Z1734,Z1734⟩,⟨(R u117 Z2745 117),(R Z6797 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3990 u78 78),Z7690,(R Z3990 u78 78),(R Z3990 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4286 u48 48) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z5157,Z1023,Z1023⟩,⟨Z1995,(R Z5809 u62 62),Z1995,Z1995⟩,⟨Z3093,(R Z7079 u111 111),Z3093,Z3093⟩⟩,⟨⟨(R Z306 u15 15),Z4529,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5332 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,Z6294,Z2278,Z2278⟩,⟨Z3538,Z7300,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z563 4),(R Z4702 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,(R Z5488 u48 48),Z1495,Z1495⟩,⟨(R Z2608 u118 118),(R Z6642 u111 111),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3775,Z7501,Z3775,Z3775⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4857 u62 62) u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1799,(R Z5677 u60 60),Z1799,Z1799⟩,⟨(R u53 Z2822 53),(R Z6842 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R (R Z4022 u48 48) u78 78),(R Z7718 u104 104),(R (R Z4022 u48 48) u78 78),(R (R Z4022 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4358 u60 60),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1077,(R Z5181 u62 62),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5855 u62 62),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u63 Z3217 63) 64),(R Z7115 u111 111),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4566 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R (R Z5371 u62 62) u90 90),Z1310,Z1310⟩,⟨Z2326,Z6358,Z2326,Z2326⟩,⟨Z3589,(R Z7353 u31 31),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4766 u62 62) u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1535,(R Z5535 u48 48),Z1535,Z1535⟩,⟨Z2666,Z6738,Z2666,Z2666⟩,⟨Z3830,Z7570,Z3830,Z3830⟩⟩,⟨⟨Z885,(R (R Z4881 u62 62) u78 78),Z885,Z885⟩,⟨(R u4 Z1834 4),Z5717,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2920 57),Z6922,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4125 u90 90),(R Z7760 u111 111),(R Z4125 u90 90),(R Z4125 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4402,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1126 u118 118),(R Z5256 u62 62),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z6034,Z2162,Z2162⟩,⟨Z3384,(R Z7141 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z450,(R Z4614 u62 62),Z450,Z450⟩,⟨Z1389,(R (R Z5397 u48 48) u90 90),Z1389,Z1389⟩,⟨Z2388,Z6462,Z2388,Z2388⟩,⟨Z3671,Z7423,Z3671,Z3671⟩⟩,⟨⟨Z662,(R (R Z4788 u78 78) u90 90),Z662,Z662⟩,⟨(R u32 Z1623 32),(R Z5557 u62 62),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u120 Z2710 120),Z6772,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3884,Z7638,Z3884,Z3884⟩⟩,⟨⟨Z950,(R Z5082 u90 90),Z950,Z950⟩,⟨(R u117 Z1900 117),(R Z5741 u62 62),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2939 121),(R Z6998 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z4166,(R Z7812 u111 111),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4246 u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5140,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1955,(R (R (R Z5786 u60 60) u62 62) u106 106),Z1955,Z1955⟩,⟨(R u57 Z3014 57),Z7060,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z251,(R Z4501 u60 60),Z251,Z251⟩,⟨Z1180,(R Z5292 u48 48),Z1180,Z1180⟩,⟨(R Z2240 u111 111),(R Z6198 u31 31),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3495,(R Z7251 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4663 u48 48) u60 60),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5462 u62 62),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6578 u31 31) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3727,(R Z7462 u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4839 u78 78) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,⟨(R u117 Z2750 117),Z6818,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z4002 u78 78),(R Z7694 u111 111),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4301 u60 60) u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5163 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5820 u48 48) u60 60),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3100 u128 128),Z7085,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z330,(R Z4542 u60 60),Z330,Z330⟩,⟨(R u121 Z1276 121),(R (R Z5338 u62 62) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2290 u106 106),Z6310,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3563,(R Z7317 u111 111),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4724 u60 60) u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,(R (R Z5506 u60 60) u62 62),Z1499,Z1499⟩,⟨Z2634,(R Z6678 u111 111),Z2634,Z2634⟩,⟨Z3784,(R Z7513 u31 31),Z3784,Z3784⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4863 u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1808,(R Z5684 u60 60),Z1808,Z1808⟩,⟨(R u117 Z2844 117),(R Z6848 u31 31),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨(R Z4028 u78 78),(R Z7733 u31 31),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4374,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R (R Z5201 u48 48) u90 90),Z1100,Z1100⟩,⟨(R u121 Z2121 121),Z5970,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3331,Z7123,Z3331,Z3331⟩⟩,⟨⟨Z387,(R (R Z4581 u62 62) u106 106),Z387,Z387⟩,⟨Z1314,(R (R Z5376 u90 90) u106 106),Z1314,Z1314⟩,⟨(R Z2344 u111 111),Z6374,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3595,(R Z7374 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z644,(R Z4772 u78 78),Z644,Z644⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5540 u62 62),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2694,(R Z6742 u104 104),Z2694,Z2694⟩,⟨Z3839,(R Z7588 u31 31),Z3839,Z3839⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z4887 u48 48) u62 62) u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1848 68),(R Z5722 u60 60),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2927 57),(R Z6940 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z4130,(R (R Z7770 u31 31) u104 104),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4413 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1130,(R Z5261 u48 48),Z1130,Z1130⟩,⟨Z2198,Z6102,Z2198,Z2198⟩,⟨Z3422,(R Z7155 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z459,Z4625,Z459,Z459⟩,⟨Z1393,(R (R Z5405 u60 60) u90 90),Z1393,Z1393⟩,⟨(R (R Z2399 u78 78) u106 106),Z6496,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3679,(R Z7431 u111 111),Z3679,Z3679⟩⟩,⟨⟨Z666,(R (R (R Z4792 u48 48) u78 78) u90 90),Z666,Z666⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5563 u60 60),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u53 Z2724 53),Z6779,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3907,(R Z7646 u104 104),Z3907,Z3907⟩⟩,⟨⟨Z958,Z5094,Z958,Z958⟩,⟨(R u117 Z1909 117),(R (R Z5754 u48 48) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2943 121),(R Z7010 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4177 u60 60),(R (R Z7834 u104 104) u111 111),(R Z4177 u60 60),(R Z4177 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27259 ok27259)
