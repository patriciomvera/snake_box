import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s31983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539287) (lf 8117396142730743578656) (lf 90117)) (node (lf 12013887651) (lf 94566456066076) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 927843783054671926) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 124809066823768) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646745) (lf 98959536390151) (lf 103366441812024) (lf 1646745)) (node (lf 3959775243) (lf 1035945568885194780) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 102262903799866) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 95666437718062) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 927828393113272350) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 1035953266137808996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585663037532) (lf 104466222268430) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268893333) (lf 113258154016773) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 837765192095285294) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832836769) (lf 1022408385615937568) (lf 14832836769) (lf 14832836769)) (node (lf 3260711) (lf 882786897133862932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3359079) (lf 882793494203629600) (lf 1597575)) (node (lf 6641602578041397330052) (lf 927840484519739420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 113257214492726) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 124809066037336) (lf 1941731) (lf 1941731))) (node (node (lf 1663115) (lf 126450682527749) (lf 990900782289879110) (lf 1663115)) (node (lf 97318390292645) (lf 7600833264370896437278) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 125351842578508) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 1044938477039058956) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 102263507337270) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1035914784036143134) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022413881831981068) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 1044913185855619086) (lf 3227913) (lf 3227913))) (node (node (lf 1532051) (lf 117656804786262) (lf 1532051) (lf 1532051)) (node (lf 12685099188) (lf 95665833738286) (lf 12685099188) (lf 12685099188)) (node (lf 1859747) (lf 103365099675684) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 8560009908611962896406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3457393) (lf 7231952429390097743908) (lf 1613957)) (node (lf 783718705347707014) (lf 8321941532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 126451354222646) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 846758103201513484) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603766799) (lf 86866519113735) (lf 114361960742992) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 7822230222052832739358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761491) (lf 963883578277150798) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 6493920524759159963662) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230218758660702340) (lf 102259682131973) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447603) (lf 837764093791649836) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691760790363645214744) (lf 1022413881966198798) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227925) (lf 8560009907512451268628) (lf 3227925) (lf 3227925))) (node (node (lf 1288081172622204950) (lf 8926494832) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 13624713411) (lf 1026919677798301748) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 124807187660848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 891817189890899990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3441021) (lf 103365904941104) (lf 335897)) (node (lf 11342766245) (lf 8322121756) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 927843786141843514) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 855771899526119436) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574514024582) (lf 86870345105438) (lf 8560280149878373056580) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 7822257243650597011486) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974708232082422267924) (lf 1026937270790029396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443580633) (lf 846764700405596174) (lf 16443580633) (lf 16443580633))) (node (node (lf 7895918115861830975622) (lf 116553870311429) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 8412670155297269645356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 1022431474555158548) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079))) (node (node (lf 2214846493) (lf 954849988058529820) (lf 2214846493) (lf 2214846493)) (node (lf 954873085387358340) (lf 927840487606960180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076843046387410583718) (lf 15235268796) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 855774099891585056) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3277145) (lf 891816091050360864) (lf 286727)) (node (lf 55528894308389) (lf 95662612267036) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 102262098051126) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 1022435875822960708) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 9060139036) (lf 8560172056890246201400) (lf 1006739467)) (node (lf 11611234443) (lf 1035953265466703900) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967751) (lf 113258019799116) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 855785093665849356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 95666438111278) (lf 14027071633) (lf 14027071633)) (node (lf 7583703081) (lf 954849989938020382) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 125352782299236) (lf 1761367) (lf 1761367)) (node (lf 1720444884832075870) (lf 936853185627815950) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10805780629) (lf 1026937272199315540) (lf 10805780629) (lf 10805780629)) (node (lf 172631513325610) (lf 95665833558062) (lf 172631513325610) (lf 172631513325610)) (node (lf 1777873) (lf 124807187529760) (lf 1777873) (lf 1777873)) (node (lf 3457325) (lf 972858889681436692) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3178857) (lf 8560181050895361425440) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1035926877187244060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 1026937269984591926) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 5534662810227242549260) (lf 1958091) (lf 1958091))) (node (node (lf 42333143965709) (lf 8926494748) (lf 114361826525264) (lf 42333143965709)) (node (lf 95119232770189) (lf 774706005648179230) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226405969936) (lf 126452159529036) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852564565) (lf 990896381022142476) (lf 7852564565) (lf 7852564565))) (node (node (lf 46731190509587) (lf 116557158711350) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550840499) (lf 86869875327006) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 124807321583628) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195149) (lf 855766402504769556) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521685) (lf 125353251962980) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819316910) (lf 954858786836348974) (lf 12819316910) (lf 12819316910)) (node (lf 59930162274341) (lf 1044959919126413348) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277113) (lf 855780696290361366) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3359091) (lf 8117459195324550135844) (lf 319495)) (node (lf 1035923583015338118) (lf 954865381221548060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 8456634422) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 666609716973174796) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370651179753903570950) (lf 954849991481524254) (lf 127556100358238) (lf 81605370651179753903570950)) (node (lf 8707709974640019669132) (lf 810734802667208734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1026933973060452430) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 666610816484802574) (lf 2023655) (lf 2023655))) (node (node (lf 47830836387863) (lf 954865384510095418) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 837764097012875308) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384981) (lf 1022424877082640398) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 846773496901402644) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 9060728944) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 837768491838160948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1022431476434206768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260741) (lf 104463671738390) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 3359103) (lf 972881984928546864) (lf 1187975)) (node (lf 11879653541) (lf 1026933971449659420) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 954865383100809274) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040714415) (lf 720652912501719052) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 8117540278809540624454) (lf 3288473615)) (node (lf 131404458762415) (lf 927828389892030494) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311307530389) (lf 116556554960980) (lf 119311307530389) (lf 119311307530389)) (node (lf 1908921) (lf 7969714093854136991758) (lf 1908921) (lf 1908921))) (node (node (lf 1253401) (lf 126450682920965) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 963864885774172204) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995575837) (lf 1022405086409916438) (lf 51132995575837) (lf 51132995575837)) (node (lf 3244321) (lf 972880883537870868) (lf 3244321) (lf 3244321))) (node (node (lf 2214830097) (lf 86868935032860) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276696404100) (lf 954862085505450036) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498697) (lf 124807858847814) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457359) (lf 846768000148488224) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 103364831199264) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1026916379263352860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 117653516156982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 1022431477910601798) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 113254932381701) (lf 118760008024152) (lf 9597722763)) (node (lf 12550758539) (lf 126451354222620) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 116555749425228) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007219) (lf 828739303558807564) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 98964972601396) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 963857189192777758) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641470487) (lf 8456732784) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 7674728318260832927758) (lf 3293443) (lf 3293443))) (node (node (lf 14563942553) (lf 116556554731525) (lf 14563942553) (lf 14563942553)) (node (lf 12819341499) (lf 837765195719196718) (lf 12819341499) (lf 12819341499)) (node (lf 120960776274080) (lf 1022431475360464928) (lf 120960776274080) (lf 120960776274080)) (node (lf 3457327) (lf 846764700942467094) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3342697) (lf 990879885260718112) (lf 1089541)) (node (lf 56628540203047) (lf 102258474139676) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 1035945568885194806) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 855762003921321996) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017446539126980612) (lf 8455946247) (lf 120958896291932) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 783713201681711134) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 8456732748) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 882782499087351820) (lf 2007253) (lf 2007253))) (node (node (lf 83417800140907063963435012) (lf 125353251864630) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837768498751226002) (lf 8412526040109193527340) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270018969750) (lf 1022435872064864268) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326221) (lf 675621314274443284) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873855819796) (lf 125353386295396) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 21475295280) (lf 1026916381008625710) (lf 21475295280) (lf 21475295280)) (node (lf 130307766132933) (lf 124807187578918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 8560117995003019984918) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3539315) (lf 990896382766972966) (lf 1368199)) (node (lf 3825541159) (lf 102262903357468) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 963872580610654266) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 855766401967898636) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198713999) (lf 1026907583170199559) (lf 7969930296323065118788) (lf 113811198713999)) (node (lf 26941189349391) (lf 927828389891850270) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734814781461) (lf 113258020077646) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023641) (lf 855766402102116366) (lf 2023641) (lf 2023641))) (node (node (lf 84022336846697872777953286) (lf 102263641997370) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 963864884029259820) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1044959917650018318) (lf 14564384969) (lf 14564384969)) (node (lf 3293463) (lf 7969786154746709934100) (lf 3293463) (lf 3293463))) (node (node (lf 105014166282391) (lf 9060728956) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412161093) (lf 837768495193604148) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 124807187726392) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 891795195900248086) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187973) (lf 3473791) (lf 7674728336952530599984) (lf 1187973)) (node (lf 15637815465) (lf 113258154016796) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139599) (lf 963872583160873018) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 6494001588452941152268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1035922481221517356) (lf 972891875030270032) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1035914782559535134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771141) (lf 1026938370301657174) (lf 134704738771141) (lf 134704738771141)) (node (lf 1024123) (lf 6789149494732342476814) (lf 1024123) (lf 1024123))) (node (node (lf 5972893719) (lf 8926494796) (lf 5972893719) (lf 5972893719)) (node (lf 11437512780695877238806) (lf 1026915281362780204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 124807321665558) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 882809990501924884) (lf 3178789) (lf 3178789))) (node (node (lf 88521290481808) (lf 94563100622876) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 1026919678603984948) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 124809066807384) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244369) (lf 855780696961450016) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 972881983854805024) (lf 1138821)) (node (lf 125906229436579) (lf 95665967710236) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 8456339510) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1022435876628267088) (lf 811051) (lf 811051))) (node (node (lf 1171595) (lf 117653515763717) (lf 972885284268736580) (lf 1171595)) (node (lf 11068532859376786292772) (lf 8456634396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071970524325265550) (lf 1035945568885194828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 936852085981970444) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 98964368424965) (lf 12013707411) (lf 12013707411)) (node (lf 97318457376912) (lf 1026907583976079390) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151126) (lf 1022399588180606988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7969930266636251168782) (lf 3547567) (lf 3547567))) (node (node (lf 1302675) (lf 116557293273172) (lf 1302675) (lf 1302675)) (node (lf 12819325099) (lf 954858784151928878) (lf 12819325099) (lf 12819325099)) (node (lf 811043) (lf 1044959918857977888) (lf 811043) (lf 811043)) (node (lf 3391797) (lf 7674566193072293806102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3285391) (lf 846773497975144484) (lf 565253)) (node (lf 88859811120685952419553286) (lf 117653515976732) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 1035953265466703926) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 7969633027961332547596) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 86870344515614) (lf 936857586895552582) (lf 774698310208405636)) (node (lf 103915460010125) (lf 783713204902936606) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 954876379156611150) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 972854491634925580) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283283) (lf 8321941509) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 1026915279751790636) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106603545) (lf 1022398488803180558) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 855771900062990356) (lf 3260687) (lf 3260687))) (node (node (lf 18144022421519) (lf 126452763689062) (lf 18144022421519) (lf 18144022421519)) (node (lf 175925618933792) (lf 95665834033198) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 972880883672088598) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598021) (lf 3219847) (lf 891816092124102704) (lf 598021)) (node (lf 7046766629) (lf 117653516156956) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 102262903504954) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 675616916227932172) (lf 8523735143) (lf 8523735143))) (node (node (lf 6420178585566483398790) (lf 86869740339205) (lf 8117540277710028996676) (lf 6420178585566483398790)) (node (lf 11142328842871013457934) (lf 86868935229470) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48933972254741) (lf 8486466160781729382484) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577667257) (lf 8117243010447808053262) (lf 16577667257) (lf 16577667257))) (node (node (lf 118207768879251) (lf 102263037575173) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 7896134299634698403884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777865) (lf 124807187431444) (lf 1777865) (lf 1777865)) (node (lf 3391773) (lf 7674674278363839266836) (lf 3391773) (lf 3391773))) (node (node (lf 12819095695) (lf 86865042718748) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115941660810297348) (lf 98964368621620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 972859989193064470) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 8926511111) (lf 8117504237917893689392) (lf 1253521)) (node (lf 3020251171) (lf 116555749425180) (lf 3020251171) (lf 3020251171)) (node (lf 52232104534031) (lf 1026922978078392378) (lf 52232104534031) (lf 52232104534031)) (node (lf 958563) (lf 855780695619272716) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 94566926483500) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 7896134291938117009438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 1035945570361720918) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436586065756268) (lf 7674638246268285353998) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 963883579015348302) (lf 3825475609) (lf 3825475609)) (node (lf 3825655833) (lf 94566456623148) (lf 3825655833) (lf 3825655833)) (node (lf 1576312102153994270) (lf 1022435872735952918) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326245) (lf 104463537520660) (lf 3326245) (lf 3326245))) (node (node (lf 11208532131) (lf 1026915279751708700) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 98964368916532) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960214593576) (lf 127555966140515) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3490133) (lf 846777895753285664) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 828750298675085344) (lf 155653)) (node (lf 8338730055520019054755) (lf 810743593928343580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 963872580610506806) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 127558584090728) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646761) (lf 98965106622492) (lf 990896383974932536) (lf 1646761)) (node (lf 11745468587) (lf 117655261069340) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929432590) (lf 102263038017594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974899) (lf 8117360102938608271372) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 954858787440328750) (lf 11879456909) (lf 11879456909)) (node (lf 7583703087) (lf 7896161313535881281566) (lf 7583703087) (lf 7583703087)) (node (lf 9002984002601856041108) (lf 1035953267077333092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 990895281644732430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780631) (lf 113258624172110) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 95662612332590) (lf 1531963) (lf 1531963)) (node (lf 1810641) (lf 1022413883174158368) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 8117459186528457113620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3408231) (lf 7674737335355692335136) (lf 1204363)) (node (lf 8412490009117514285188) (lf 954862082686615580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 113258019799094) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 7516422149) (lf 108864268386374) (lf 1155085)) (node (lf 103915728511147) (lf 7895981169550786134046) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843418129) (lf 125352647884876) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 882809989965053964) (lf 8389566565) (lf 8389566565))) (node (node (lf 1466515) (lf 8926101558) (lf 1466515) (lf 1466515)) (node (lf 3959873587) (lf 1035914784170360862) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1022418279878557708) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 5903633724897170210836) (lf 3260681) (lf 3260681))) (node (node (lf 1532043) (lf 117656066375685) (lf 1532043) (lf 1532043)) (node (lf 12685099180) (lf 8486430111093989425198) (lf 12685099180) (lf 12685099180)) (node (lf 1876069) (lf 124807187562532) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 855774099220496406) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7305739405685070168100) (lf 1105927)) (node (lf 8486285992611741450374) (lf 8456159260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 126452159529014) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 855765302456254476) (lf 7315693613) (lf 7315693613))) (node (node (lf 43432789811215) (lf 86870478913566) (lf 990910678028746840) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 7896017198347805163550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 963883578411368526) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 846758103335731214) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 102263507484730) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 7822257251347178405932) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854838808) (lf 103363623280654) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077))) (node (node (lf 1288081172622204942) (lf 9060712560) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 14161584323) (lf 98963563135028) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 104465416609840) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178821) (lf 936853186164686870) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598041) (lf 3473789) (lf 1044938479454978096) (lf 598041)) (node (lf 11879653543) (lf 8456339484) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 927843786276061242) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449731119) (lf 7231844329804901122060) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 86870479323166) (lf 7969930297422576746566) (lf 1187857)) (node (lf 97318524477583) (lf 837756399626174494) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726246480931749908) (lf 1026937271729553492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443580601) (lf 855771899660337166) (lf 16443580601) (lf 16443580601))) (node (node (lf 963853893275631750) (lf 116557158711372) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 954857687458938924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14765670602) (lf 1022435872601735188) (lf 14765670602) (lf 14765670602)) (node (lf 3522847) (lf 104466222317588) (lf 3522847) (lf 3522847))) (node (node (lf 2214846489) (lf 963857187447488540) (lf 2214846489) (lf 2214846489)) (node (lf 1026930679425286276) (lf 927840487741177908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 107764756799556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 7305649331493499338784) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3293529) (lf 936852087324147744) (lf 155659)) (node (lf 55528894341157) (lf 927837185984806940) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 102262903357494) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 1022438074846249028) (lf 1007725) (lf 1007725))) (node (node (lf 2885787659) (lf 102263641554972) (lf 8560280143281303289912) (lf 2885787659)) (node (lf 11745452195) (lf 125351842578460) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 113258154016844) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 7231952416195958210572) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 95666438127662) (lf 14027202705) (lf 14027202705)) (node (lf 7583703057) (lf 954849990743326750) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 126452159610982) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 990896381156360206) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 116555749425157) (lf 12416393365) (lf 12416393365)) (node (lf 1414197357163462698) (lf 95665967775790) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14564335777) (lf 124807321747488) (lf 14564335777) (lf 14564335777)) (node (lf 3359023) (lf 990873288190951444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3211625) (lf 7969930276531855818784) (lf 1597587)) (node (lf 1368103) (lf 98963563118620) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 116555749425206) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 5903597691702104670220) (lf 1958059) (lf 1958059))) (node (node (lf 42334217805837) (lf 9060712476) (lf 990910677894529112) (lf 42334217805837)) (node (lf 103915460059277) (lf 774706005782396958) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448521) (lf 126452293746764) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 104463000649740) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 117656670355510) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 783720898263105580) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 1022424876948422668) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244301) (lf 7674521155976508391444) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 125352647884805) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819316894) (lf 954858786970566702) (lf 12819316894) (lf 12819316894)) (node (lf 107598678076773038304280644) (lf 1022413883576811558) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 792716004097916950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3391859) (lf 846773498109362214) (lf 581639)) (node (lf 1384489) (lf 963872580610506780) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 8456732726) (lf 1695947) (lf 1695947)) (node (lf 15906676909) (lf 5903633720499123699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723237347941498886) (lf 963857187447488519) (lf 7674737355146901635140) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 810734802801426462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 1026933973194670158) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 5903633721598635327502) (lf 2023639) (lf 2023639))) (node (node (lf 30238650327059) (lf 102262098051077) (lf 30238650327059) (lf 30238650327059)) (node (lf 99517816152213) (lf 837764097147093036) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 1022425976594284558) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 855780696156143636) (lf 3211543) (lf 3211543))) (node (node (lf 10805829775) (lf 8456732677) (lf 10805829775) (lf 10805829775)) (node (lf 1613893) (lf 7822257255745224917044) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1022435874480783408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293509) (lf 882787996645490710) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 3383707) (lf 990896383438061616) (lf 1253511)) (node (lf 12416524453) (lf 1035941170838618140) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 954865383906115642) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407076245678) (lf 6493992581253686394892) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957263) (lf 94566926090284) (lf 972886377472131142) (lf 5435957263)) (node (lf 131403519221903) (lf 954849988058906654) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 116556689178708) (lf 117112149942421) (lf 117112149942421)) (node (lf 1777849) (lf 8117288046444081840142) (lf 1777849) (lf 1777849))) (node (node (lf 1677910037) (lf 7516815365) (lf 1677910037) (lf 1677910037)) (node (lf 11437512781245968695334) (lf 963864886579478572) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718556701) (lf 1022408384944848918) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277089) (lf 990895282047385620) (lf 3277089) (lf 3277089))) (node (node (lf 10625473221738958618640) (lf 86869740339228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 963869283820683316) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 114361826566224) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490127) (lf 855775199403229216) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 1044938478381236256) (lf 548883)) (node (lf 95119098552483) (lf 1035923578652311580) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489772093574) (lf 125351037075510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 1022435875957178438) (lf 909387) (lf 909387))) (node (node (lf 1155211) (lf 113258757996572) (lf 120959031279708) (lf 1155211)) (node (lf 1417261) (lf 126452159528988) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 116556554731596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 104466222252044) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 954862085975212084) (lf 5570224147) (lf 5570224147)) (node (lf 797232803100295312) (lf 963857189998084126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 47834326425623) (lf 124807724097604) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 882783598598979598) (lf 3416479) (lf 3416479))) (node (node (lf 14564139161) (lf 116557159039060) (lf 14564139161) (lf 14564139161)) (node (lf 12685107379) (lf 837765196524503086) (lf 12685107379) (lf 12685107379)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491)) (node (lf 3211569) (lf 855771900197208086) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106501) (lf 3359083) (lf 1044923081460269088) (lf 106501)) (node (lf 88858040197222780681601030) (lf 5100716060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 117655261069366) (lf 15638012103) (lf 15638012103)) (node (lf 1071986468854513834) (lf 7231763265011608305676) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81000834017453136398098436) (lf 9060728860) (lf 127555966140510) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 7822203200455068467230) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 7896161339924160348238) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 8117459182130410602508) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 125351036895239) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 810742499382820908) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 1022438071088152588) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383))) (node (node (lf 1279072873855819788) (lf 126451354222597) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 21475295264) (lf 1035923579323858990) (lf 21475295264) (lf 21475295264)) (node (lf 130307766132901) (lf 124807321796646) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 104466222333974) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3252619) (lf 846777896827027504) (lf 1630343)) (node (lf 7046766631) (lf 102263037575196) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 1026922976333365306) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751535) (lf 7305586270103599759372) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955787) (lf 1035914784774340638) (lf 8117504248913009967172) (lf 113810124955787)) (node (lf 26941189316623) (lf 954849988058726430) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076869) (lf 113258154295374) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023609) (lf 7231799294908138962958) (lf 2023609) (lf 2023609))) (node (node (lf 84023517438318590189256710) (lf 102262903357445) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 94565516804140) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 675621314609987604) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 8117360107336654782484) (lf 3326231) (lf 3326231))) (node (node (lf 105014166282383) (lf 774706000279355420) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 954862082686812212) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 124807321944120) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 7969930271034297679894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253509) (lf 3506559) (lf 8117450194722365145136) (lf 1253509)) (node (lf 15637881001) (lf 963886874261880860) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 963872583295090746) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 846767998806310924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 94566926385196) (lf 8560262142076933308496) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 86868935409694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307415701) (lf 1026938371106963542) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 846767998940528654) (lf 1040507) (lf 1040507))) (node (node (lf 2214797333) (lf 8926511180) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1026915281496997932) (lf 1515577) (lf 1515577)) (node (lf 52232641437727) (lf 1022424877619511318) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195173) (lf 936853186030469140) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 927836086473162780) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1026919679543509044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 120958896332892) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260753) (lf 7305703374689027883040) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 990896382364319776) (lf 1204357)) (node (lf 99517413531813) (lf 98959670804508) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 954876376337989686) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 124808529166416) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 117653515763719) (lf 990899682778251332) (lf 11476787339)) (node (lf 11068532859376786292748) (lf 8456732700) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 117655261069388) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 972880883000999948) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 98964972994612) (lf 14161191059) (lf 14161191059)) (node (lf 97318323159184) (lf 1026907584781385758) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038389123694614) (lf 1022405085738827788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3383707) (lf 8117504219226196017166) (lf 3383707) (lf 3383707))) (node (node (lf 12550660235) (lf 1035945571099918422) (lf 12550660235) (lf 12550660235)) (node (lf 855787295844221098) (lf 963865983540887598) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876195) (lf 1022408385884373028) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 7969714098252183502870) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3375473) (lf 7231916400593078714404) (lf 1155205)) (node (lf 127004935774371) (lf 125351036895260) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564335817) (lf 125351842578486) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 639588119208902668) (lf 7584194637) (lf 7584194637))) (node (node (lf 94567463469188) (lf 86865042718727) (lf 990900782424096838) (lf 94567463469188)) (node (lf 130304812884133) (lf 783713205037154334) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745107) (lf 8412679181188222074958) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 990868890144440332) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 8926494774) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530148) (lf 94565516623916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549287205854937160) (lf 1022405085873045518) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 52229017165847) (lf 126452763705446) (lf 52229017165847) (lf 52229017165847)) (node (lf 1597507) (lf 95665968250926) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 1044959919260631078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440961) (lf 990895282181603350) (lf 3440961) (lf 3440961)))) (node (node (node (lf 204817) (lf 3375485) (lf 936852088397889584) (lf 204817)) (node (lf 3825606697) (lf 125351037075484) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 102263037722682) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 6493974566855176880140) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600770206283894702214) (lf 86870345089054) (lf 972885277960503364) (lf 7600770206283894702214)) (node (lf 11142328842871013425166) (lf 86869740535838) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995510293) (lf 963886876006727764) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007273) (lf 8559964868217642598414) (lf 2007273) (lf 2007273))) (node (node (lf 118208171548823) (lf 102263507894330) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 927836089560449068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777817) (lf 124807321649172) (lf 1777817) (lf 1777817)) (node (lf 3490077) (lf 7969822183543728963604) (lf 3490077) (lf 3490077))) (node (node (lf 105014031999119) (lf 837756396002066460) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943860034904068) (lf 98964502839348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 990874387702579222) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384593) (lf 86870478536732) (lf 104466222612536) (lf 1384593)) (node (lf 3959791659) (lf 116556554731548) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 1035930176393625658) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 7231916387398939181068) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 94566926499884) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 8486430102297896402974) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 117656066588758) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756252) (lf 792711606051405838) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972959257) (lf 113257214492677) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 94566456721452) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1576329145188204574) (lf 1022438071759241238) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3162407) (lf 1044939577087557652) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1035922479140667420) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 98964503134260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257893) (lf 127558584074344) (lf 15638257893) (lf 15638257893)) (node (lf 3408215) (lf 855785095008026656) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 104466222415904) (lf 90119)) (node (lf 1351717) (lf 95661135872028) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1026922976333217846) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 1022425980218163268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793767374980) (lf 8925921308) (lf 104465953439800) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 117656066375708) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300615) (lf 102263038115898) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 95666438012974) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 8412670147600688250910) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 125352647983204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141422) (lf 103363623239694) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12416393367) (lf 113258758389838) (lf 12416393367) (lf 12416393367)) (node (lf 1414197357163462698) (lf 963865983540707374) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832771233) (lf 1022418281220735008) (lf 14832771233) (lf 14832771233)) (node (lf 3375405) (lf 891794096388620308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3424615) (lf 7969885240535582031904) (lf 1335435)) (node (lf 8412526037914533249156) (lf 963869282075574300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 113258154016822) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 127558583386206) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 8926396444) (lf 972891881338503248) (lf 42333143932939)) (node (lf 97318390292621) (lf 8412490003615593103390) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 125352782102604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566549) (lf 936853185493598220) (lf 8389566549) (lf 8389566549))) (node (node (lf 1728659) (lf 113254932594693) (lf 1728659) (lf 1728659)) (node (lf 3691405347) (lf 86869741010974) (lf 3691405347) (lf 3691405347)) (node (lf 118211661586583) (lf 103363489062924) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449))) (node (node (lf 102265185779850) (lf 117656804884566) (lf 102265185779850) (lf 102265185779850)) (node (lf 12685050028) (lf 927837189072076846) (lf 12685050028) (lf 12685050028)) (node (lf 64328477483045) (lf 1022424878559035428) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178809) (lf 6789149499130388987926) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3506545) (lf 104466222448676) (lf 122887)) (node (lf 1035920284480454790) (lf 102259682131996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996995) (lf 126452293746742) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 7231790286609372577804) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863667727) (lf 927828389891653637) (lf 120959030509660) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 8412526032412612132894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 8486529207877977800782) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 855765302590472206) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087250813060) (lf 102259682131975) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 8412553061706957799468) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549287205720621080) (lf 124807187382286) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3293461) (lf 6789140490831622602772) (lf 3293461) (lf 3293461))) (node (node (lf 10551960966121102950414) (lf 8926511216) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 13624729795) (lf 98964368441396) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 124807321878576) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 972881983183716374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598057) (lf 3506557) (lf 891817191635730480) (lf 598057)) (node (lf 12416524455) (lf 954876376337989660) (lf 12416524455) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 7896161328929044070458) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 7674566187574735667212) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 810742499852582956) (lf 8117504250012521594950) (lf 1140973581)) (node (lf 131403519221927) (lf 837756400431480862) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400518164) (lf 1035944470044786772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443449529) (lf 7231844330904412749838) (lf 16443449529) (lf 16443449529))) (node (node (lf 963857191877664902) (lf 117653516156933) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424645268) (lf 8412679162496524402732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 124804502634516) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 882808890990297108) (lf 3178785) (lf 3178785))) (node (node (lf 2214846481) (lf 1026907583170199580) (lf 2214846481) (lf 2214846481)) (node (lf 8412670170696942895236) (lf 8412670159695316156468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 124807724630084) (lf 1908841) (lf 1908841)) (node (lf 3408207) (lf 8560027928508030550048) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 972880884343177248) (lf 286731)) (node (lf 88253503491431971867082756) (lf 954858784151683100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 102263037575222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 124807723860036) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 5100503045) (lf 107764891746372) (lf 5033271307)) (node (lf 12550791339) (lf 125352647884828) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 963886874261880908) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007267) (lf 7674674273965792755724) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 95666572345390) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 954849990877544478) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 126452293828710) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 104463134867470) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 116557158940756) (lf 14563877013) (lf 14563877013)) (node (lf 1414197357163462698) (lf 837765193303277614) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1777825) (lf 1022424878290599968) (lf 1777825) (lf 1777825)) (node (lf 3408175) (lf 6493974572352735019030) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597603) (lf 3260777) (lf 936836689732173856) (lf 1597603)) (node (lf 30239724216359) (lf 98964368424988) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 116556688949302) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 6493893502061884063756) (lf 1859787) (lf 1859787))) (node (node (lf 80999653353768227677749252) (lf 8455946245) (lf 118759873036376) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 6641611579735509680158) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448465) (lf 8322416716) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 1044939576550686732) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 117653515976711) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 783720901484331052) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 1022425976460066828) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260685) (lf 7969669061156398088212) (lf 3260685) (lf 3260685))) (node (node (lf 51129237020685) (lf 125353252061284) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819218590) (lf 963865985285799982) (lf 12819218590) (lf 12819218590)) (node (lf 107598678076773038304280612) (lf 1022418281623388198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 855785094336938006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3424627) (lf 104466222465062) (lf 1171591)) (node (lf 2751782949) (lf 1035930175722176540) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 927843783054819386) (lf 13893197963) (lf 13893197963)) (node (lf 15906668716) (lf 6051207673089068548108) (lf 15906668716) (lf 15906668716))) (node (node (lf 81605370723245044590043142) (lf 963857190736281630) (lf 891820484667686980) (lf 81605370723245044590043142)) (node (lf 1433647) (lf 837756396002263070) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1035941171509903438) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 6493929531958414721038) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830836371475) (lf 102263507779642) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447589) (lf 927836086473424940) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777879) (lf 1022431474152505358) (lf 1777879) (lf 1777879)) (node (lf 3227927) (lf 7231916391796985692180) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 8926511228) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128323) (lf 837768494254080052) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214755541699262988326) (lf 1044959919931719728) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342661) (lf 7969885235038023893014) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 3408255) (lf 104465416568880) (lf 1384583)) (node (lf 15637749925) (lf 113257214492700) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 954865384040333370) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 7305649320498383061004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731789) (lf 954857687928700972) (lf 8560262136579375169606) (lf 2214731789)) (node (lf 105015105872015) (lf 963857187447865374) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510599237829) (lf 116556689277012) (lf 121510599237829) (lf 121510599237829)) (node (lf 15638143161) (lf 8560009904213916385294) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214797335) (lf 8926396492) (lf 2214797335) (lf 2214797335)) (node (lf 11437512781245968695318) (lf 963864886713696300) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718491165) (lf 103364160151574) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293473) (lf 103364025892884) (lf 3293473) (lf 3293473))) (node (node (lf 10805829785) (lf 86869874556956) (lf 10805829785) (lf 10805829785)) (node (lf 47834058006599) (lf 963869284625989684) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 124808529936464) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178833) (lf 8560036935707285307424) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 882809991307231264) (lf 548899)) (node (lf 99517413499043) (lf 95665028186140) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 7516815414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 124807858077766) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 116553869918213) (lf 12752224350) (lf 11476770955)) (node (lf 26941055082509) (lf 126452293746716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656526) (lf 116556688949324) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023635) (lf 882808890453426188) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409704) (lf 963857190132301854) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232641372183) (lf 1022395190134030348) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7969885230639977381902) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576596) (lf 116557159055444) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107371) (lf 837765196658720814) (lf 12685107371) (lf 12685107371)) (node (lf 843875) (lf 1022438072430329888) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 7231844335302459260950) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3391851) (lf 6789149506826970382372) (lf 172037)) (node (lf 88859811084653856798556166) (lf 113254932594716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 117656066375734) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7305550241306580729868) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 774706006252159006) (lf 972885284402954308) (lf 774698310208405636)) (node (lf 130304812916909) (lf 7895990176750040891422) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704933443) (lf 954876378217087054) (lf 5704933443) (lf 5704933443)) (node (lf 16443547861) (lf 891789698342109196) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840614172431630340) (lf 126452763508790) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 94563100704812) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 124803965763596) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 6789122476433113088020) (lf 3211535) (lf 3211535))) (node (node (lf 1279072873654419468) (lf 126452763590758) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475229728) (lf 1035923580129165358) (lf 21475229728) (lf 21475229728)) (node (lf 134705812644037) (lf 1022424878693253158) (lf 134705812644037) (lf 134705812644037)) (node (lf 3350935) (lf 891816090379272214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 139269) (lf 3449251) (lf 104466222546992) (lf 139269)) (node (lf 3288670245) (lf 113254932774940) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140427) (lf 1035930175722324026) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211023) (lf 7674521151578461880332) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198697611) (lf 86870344990750) (lf 936856480941473860) (lf 113811198697611)) (node (lf 61026184060967) (lf 963857187447685150) (lf 61026184060967) (lf 61026184060967)) (node (lf 51133264076821) (lf 113258154393678) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577798361) (lf 7305586271203111387150) (lf 16577798361) (lf 16577798361))) (node (node (lf 84023517546404981246148614) (lf 102263507877946) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 94566322110508) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777877) (lf 1022405086275698708) (lf 1777877) (lf 1777877)) (node (lf 3522841) (lf 792714904586289172) (lf 3522841) (lf 3522841))) (node (node (lf 10671546511) (lf 783713199668314140) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 963869282075770932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1022424879901212728) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260743) (lf 936831192174034966) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384581) (lf 3539327) (lf 8117459201921619902512) (lf 1384581)) (node (lf 1400875) (lf 1026937269984591900) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1026922977138868282) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 6789194529629104635916) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 94565516541959) (lf 990906273539784784) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 86869740716062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771093) (lf 1026938371241181270) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007675) (lf 846773496498749454) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 9060728908) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 1035922480751755308) (lf 3825655861) (lf 3825655861)) (node (lf 69825364418591) (lf 1022425977131155478) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260709) (lf 972881983049498644) (lf 3260709) (lf 3260709))) (node (node (lf 2617548835) (lf 954857684640038940) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1035926877858742324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 124809335242844) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342673) (lf 7674638256163890004000) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 104464342827040) (lf 1138823)) (node (lf 125905692598437) (lf 837768490630152220) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 963883575726948406) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 1044959922079203408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 117656804573212) (lf 107764756758596) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 774706000950558750) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843434573) (lf 117656066375756) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 990895281510514700) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 98964973010996) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 1026907584915603486) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1022407284762116108) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 972855591146553358) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 117655261069317) (lf 1302667) (lf 1302667)) (node (lf 103916399665325) (lf 1026916379263598638) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 1022413883442593828) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 8117288050842128351254) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3408241) (lf 7969786163542802956324) (lf 1220741)) (node (lf 127005338443943) (lf 126450682740764) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 125352647884854) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 6493920523659648335884) (lf 7584194605) (lf 7584194605))) (node (node (lf 94567664820356) (lf 86870478733342) (lf 108864402604102) (lf 94567664820356)) (node (lf 130303739076749) (lf 810734797969588254) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 8486466157483194499150) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 5534689832924518449166) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 8926511158) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716797751741530132) (lf 94566321930284) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691760790363645214744) (lf 1022407284896333838) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 52229017165839) (lf 126452897923174) (lf 52229017165839) (lf 52229017165839)) (node (lf 4765294659) (lf 95665968349230) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022418282294476848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473729) (lf 103364160110614) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335889) (lf 3391869) (lf 972880885416919088) (lf 335889)) (node (lf 7046832169) (lf 126450682920988) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 7822347331036307374138) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 6789122472035066576908) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 86869740339207) (lf 8560262135479863541828) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 86869874753566) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400632900) (lf 963886876812034132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007257) (lf 6493974567954688507918) (lf 2007257) (lf 2007257))) (node (node (lf 118208171532435) (lf 102263037575175) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 927836089694666796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1022424877485293588) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 8117396136133673811988) (lf 3522845) (lf 3522845))) (node (node (lf 855771900802154638) (lf 86866519113756) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125908377182403) (lf 7822347327737772490804) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 1044959920468590648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 1044917583902130198) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646737) (lf 94566925828124) (lf 891816092660973624) (lf 1646737)) (node (lf 3020251147) (lf 116556688949276) (lf 3020251147) (lf 3020251147)) (node (lf 100949364644900102929465414) (lf 1035930177198932026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 7305703363693911605260) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 94567060717612) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365801) (lf 927828392173748254) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406084) (lf 117656200806486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065690716) (lf 855785093800067086) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5973155865) (lf 113258624057422) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 810743595539005486) (lf 12416622761) (lf 12416622761)) (node (lf 14832836817) (lf 124804636852246) (lf 14832836817) (lf 14832836817)) (node (lf 3211559) (lf 7674728321559367811092) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 94565516541980) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 98964503232564) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257865) (lf 124807724646468) (lf 15638257865) (lf 15638257865)) (node (lf 3424599) (lf 7674674284960909033504) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 882808891795603488) (lf 155655)) (node (lf 55528894275619) (lf 837765192095219740) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 1035930175722176566) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1022431477776384068) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 3624108039) (lf 8117450199120411656248) (lf 1138699)) (node (lf 12550774955) (lf 117656200593436) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 113257214492748) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 846777894411108364) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 95665833492485) (lf 11879587985) (lf 11879587985)) (node (lf 7583703085) (lf 8486457123895660675102) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 125352782200932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884832141406) (lf 891817189354029070) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 14563877015) (lf 963886877550231636) (lf 14563877015) (lf 14563877015)) (node (lf 172631513325618) (lf 95665028251694) (lf 172631513325618) (lf 172631513325618)) (node (lf 1810593) (lf 103364831240224) (lf 1810593) (lf 1810593)) (node (lf 3440941) (lf 936830092662407188) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3457383) (lf 891800693458386976) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1026919677798285340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 963886874261880886) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 5460875833932270125068) (lf 1958115) (lf 1958115))) (node (node (lf 24740957921293) (lf 9060614172) (lf 990906279848018000) (lf 24740957921293)) (node (lf 103915460059301) (lf 774706004842872862) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716465226540187664) (lf 126451354222668) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566517) (lf 972881982512627724) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 113258623778870) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 86869875228702) (lf 3691405331) (lf 3691405331)) (node (lf 135804116066455) (lf 124807187365900) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 846759203250028564) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 117656804900950) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911243935) (lf 954858786031042606) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 1022435873675477028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 846773497035620374) (lf 3227961) (lf 3227961)))) (node (node (node (lf 188423) (lf 3539313) (lf 8117450188125295378468) (lf 188423)) (node (lf 1035923583082487942) (lf 927843783054671900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996939) (lf 8322416694) (lf 5167996939) (lf 5167996939)) (node (lf 8389500973) (lf 7969660049559096819724) (lf 8389500973) (lf 8389500973))) (node (node (lf 81604190059559036492267526) (lf 927828393717252126) (lf 1044956072580546652) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 810734801861902366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 1026933972255146062) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 7674512145478718750734) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 927843783054671877) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 837764096207568940) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384981) (lf 124807321600014) (lf 14564384981) (lf 14564384981)) (node (lf 3326229) (lf 846767999343181844) (lf 3326229) (lf 3326229))) (node (node (lf 1288081172555022350) (lf 8456634375) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14161600707) (lf 98964502659124) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1022424879364341808) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 990896381693231126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 936853187909517360) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 963883575726948380) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 8412670162993851039802) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 7969714092754625363980) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 94566925910060) (lf 8560226107782356140102) (lf 2214731791)) (node (lf 105015240155279) (lf 837756400565698590) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530437) (lf 1035944470984310868) (lf 119311307530437) (lf 119311307530437)) (node (lf 1908953) (lf 7674566188674247294990) (lf 1908953) (lf 1908953))) (node (node (lf 963857191810515078) (lf 117656804573260) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772796967) (lf 8486466138791496826924) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556749) (lf 1044959918052671508) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211553) (lf 936852086518841364) (lf 3211553) (lf 3211553))) (node (node (lf 2214830105) (lf 1035914782559158300) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 954862084565925940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243941) (lf 108864268427334) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440975) (lf 6789149504627947126816) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 990895282852692000) (lf 548875)) (node (lf 88255274378863047984037892) (lf 963865983540641820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 116553870311478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1044959921273897028) (lf 892971) (lf 892971))) (node (node (lf 5033287691) (lf 8926101532) (lf 114361961513040) (lf 5033287691)) (node (lf 12550758563) (lf 125352782102556) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 1026937269984591948) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007251) (lf 8117396131735627300876) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 98964972421172) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 8412679154799943008286) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 126452293927014) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 7305793436785970806798) (lf 3195139) (lf 3195139))) (node (node (lf 12416458905) (lf 116557293158484) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 7822257252446690033710) (lf 105016045559987) (lf 105016045559987)) (node (lf 1712289) (lf 1022425977802244128) (lf 1712289) (lf 1712289)) (node (lf 3440943) (lf 6789122477532624715798) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 972865486751203360) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 98964502642716) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 1026938369496236086) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 846754804666581004) (lf 1859755) (lf 1859755))) (node (node (lf 81000833945388945089052676) (lf 8926511132) (lf 1044953873423073368) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 783713200205316126) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791167120) (lf 8456634444) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007269) (lf 8117450174931155845132) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 125351036895237) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 783720901618548780) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 8117243013746342936596) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 125353252077668) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 3825606689) (lf 1026916380874407982) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 103365233893414) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 7969822184643240591382) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3473779) (lf 1044938478783889446) (lf 1237127)) (node (lf 3288670247) (lf 102262098051100) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 954865381221695546) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 846759202713157644) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 1026907583170199557) (lf 8560181070686570725444) (lf 113810124972175)) (node (lf 26941189349415) (lf 86866519310366) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 1035941172449427534) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023657) (lf 846759202847375374) (lf 2023657) (lf 2023657))) (node (node (lf 47832447049751) (lf 102262098051079) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 954857684640301100) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1022435872199081998) (lf 14564384921) (lf 14564384921)) (node (lf 3277079) (lf 7674638249566820237332) (lf 3277079) (lf 3277079))) (node (node (lf 88521357582479) (lf 8456732679) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505150531) (lf 837768495059386420) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563297027211302) (lf 103366441852984) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 8117459187627968741398) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 3441023) (lf 1044939578966605872) (lf 1646727)) (node (lf 12416589993) (lf 113258019799068) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784587) (lf 963872582355566650) (lf 52232238784587) (lf 52232238784587)) (node (lf 62129454063665) (lf 7969732107153134878732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1026915282100977708) (lf 990900775981645894) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 1026907583170576414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237781) (lf 8486529212276024311894) (lf 121510599237781) (lf 121510599237781)) (node (lf 1108019664322756792) (lf 855774098683625486) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410071) (lf 8322121733) (lf 3825410071) (lf 3825410071)) (node (lf 11437512781245968597014) (lf 1026915280557473836) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810645) (lf 124807187447830) (lf 1810645) (lf 1810645)) (node (lf 3326241) (lf 1044938477575929876) (lf 3326241) (lf 3326241))) (node (node (lf 10805829777) (lf 94561624227868) (lf 10805829777) (lf 10805829777)) (node (lf 47834057990211) (lf 963869284760207412) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243881) (lf 118759873077336) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211601) (lf 846773497706709024) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 936853186835775520) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 95665833492508) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 8322121782) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 1044959921408114758) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 116557158711324) (lf 127556101046376) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 8322416668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1071971074416623758) (lf 1026938369496236108) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023603) (lf 891816089708183564) (lf 2023603) (lf 2023603))) (node (node (lf 1220755) (lf 98964972896308) (lf 1220755) (lf 1220755)) (node (lf 97318457409680) (lf 8486529181489698734110) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 1022398488668962828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 8117459183229922230286) (lf 3514795) (lf 3514795))) (node (node (lf 12550660243) (lf 116556688949255) (lf 12550660243) (lf 12550660243)) (node (lf 12819325107) (lf 927837185985052718) (lf 12819325107) (lf 12819325107)) (node (lf 811075) (lf 124805307940896) (lf 811075) (lf 811075)) (node (lf 3375413) (lf 7305631311597431685142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3457387) (lf 8560036937906308562980) (lf 303109)) (node (lf 88859811120682653817520134) (lf 116553870131228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 117656200593462) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 7674485122781442850828) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174300680324) (lf 783713205641134110) (lf 990899682912469060) (lf 79174300680324)) (node (lf 130304007577741) (lf 783713204097630238) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 954876379022393422) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 936825694615896076) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840616371656237060) (lf 8926396470) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 963864884029079596) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 1044959917515800588) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 846764700808249364) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 126452159528965) (lf 1302559) (lf 1302559)) (node (lf 175925618933792) (lf 1035923580263383086) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 1022425978204897318) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375425) (lf 936852086653059094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335877) (lf 3187075) (lf 882808892869345328) (lf 335877)) (node (lf 3825541157) (lf 116553870311452) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 102262098198586) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 8117243009348296425484) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198828687) (lf 86870479208478) (lf 8560226106682844512324) (lf 113811198828687)) (node (lf 11142328842871013457958) (lf 1026907583170396190) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 64327403610181) (lf 8412679184486756958292) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577798329) (lf 7969669057857863204878) (lf 16577798329) (lf 16577798329))) (node (node (lf 84023517546408279848181766) (lf 102263642095674) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 94566456328236) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368537) (lf 103364025933844) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 846777894947979284) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 810734797835190300) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 98963563315252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1022425979412856888) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293511) (lf 8117540252421261557782) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646725) (lf 8926494727) (lf 891809489551409200) (lf 1646725)) (node (lf 3154485291) (lf 1035944469373550620) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 1026922977944174650) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 846773496364531724) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 94566321848325) (lf 990910671586295896) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 86869874933790) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 1035945569556414550) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347548) (lf 855780695753490446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893717) (lf 963883575726948357) (lf 5972893717) (lf 5972893717)) (node (lf 3825655849) (lf 94566322405420) (lf 3825655849) (lf 3825655849)) (node (lf 69825364353055) (lf 1022431474689376278) (lf 69825364353055) (lf 69825364353055)) (node (lf 3309861) (lf 990896381559013396) (lf 3309861) (lf 3309861))) (node (node (lf 3422855203) (lf 963864884028997660) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821732469624815622) (lf 1035926878798266420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 12617277534) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424597) (lf 792721501656055840) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1044939577892864032) (lf 1204359)) (node (lf 125906229502117) (lf 98961147199516) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1026933971449659446) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 1022438076188426328) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 125353386082332) (lf 972886383780364358) (lf 1400971)) (node (lf 11068532859376786243596) (lf 774706002426953758) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62127843434513) (lf 117656200593484) (lf 62127843434513) (lf 62127843434513)) (node (lf 1108019663920054450) (lf 103363489021964) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 98965107228724) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1035914783230836766) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1022408384273760268) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 990869989656068110) (lf 3211529) (lf 3211529))) (node (node (lf 1532063) (lf 117656670568534) (lf 1532063) (lf 1532063)) (node (lf 103916332548268) (lf 1035923578652557358) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859779) (lf 1022418281489170468) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 720658410059857942) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3441009) (lf 8117360116132747804708) (lf 1351813)) (node (lf 127005338427555) (lf 7516635164) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 125352782102582) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 6789068428839538032652) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 86866519113733) (lf 990906279982235728) (lf 1171471)) (node (lf 130304812884109) (lf 810734799445983262) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 963883577471844430) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 5903624714399380570126) (lf 8523800663) (lf 8523800663))) (node (node (lf 954846693886673028) (lf 9060728886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568007182266614972436) (lf 94566456148012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1549287205854937112) (lf 1022408384407977998) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3195157) (lf 720657310548230164) (lf 3195157) (lf 3195157))) (node (node (lf 52228882882575) (lf 8322416645) (lf 52228882882575) (lf 52228882882575)) (node (lf 13356277955) (lf 963869282075590708) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 103365904982064) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522881) (lf 882809990636142614) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598033) (lf 3416479) (lf 990895283926433840) (lf 598033)) (node (lf 7046897705) (lf 7516815388) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 927843785336537146) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 846764700271378444) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574581174406) (lf 86870479306782) (lf 990899676470018116) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 837756397210255390) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632852) (lf 963886876946251860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007225) (lf 6789122473134578204686) (lf 2007225) (lf 2007225))) (node (node (lf 711652314142883974) (lf 113254932774917) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759956) (lf 7896161321232462676012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1022425976996937748) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 828743701605318676) (lf 3408159) (lf 3408159))) (node (node (lf 1318945) (lf 927828389891653660) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 927840486801653812) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 12752224355) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440973) (lf 6125057710773940551712) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384601) (lf 94567060045852) (lf 990895284463304760) (lf 1384601)) (node (lf 3959808043) (lf 1026938369496236060) (lf 3959808043) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 1035930177333149754) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 7674638245168773726220) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 95666437537838) (lf 14026940559) (lf 14026940559)) (node (lf 3288719405) (lf 927828392979054622) (lf 3288719405) (lf 3288719405)) (node (lf 8117540287063797563540) (lf 117656200904790) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347548) (lf 8560117990604973473806) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84628054252200188107210772) (lf 113258019799045) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 810743598894448686) (lf 12416622745) (lf 12416622745)) (node (lf 1810649) (lf 1022407286104293408) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 8117450179329202356244) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 94566321848348) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 102259682132022) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257833) (lf 124808529952848) (lf 15638257833) (lf 15638257833)) (node (lf 3473751) (lf 7969822190140798730272) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p31983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x250e4a185671291493601e804124994946351863f0df31bc437c524f83c23cda3c4c8430f1149362aa84fea49718fc35191c4a49300f401f86b32239440688083b2a30b09fc8c546fb8de21bea151c2a30c653dee37c87aba30a1eaa3f4c8430fd13ab67bd8ead034e407a923cf71202a069c751524590ce1c641d851c58de2471437c522f89b248ba921c1cb22a14906198869e870b1bd413f8384a47f09ec8c5482585fe209291ec31f06ea0daa3c5c86b0f1548b61268dba8167019c91680b2a477449c3db482584ee0b5a3f3c82510aa1f9a91cc5490a512076421881ca46f155428152078cb21722390c8530e42019a3b7c7f503d61ed43b744a7894e481c033520b80ce482c106481b903621544305235830a0212170c2e1048548ce401874990ae1d22918c55b010948460c792109097217c4258688a43307ac90c874ca45f48bc09988050e7f216439f522f88461512916c7290e3d48ae0888152a453061c0af4bc586420c8c5e2522786da489643787a190aa1e82911c6ab109b215442686888f33217c3cc52218e6e201e4298806a43f1d94399c8570e6548760f5921b900e48664298768a42f209c3d852158fde1ca642c8728a4270644908c1070109483e0848084a41b019c107920b8ee61c7a391c54500ce1c8c4045207a40e1c82904c807240f214c3f85205809a0be24d8c9af13620212901c0ff0109480688083b0a3ff064c04251fd82de05f428c51fb89820f1c206450784aa083227fc4ff0d1e141a8fcc3c7077e13f28fbc6470df947a636391e8a3eb146c3fec8550ff947ce08580848f671f043d948279086209a434c2ff05b11eae43487ab0e0b1bcc3828683070947c6893885aa3171bd48c551efa35e18ca8ccc63d233146362ca918ca3db1af432c8702a3d703f406d51e9829e0dc28f3c3f10b9147962f38672a3c70bfc1da51e1887202128efc76b23bb1c8c03347a786f61da442987a6a3a7151c8e948378ca61c0a30ec8370c39476e37886bf0e0d4766263802e90bb12ec2b147138e2621728ebc49d0ce9475606b8494a38f471c3fe51d3897214b21dcc37307711c263798708a3a3197c38451cf90ba217c3dc51cd829e3f2225fc6c10e0d12f608e8166862f12f425f802e862b0c5c03d83148a63191437b452b8a621a5429551cb8cc2472637986c10e09471e42a886e889b1134224802e8def1bcc37b91c5a326470e37986bd0cb21c122e7c5950b9d47062ce866508161b342f151bf8c8a1c063528700a37b099c13085bea37716742d082429067187442d886b106546e605081a1089e00ba8dbc2e1063146d61838672a367179c2e551b1a32221ba8d7c59f0b4200ba8d6c6bf0ae21c0a8d5c8630fc3210c3f051a98c7a127422180ab08cd469e33991a590ba217c41e51a386f20dbc0b683b6a34343fc41d519f8c7a463c339878b10d620ea8cec65323371bcc3825199860e19d28cbc1ff049146562cd864b229d464e8c288688f1f1e3c8c8c8551049463e13b830105ad20d641a861ca31b0fc42e7518b86460e128c4c4b30a2d1c0e3798702a30f09fc18182d6a30b21ac42d51838de61c2c8c082da8f23210c3c851818f22210c438517f8482199c122517d80a20904333913ca2f7019c3d4872390721c8a8bcc3bf081d174e02885d305ca090a1b2c03f04c207e4112435b86b61a441b2517780a2098c1708240816b00ec15980b4a2eb1cfc42c8766a2e7046c08c869ea2e30ca41cd516f807a1ac43598144a2db10bc24484aea0571a5c34e8528a04b45b4812841b205545b620e8427204545ae01e818b010945a62ec843322a5459e35b835ea2cb07e411151638d660d7a8b0c35f0d7216d41f2515f8b36167c1f1515d84c60984161515b9b1e106c6c8514f850e18ca7f6c283229d3f96007800109b60f527efcfdf1fda09347f24fdf84a609647ef40b980760af405c515380a2454a8acc1170279455e006800104ae08328aac117031604f28a9c245005a10428a8c18f03e1453e33382f2a29b014c2198084a29717ec112514985660c6a8a3c2b9227d45161c091438d660d8a8a0c11706a204f289fc03b01691dce42c8772a27b098402881f904891f3e00780050002019c1f9871d0f5b215c3e7475f8f5a217c3af471584161c5289dc6f30d821c2a89cc43d010944de89986ff226b216c38dc71b0f5621241c286190d1144ce304860f0d120e1442688550f5d1f7e08a81428f0f12ec2b791148e2b15a41e986a90156164c2d7881b0e2a1e1c3ef9131853a186c234512f8cd21262896c6cb0aa214a2895c199033a00ba894c44f081d449e43587aa871b1bcc19186c1071a443c38251258886119a891c405005d44868468e9308b6423a14ec6490539447e1ba83b2a23b0ca41b145bd8b3616f288dc27b07111efe43a83b50e331c643df41c1829e070288cc6fd0c1e0e1288bc4c1222b112c2b151138d4e191c37c51118de64442885c6f322161c6c42d91090f5a1c4c43691118e0e1c2433b86070df144261c3867d2211443e436910d90be1eb2885c6f30f5621a41c386830e0d0a76055829ca2130e2430786f8a20f1ccc42b87ec906b217c41a5105865e0912881c3bf085a1abc35883e4a2031edc87fc86b10d11c5e38b8872a1fb02ac0d950fb8982158a1e2c3c5082933163288655198943e603c807f0635) (ReplayFast.packedGroup 6 0x1a9437d919323b54ade35291171842305432285670dfe216c87f91d0a56b3f640dc8f1ca567060c0af52079866445c6105141988e30ac3528ad90aca481c2bf8c15147e218c4338645103a1c640f08c4907661bdc1b98c410d92450437752b1843e4abe32585c2a55b19a431952ab89661372954c28707354a9e194869ea54b21b438986fea54718fc35186fea2070a1c8b84f8187220eaa5e1c6af18761ac4615868f182a0f4c3598bc30d1614b42949103147e1f7c0978f808bc31b242f051418bf645043208c3aa5431a7c94fc3c307c14a5632386f8a38f471c28c51418bca17ec8a08c3aa37b17941f585dc8bc317ec2ee85e10c3e199c8de929504814a7625d84fca537464c37c52998cce177294bc1fb04411fe609784e30dfe1fe4432529583f216fa949c3bf08194a4637c928fa3e20e1a946c4b909f94a2e0c583808a9707fc12043ff81020ffc2a5914b0a554a26425886ca50f026406c52858ad628fa941c11d250306140af527f84e6181293ec26f070149ee38f8783046549e60c5813ca4ef0a341cd527586420e1a070c09901c149ce8b9813ca4e3190489b526f843e0d72935c70f0e6948ae3a48710a4231ad42de52078aca49ac37f51f7813247aa8f3c09901b5467e32286fca31f191437f5183a3e20e228b0c2710c09452e08e815e898b14ac29484c502bd452631f86f6a2831aa489bc3d30b5544ce13b861c892318a4248511b877e104288cc70d0e210276025809c816700cc059510980824582435c26b2295217e378913690b31bc488c409b809a026a42bc301233d215633091828c17182c89948538de24422428c6c323cd1c5e2ca8716909f011c91548498b2a481a170c05105c1210e137921090831bd488d4507806e141a41cc6f123ed20c60c28380905f195c8c744bf8de612fa416c18b2281208608191488b9b16542e643898dea0e222d5c5930b5504c601a81308b9316542e4420f806e083a108c0370421083601b820c87af00e41eb43d580720f521ecc03907b102c601980b0815b00cc05640af806602ba0aac04702a9054e023815282af011c0ab4151808e054209ac0350269031e02280c68197011406540c9808a0322066c045019908d60248234846f012411b4233809208ca09bc035026d0f6e01c83da8473012411c4133806a04ca1fac04b07e90fde02583f687e7012c1f943fb80960fea1fcc04b07f11c1e37987068b9716542e5475990be1d623eec85f0fb9206642f88188e4b21ac392481590d620823e4c8390f911e0641c87808eeb20e43ba472d90721cb23f9c83910591ce641c87388fab20e43f947d390721f523e3c8530f8d1dfe429877e8e9b214c3a6474190a61d023e0c8530fa505fe3e0817e8f471f043d1479d8f821e723b1c7c10ec51d763e0875c8ff320543fc47e3902a1f8a3b0c8150ec11d6e40a875a8c3b210c30e47f7908621023cdc8550f351f3642a87f68f6b1ed43e648138f6a20c2406c7b510191fd63da87f48fb31ed43ec480f902620ba3cac8130f291e0e40987828eef204c3bb470f90b21c3a3e2c8590f891c3642b870c8ef7215c407475590ae1dea344c8510d111c9e42786888e4b2124344417f8eaa05fa033c72700cd1c7e39280668e3b1c7c03347118e3a019a00bc711002d1c3e3878016a36719442ca91b2a3a31bcc8e843878dea0e1a1c5c6f507151bfe37886fe8dfb1bc437e45ad8b2616b22d7c5930b5d1c563248714a253014c8945229809e48a28f5c04d23d547ee02991faa32f01448cb45d384c6174a8bec26122f945fe028917e816b040c05a51bd8b3646f28bcc05322f112f602784bca35b197c8d6516584c245928aac03d22a945a61339168a2b300f48ac40b9820a02e2936c093228d0906028824084870144121424580a20912124c051049110460298410882b014c20a440f80a6103a206c0530819104e0298412878b014c1e2424780a2091a111c03f044544160289104817700ec05d40b7807602da101c5a104050f262cf83c8828700f40a1413f807a04fa09ec03d0279037602680dc81c3013407045e38b3a178a3efc03d0fbd0586027816082c7013c0b14167809e059a0b2c04f02c9037e02680de81b3013406c40db809a036a05ec03b0179050601e814082bf013c0af4145807a05122dfc59b0b7d17062cd85c08bc316742f045df8b3a177a2eec59d0bb9088601f8220845300fc1144225807e0892113c03f044d0f8e02083e287c301041f043e780820f9a1f2c04107c90fa602083e8a2271bc488945c38b36170a932c04d24c946ee02891baa2bf01048af51038082440a935c64518291c363868016813b106c253409b81b2026c04e8632a4d3019c098873f0e3d2cb69348303060e2cb2934cbb905fe2dda933c4110b3e0f1c34f44c389861314017522f82ee00e491747eba096414c1b48fa68e2f19642e5470b8de6197c240870b0e2e1faa932c0ff090e4992894c4852251499604e80daa4c7013402882f2a4c349842b885771625498657f925f8aea330292ec6bd0d7e33e25dac6610cb22ed291bc6b1246d496e7548f77034e406a918c559246149660c98380a4af1ac425d869e9c93495c0d481ab1c91495e7c581a71d7549567308f39035a406a7c2cf871d9211d47c250bd9e1a430423a90bca4a7165432e86c50462172a7bdc6f11ef5)) (q (ReplayFast.packedGroup 6 0x4f649e98a0d13aa1e1c50549d58aee27529e9ca170ca60f7c31c93d30dfe4f6e9e2885a93ab067c4ea53d9942e18e432983df27824f5e94d8702a7ab1c4c37c53d3942e159c50453d18bce19448da53cfa33618541c552c7860e0a628dac63d23692e76893918a8f3b4cd418f879c94234a7c1f083bf0a5108a6136822887bf0f7c50886a3142d2e3621c83e287bf282450b859b0d421a9450685550ade12ec3c384fd14160f7c2218a150caa12745ce8a19171a284c364923b8bf61bba5c6ca0b0b8a45e45cf8b8d141d2e7e1f891ad0ae221c43f4847c973b1a843528a0d0aaa14043538a03068a1b4c34f4b9ba4760ec2422c7e310892e6618383b0972f179417d86729707113c1f14ab1a4a218e455886fd0ad615b45cc4b7d8d2e0d72558cab10c721bf437c85650ada1a843538b7d17062e7425d821f0c964b1c2df83df0bca17ec3c38555173e45e45cb932107e22e6c5c6c6cb0a512e0e59584bb0c72194c5c6827b268211042b14ab18c722e0c37e86f90ada19dc3538b7d073a194c0cf8b2b15621efe18381e10f7e466a5c1c639279215942b5856d0df21a843538b7d173a2e0c5cc53cb86524f2a5c1c59b06521e1c25d81a1033e155492b8b97156213f428086cb0d920f7c94992cf17062e6c5cf814f279b0fc47da53cba23a0d740c5813ea79318e437e53c7843e192c1614819903220f29e2d0ff23354f0e2f385aaa7831b0450253bf8d2a1bba9dec19f07594eee8d08702a7730ca49dbc4c10d3d4b3632592cc8a9717fc2a585e2a6bb047c09086e18dc24d720acc0290046056499153b5a2e64e8a9d9c1632763048408f869ea75f024407c80b6a75b1f6439d53ab8cce0bc29d4c0fb039607c29d3c4d9022204d296bd2d70c091dbe07a876f09494e961958380a747062409f53a18b8e08d29cfc2170c9616fa9cec03301e21c429cdc5d50a3e10429ccc0ed0066011c088871d0e7e4e5e0d38132a72b0d440a0420984120f629c9c6b70b854e463ec8752892f01e405b44918922125a3cac71f0f2a0c32906c049006e07d490682350eaa1dc438885f1041d1cc61ea87b50e614bfe03f92fea71f05440088232a71b1cac057538b8d161a54280520d806e17b42f3920ca71313042945387823a48a29c2d319027e1acc8b951a78c72469a9c1c41f0e414e060418318a6ff447c8e7937d8c724dee35386f889e305dc088850f02a9139e27384f10d3d1d060b58111037e04cc3a080c8a6f3122c06e5377866e04da2d8c5b107c51d063a08736a6eb0efc1f0854725254dce2dc83e4a6e316e41f1536f82461a7a9b6c11102654dae0fd822486b309b4014917306b24da62db8224a6cf00ac1f0536584c209023a2c4f3027d1cbe031805f00ca08343bb87450e5e4d8e098800b01594d862908162a6bf1abc2df535d8daa1a7a9adc117027d1cb63968132a6b317ec1f15357812602da9aac6cd0a5904de031806504224d4409b53538eaa1dc29a8c7770e894d3e1b481f5046d4d3604480c9015e4d2e3948734a69304c49888152a68f0224065534589de04fa2dac5b509e20f929a1c09101f2036a382d0ff224e1c129a0c6f50cfe18743d888710e0919fe33f8685267f466c99ed10f07154cee08280b68987130c991852902ba448a99cc2690449469e8d386fe889b1134987533784d6088a99ac31f06ea0cea8f0c04123c14cce21380f5094d4cc61d480d707554cbe40d85aa9feb03a40738ff4a65b03d40758edca657109c70e4db99c2636e42e38e228bf31c7c40785f8a65335dc2868e1aa64f130429653258c8e1a9437c5323898614b23fcc6a70ff14c8635e91c32362212288dc42d22354c7e0fa820ca63b0abc111431385ce03f4189531b8d824b7a98cc18d02894c5e8c986fca62b464c37d5313820202f2988c73f0e954c3e3328632a61b03e405e530b8cc21c0a984c6ad260f0dd418f9305825e0cf2981c14f1f254c0632092e28e5b1cb43a152ff80f20c6297ec12f09c54be68ee92f8a5f7053c36392f4a5f320242a052f781e212a490a80b0a5eb0dd418f836ca5e71ae434f52f18d822b62977c12706e60d7a976c6650d9a102c2ee52eb8cc21c22974c6a50df54b9e14182f4a5cb1adc34f4b538c8a2d4a971c3d30b5d4b861c9869ea4df1adc93752df8dfe464c38352dd8d9a1a7a96dc6b70b794b6635785e0a5af1b242f14bb38cc22eca96ac6a70dfd4b4e32f913aa5830c8c96052d1829e0fc428d52cf8302057a966c21f0b7d4b2e11882d696a7191c5a95133a362494a331c66322654b262f285dea58f087c2e152c58e4a216a961c32323d14b0618f8bcca57f18c416352bd86460e1a95cc18702c91e763ce8688a40f099412351ef834606841cc91ee978701f41f14ad995b22f0c95c920718914aee35a83e2a5732b646238bc30976305451f86450ade15b40f086fd206221942c6875b0362049c95bc6b10a014a1625c8500a40f15dc3c38c20a3a3101c017514186520d7a5e1cc4715b230ac35291410d1e305432285670dfe216c87f8bc30ac6112c6108c49188315dc8e84bc398561a3c60a85670d4a191437f885b21fe1a2c2bf8bc3189215dc2ba8c21186614a420591c318812f0e2bf8c150ace1a9432286ff10b643fc6248bc323b630ca8a0cc2b188e2b648a08c49250a15dc2ba9206a50b4a1462492b71866) (ReplayFast.packedGroup 6 0x238ca65800503d503e607c858d021a3fba002c0f90b1a3fbc002810d83564d32002c0f90a8e1634a6585530aae132c086905b0776415c1ea8f49007a1dbc0438005001a1fb477a8089269b4d5c73b4dcd84da45323f6c0390eca1d543b4804d010a092c39084250832418c82c82670916412c06e87ed08251dbe01e80390ece1ca43b287550ed23fbc47194bf1cee1dbc77a804d010a092c6e687210096011c82c8fa7022a4d826e6c24b084a1064831905904da099c24590392096373420981f50fdb0b342e282348edf1d9439980c908da12ba1eac7670e7e04cc08781111f4e05840eb905487771d9c39f87650e66151c2c68fef11c6532c2a98557099613cc7a48133021e002c0888fa702c2075477a80c908da11ec9499058821b1d9c39f87650e66151c2c68fef11c6532c2a985570996043482b84f31e9204cc087800b022252bc7d38ef503aa0582086c76b0faa1d9c3e2842108b21dbc1ea94c108da0eec206905881f3151c2c68fef11c6532c26580e3021a03e407f8e7720b606ac22e81eb0ece1ca4057800b29263d24279905708421fb2471c1b70376238a3f6c7290f8a5322086c0e30b1a3fbc2658ef5037a0434082905b08ee4d340d48f4909e6415c2108459094a1fc43f687c70e660f5400780c8a69b532c2c68fef099607ac3b2934d0e6611640649057001613cca498f48a69b532c2c68fef09964d34064800b29261dbc7a4842109e6415aa65c58d1fde151c2ab817302da3d247d3811502c54d3639d87330fea1d94a6584a4821b16347f78ef5037a038c2a98547099639dc08681ab011212b49a6847b20b2103494983bb20ae117ca5f872b0e521f1c3b383d52997018c0f5534d811216347f781ab269a032422f873320ae1d9427981eb02e63d22471d2b91f4d238647188e10109532622f81ab07aa003c05754c784a20934829835120714d1608b9344a707012c9c154c58036007c04254c383f60cc28b7d16f027d0d4e8b9813e86870d4c1a1869ea983106c23984a4a6c71ca49b154bf88be02ba8b7d16f22e552f636586c9082152ee1a18224a97305041a283550d3d52de0dd9440a96b0efc88d840d296719942ef54b18a3e1b2488d409d84ae00dc0bc80f50139025e1a79154812b025404b8632a95f11dc0de80c89dbf03d40758edea6e710e49b953fb84c24feaa56c475019152ae03d8083227e009c1f05479806a51e2a54c03502ee109ca3c54a783b24a1a3a2c1170e895296044845b0161123601d81010109121e243848d0c65528e3e287d08e0b09ec38254a18d820dd4900919a85d70f0c1f342df85be0bac319549f80fa02da14fc50f02a50a5e14b860f053d486e0f5921b0a7952762db8364a93700b41125499a80604ca9a2c18d2689525e121802501b1525625c85490d62140aa49c1a922eb07ac8ba8132a273042c89c5491887a12baa47c03908464772a46c43509ee0f8227cc35509f250b2a45c2c30592040c05b5489828604fc1a8818d0ddd521e04c91aea82f516ca0b5485809a01a4a41c2f9063151bea378dd0a903039c6a6547fa88a49e2a3ec66f1b2150ae34c868d07961364281942a89df13bca38546b9aaa05dc6c9546782d604440a8522da8ce383c2108e1c9b5351ac9168da8a8f705ec0b98d62a8f347743a18132a8ef03e404880d8a8eb37441d78dc0a673166c2d09338a8e710dc1f154718302045409f546f9ab20cdc6d1545589b25152a36c0ff281d51ae12c82531b3551a601c80371b49519e21484251c0d482e0fa920aa8cb03b407a8d2ea6c71cfc9b1546389ee0f9aa30c03500723572a2fc0fd05ce0c62a2ecd27034e3562a2dc01d00d202daa1cc6930d3214a4313862d091e35546c88d8f1b2650e4a2a8d96a8b30d44a0e54318092011469f4dcd812203726ddc66f286136ae6d58dcd049e36ea6d5c25d04a636aaa2bc74f02a55156239850b1965514e0e881f0a8a3356c26c8dfca89f06240a2544d82a648cc29e544b822e050aa24c0e523b950160c09404a88f106c38e541d8b361684a0e5445804602daa21c5a71b1951060b681528f931f243a7543f8096011c6ba543d8d261a64296543b8b3616841368224a873363426c8d92a86f024c24b54358b36167c27683e4a867203c38f543185a61e52a17c43507c5506601e9418a85b062c0a2542b8b36167453c8a770bce29d2a14c59b0b3a338c67585e719cd509e4369425a21a0e1aa11c59b0b3a01bc03686049bbb37741d78dcca8430d94178541f8eaa1c42a0dc19d283550761358224a83706648d74d7d9c2a38842878d7ca833045ca0bc093235d50562cd859d2827020403f8604a82318b434c8562a81f024405b52cd8d6e4b32a06c61f0c4a0bd2a05c7d3101150260ff8330a80f192c2de5361830e4d82a02c1150279500e3a3880d0a7950061df83e48a4f112c24a45258a4a149c34f53ff84ca09129fec1150302058a9fdc1f904414fe6081913ea7ef0cbc147839aa7eb062409e53f3833e057a9f8c18d22b14fbe36986df0d3d4fb607d9286a7d718c414791d90ac527564ea8a14a7d300a411253e78b3a1b34979c4b925e54f962ca885093ab275450c53e38e264df29f0d295234a46d2906c25924194f7e0a78f9ea7bb06140b253d980f2057a9e9d29b23354f0610a93ca941b102c36685289417192c16349d5a782))) (q (q (ReplayFast.packedGroup 6 0x1eb43a494d1053e11b423a9322847308e4a6c45b7805216da36bc3d51ced16de025804920b253dc82543dba6ba417211ccf49023e043c011801b005637040a3816b0dc6416421986d720ae0f6c211842120ba416c83087c91fde4e9c8a6819326f21d443c185b71dea122c20780dd0b8a1764166904b0fd608e22dbc16b0846417400d810f0056108482d906108661f247f793a7229a4de43a5939b004600a46e091671cee02e42db8485091218cc15481250246088497282228b6f006c8a68433005616da8b3c08922cd4e9e0dd842120b6017c0b580ff020a3bd473b81a70112459c3b381eaa2cf069c02f87290e7e02bc1e893968f93064408494c487b7370437190590dae415c2198f4902d6011c01a811f003e00a41ed87c900f2038c38887210e921cac37691091fde123408480fb1cee416c77a94a505260884111832d22cd1f260b58047006a047c00d802b229a4de43a787c923b94de60c88fef032644260879061028e06eca5b81510a1245a43f547c983223fbc21980f501ce416c77a848b0b6f153c20643db9b821b8c82c86d720ae3d24014905d0f9216dc11091090b66168c26c816b008e00d408f8023274e0f6c3e2871d016e39dc16380f101ca0a0c82d93791de94e9e01180b71cee117c22d905f0b06416a884c4d902d6011c01a811f01c61c8a2dbc7c90b6e3d246e086e320b21b5c82b816b008e00d408f802300360ccc196821f274e0d7c3a191dd01c6453489f818f1cee03b47f747c99b821b8c82c86d720ae3d240b58047006a047c014822506660cb49d3874323ba458c00d80e3229a00a41bf82248daf10cc011801f003600a401593730b720c5c112832d0d72442436b869e8dc73d2401587c90dc64174a48905726e310e49b854918a1e05ac0238035023e043c0118029077a1364a4f93a7066608942d183d90f861f143d6874929221c72a4fc50f008e047c08780230e7a1d0c3d6874923ba52461f9829f01c611b40619323836e5392371c7c90dc600a49918225065a1bb48b15403828e007c00d802901c602140c981910fd63fbc12080e729d54c8e0a380290bf6091437687ea8f93107420c905d0f92415a371cf4902d600d4371905d0f92415c99193918a2a4182991c3bd087e011c08f810f003e006c0aa874f0fa647741f980e308da02140c88fef01ea524482d486ba7220fda3e4c43f005200ac2dc8225065a1bb488446e382d6043c014802b09e21d2c39f86e320ae4dcc2dc84cb044a0ccc09a46e389e21d2c39f816b0dc64e9c2d18333044915060b58047023e008c21e905b273a0d66a4f8e76823f047c829825f20c6095c81c82512096092c0148dc10a82500c1ac4541823e414c128904b049600a42a082448dc713641de84f10f920f622a0c11f20a6095c81c825f20c600a412585410bf608922f0c1910919150608f832d22c5047e08f906304b240e4014824b0a820884112864b04a6412c1208283058e008c24b83808a83092c014886b023f007c00d80290046047c18b8dc10d621b5c9b742098a1e14f208fc11f1f4e00ac2a0905904120ccc19685e1298e3d24371836326e6415c99186ed20b9531e2f08209065a092c0148dc102360d54a63869f2096500e2eb8244a647143c0328061274e1364a0145e18a82092c01490632646094c82586c9048908262a0824b00521b8c104906304b2094c81c904b044a178412242098dc6150482c811f1f4e0194125802900563704376905d0a1e08242d185e1048a412c126903926e6415c1de94ed1e9213641ec87c30f5a1d241fb822f09e153b636b91728413047c7d3824b005200ac6e082252072093482582450b8a175c8b98f4929da0ef4032850f07ee1f4439f87c504111b8e2a080290d161b8c99154a387ee528c1ec53238496418c129904b048a45fc2ee4541849600a42a0906304b240e499186af0d660892991c24b005215048318259207253d412580290a8221ae83182532096091436482592072370409283428a83047c7d3806500c2092c00d80290056370436b84330dc61bb4a7b917320ba412c7a4824d20724dcc82b84d9264621ac19993a70e8e2034a798540a647047c011801f003600a40159323082153de2ec8244a9eb5354a4e54f3823e3e9ca78c50d20c153be120904a8413019403093a709b20822a76d05729d310e41f254e788661042a4ec221280e089208fc24b293a414c0c2811f0701538e00f801b086a483aa6fc101016d527612b903904be418c6e0824b0052094482582450bae4ec4359949c82431b6437293b0823f538c0908dc1023e412c12694e72071047e0c294e920c6538c08a811f049637042eb94df228953ae3f68ef4a9d3538c0908dc104b2097c81c905329cf1b241a154e3849600a4a71906304a65372a71cdc129c61acc9d854e581b63bd2a71c115023e1a2c36b835ea9c302dc73b54df824200a49d8834326d15376122904aa9b706e4a6cc11d1f4d535e26584d907c2415aa6ac3bf085a0f82a69c0f108b602ba1ddc17303760eeaa68c41b07e5533e1398084a99b09941c054cb8c461262a64c1c902c94d3604488e381ca03223f6c2ed20a91dbe218840c800b0014830455783720f569d78ef487770444a494005800a15bc82f410d823a058a07cc51507e500162c68fef000a03d42c4905a800b03e42a3858d1fde) (ReplayFast.packedGroup 6 0x1a7a05cc6d90dca45ca053d39d29c1001608e8004803710bc245840c800b029c831800520ba04847a4810f1f4e006c05c905709b253c421594988173006c7d380a720c6001482e81211e92043ca7880b91fde139c099873d0e920c5c42744e788561784a788047006a047c21a905b01ea121e8ee80cd9012150a05cc0b90036029c831800520ba04847a49059085a10ac087802b29ae526205cc01b1f4e011c0539063000a417421581211e92047c0878023005602e406684f10e961d2439f8133016e39dc9ce905b086a535a066cf49014e418c090800520ba3e9c023801b01720334a228e7687ab1f6403342398d921772066c029014e418c1ea801b1f4e001482e81211e9208e412080cd01ca53aa066c047017210ac01a811f00461c443d6874907f2213c23681b7019a539211cc01b1f4e011c0539063000a417421581211e9200d408f810f0fd608e4a71838120b60ccc078926887ab17142e394dc819b06fc83040b98856047c087802b00fa038ca6b947880373e9c02380a720c6001482e842b02423d2401a811f0052006c82c850f019a3fbc05c80e3020203ec08493830e2239dc77a905b0e6e1eb423a934707f20b342e394ee81733d2401180b920b602dc73b81ad0b0a417a05cc0a720c6001482e81211e92008c1ea94e1014e418c002905d0102011c21581211e9200d408f802b01e202e21eac0470856047c01180b71cee4e743a4884f06b306dc0f840cda0c641742158023034e0d64066401b9f4e029c831800520ba10ac0908f49023e006c217842d20b6415c26c94f1008e00d497c820981e2139a066c035023e00ac0d38e77059602e6a6b92f880373e9c06680b920c206dc002905d0242043c00f801b0a1a06ec0df81551fde3bd482a80fb250e0bb411c8084819b029c831800520ba04843a9880d20c21434215854281733e9c002905d0242043ca788152800b048405390631e9200d408f810f005200ac1048fef01724164218800520b603d42148487023a069c7d38e77008e155c38887330e92054c0a88509081a104423686650a3e090416680cd07a9147e3f586d90bbd121e0539063000a416c21482091fde04847a494d9006a047c83080f5008e06ec1edd1dd01bb1dac0f540058172416421880a7004600ac00280ff0916103420780dd0a3e199c3f685de800b3d241048fef017241640908ef501ce536c01185d50862043c01580050afa45d482f83e109b6415a05cd4d900463d241048fef07b6416c2ea843b0242043c00f801b0052370418b854101c603b4a0180e7010a39dc0a88ef503261d2c829873f02620ccc19b9039017208841548487087612ba2a0c2091fde0f6c82d831700463d242ea80a720c6107c0258121006a047c08787110e9215022eac1a7267639da2a0c54102a116de36e86d127611506025811f014e418c20f81211e9200d48ee8743021e04c4199837524b2414a1edc04b023e029c831841f02423d2401a82091fde03d4388874927061da408e8fa707b607849c8884e87b73fbc0f5831783764182104d061062e416408e8fa7008e029c831820920b610a40c881211e9200d408f851508e60f6c21b9057077a0fcc3d68711273a139e07586d687b711cc28a8047023e007c00d848d010a39dc07180fb273a1f3c77a8733037e52b218bc11d1f4e011c05390630412416c21481910242047c00f801b086212340428e7701c603ec9ce8ef50e66022483081bf08ee0322090cf4902d605dc0ba8fa720ba0484829420988761f22090cdc10241029e7a4801f0412029c0b981771fde150482e42398306063c3f540a79e9200ac3a880a70dce4172053c0a7021e3d240998747101a00ac11c90570872151429f841d0a1241649ac94e684733d24053810f02661d0c10485b7023e523c071944484131b6c7a48dc1041205ac0bb83db1f4d082673b8239014e3d24087801f003600ac099831701c6017c07680f101ca3fbc82d8ef5087a1f24042905d0306082482c848b22ce139a104cfa70e8e203410444e7803e006c015848b02b2103218bce770472029c0878f490b6e047c011801f003600a40158dc128f2105c27394a90846107482d905720b20f8418b936f1b821a5c2ea8411081e1494236848b1f4e418477a80890e81139e7a480a7047216dc087811f28f2105c099873d0e9200ac82e910920ae0f8436a8dc10246139a884c4170056370420c842120b2416c9cd87c927623fbc7d386ed2211459e2ea840e847308e47a4475189961b9c82e84d920ae1b8e21c83e08dc352dc83040a79e9208e405345e18056535a2a0c43f0bc108e60158dc1023a04940918fa70a82535c3a840a79e92008c08e8fa7014e3fbc0d38e77024a048c11c905d05961b84213933b20b51b860b58047006a047c39142cb81c64d5a11ccdc10dc1029e7a486e3023a3e9c11c90391b82049409180a7298a0b2c3a8c6e120b90b2e084905b01c605ac0238035023e043c21391dd0e8604d419b86e920a5029e7a48239023a3e9c3a88e77035a417c0b58047207200d408f810f005206440c7905d20a60cdc09a87430eea029c106931f002a412c16594f720b10b2e20e949e814f047c05391dd084e161482d42c18582189416547518046537a371d4d90a8310fc82e81770872415c2199059077a10f482d841700fa043c011850f0a82)) (q (ReplayFast.packedGroup 6 0x13547a447bb96f60c1c35789cb139e168c2659055000a0e9c5de8c4b2a4a1eec3de8bfd07620ca49e5837321e20d7ca3887eaaa632c9c1838aaaaa5b0f041f05517874e45c292dca9b1a222dec183819f165207841da87b90eb22dec54d839124b643e4a8b952d0aca54be0d980ab196154b654d84cb034606849fc813f24a9496e2658ff10b0e178492d552b8ad232c2a94c0670fea1292a93cd0f0d921bbaa92c7910f12312c31e8277105e0a641188d0f040a548e35785fb25b253542e0551180fa02040f8525ba0d63d2c7f884d50b1a41a292ad25b24aa06a40d58e428f331e643dc5229aa2248a45bc411f8852047a3ddc2770cae1ab431e830706ea0c7c1d887bd0f761e243c887f70f36542c14c82d70cea19cc19e80f104b208c4214812d023d54860c68140aa3f014c204802eaa3b09a4a84551b8bce343a40ac8151075546617882ef0cd2479aa8bd0f92a2b041c0f8551384e20c6aa88c30705fe2eea114c667047e080c11485deaa1f013c02681dcaa1b042c18d522986062cba8ecc69f0232068c8ec51eb85e247ac17c502ba05648a4299550b8c7a0a6aa84c0fd0635541e10285c0aa0b209c2e755038aea476a8eac66923a9540604980ba96fb1a2c5be4b978cce0bc45cb85dea9ff17943395171851a45c2a7ec0cf092153ee08a8160a9f31b0487f9127233618548c545ad8c7e1a8c2d647d98cae1f62a7bc451005d53d6263844f0ac553ce1468329047e53c610a8202a9df0a1c16154ed8ca60c1ca5054eb84fe49448f8918aa9d31be442d91270d82462c30a93d2a9b3216c30a94d8a3cb0c0c8f254e5a32612fa36ac6610aee031436a8702a9730094142948aa85714d4a15444d8b3a1132952c63925494a6e31c929a89f3062c27c517582e645d2a42c18b29714fae036948485230a449f5549382e6524aa71c42f07c1152e34b854aa66705ec999526780a6499a9b2c41d26c9414e35290529e3b18e478e47d98c721f623a9c5750ea54e662ba81c082b301cc0ac537582da4e62967c115259d2e7e32f8b9e8cff10d49ba46118c2219fa42bc65710ad538632991c8a8671074a19535988564d6282bc04f20ad52b607594aca95f03aca5754b5885a52d214fc171053d529607594a4a82f00eca0b539782e64e5a9d0c2532741214632d8850a98f040ca63539188664e429b6c26d26d916c621e85b0891310cc244536984da4da2a5dc26b29751d160c68744a9bb099ca7b531f849a4c7a9cac18b27294f9632d93e4a68f03949a3531d84d24c727fac0eb1fe94cb607b932c96a718e45a952d38aee4b4a38bc6bd0e2d213e0b5884e90931af442442e184c60b82416c03d105920861378820940f27545035401885a5002a1ac43728694ac635b92b0a52710b49495129885e44a28bec1f922f945e62169178a2cb00fc8b252a5a54a4722884c32d22114a6e94d91c8a9b7069c7ab549982ee5262a6cd1270715535e0f083b2a9a3181c307933ea3ff09bc8ff54c784d20abc18d422184d2088229fc84b0f3e0daa1aac18b028a0d541a9453b8a76018c29f54b7884e03dc38854a9820a02f2a4fc7c5105513ee3f9880889d713ac27d869e89f313e41a954918cd24a1aa47c1d523cd523628594332817502c29e54338a1611cc1f95403808e05c439052db84424b6c11153c3810601f418d53a784a6169c0fa820ea73710bc11c53918bb2103a9bcc62309294dbe3348492a6db16e4112421b827e051401194c5043644fa9b2c50b0a854d660be8544a647040c05e52e581fa4a1a883c0e5011211dca57910709494aae3158631093149a60829356a4b3187c31582c2a41f1b2c299513984e244e28b3c4ed29a912262e88489081d4426195802ea1e307e49b250eb877e5232831c1a1005d415e0c1920e81370b7c07e809aa0a7159c95550398886118278ec307252a1fb68d286748fb30c0c33947cfa5aa0c7c96247c9885e103a35cc18903e10bde27f84fd0d724562177c2f70c560bba16cc65705b11dd64368763a21a4af23a9c1c10ec621d489d46d78aea1b5a3a8c21704051d06431881d0b5d1b962cf859b07c91b5636a81c28dc318dc9e146d981f6479a36bc4bf03821b563b088728bc306249ad45d5804e00ac0d245b59d5606b47bc455784fe0e322a0cf1d21e211d4875431788420ef423980f8826b05ac9b64125a9aa1242090c3e129aa0f042474005a9b2001482e86d1000a41746e086dd0231047ea1985f482371034a598410823304949b74005a9e2001205cc45d035a029e04480a6800b001418b858f1fdd029e07280ae800b416c002816b02de05c47a4905320ba370405c4005805604d47a4811902360484023800500f6047c08780230a82054c3a480a685530aa4319420988e6534209ac035008e001408f810f005616d43ba82090aae13c48ee874b20ae10a439f906304ce09b4139904b2072414c0fa8337042204d42d184cb29d116d63a78557909e15060db83171fde001428fc07f00f607c218bc047023e043c015816d024a048c08b8f49006a0c5c82d80f5024247743a786e0862f045c7a4816d021e008c18b85d528821d2c39f81330996150428f90568a83136426d905d0afa417a28fc00501064d9a278c03908424772002c1170009139e21880848243105c214841b20c641646e08421084e415c82e85b52736) (q (ReplayFast.packedGroup 6 0x4b8a458d241000a1a9431c86ff10c21e6c4588a1917164c1c90b8b7e9163001435286390dfe219c38c88610f36218c3fb87e10606195c3ec83b1076a19d412f84a3094222c40f092172abf067c56e9307159522c60bc8a43115a22c41ba81b7145e0eb47c6555d88521292a28d4511c01549e2118486a96f290c50083751089507e5b985e716e9477e0bc83da916307ac45891de8d231a4434b86eea483001490fc5670ad6298a90bd3bd1f1948568f89294a2f745ec1bd50e186ea4c1286cc66f0769217e363885ea1a70dd419e4f7d8982445c2bf8a0c973b014402985e2973718c4162478184661e043a74b998d6e4a9a4e7d2150949215e0fc824290a30864aa54845a52a473c5cc481f86da0dbc1928049283e08d2251c4a301da19d43098466902b032490f81ea800b001468847bd8d5234223ddd3e5102a19ca2e5c22b10ad11062ca85ca8773049c0d383b906c100162208005189515ee8b98142800b2ff454d812f000a321419086ad06ea0cf4a938796802f1e0c00b44cd805600b49204441800a32146588a9b08822dec13d830724b61e14893923f189511060028c8509962e6c14184410afe161c2c184cd1a12166c96692b10c96179436786010bf62844aac8d0f19fe3354625859510a2485c95e44cd899632c454d85690d661aa41e98c4b099a15ec93887bb102e18545ce457b996218ec2f285e71a1e1b2433386ef0bba0dcca6a83b10af61ef466a87e10fc7127481c457b953619a422584f9092a2ca406a81e11b1a14fe08c81a4899b0c2c1848cb10d521bd419184cd24e2549c40b44f988964752266ccb107a61aa42c984cb1536272c4e785e50cde179c2f88d0f0b3a1b2433386ef0bbe17741b984f9045653547be90d10256133424386c70a7d110626584410af60a0c6588a9b0ad218ec26585a307a653d41f38e0b20e6426c15a955919aa195424e84430cea21142304441899611042bdcd0929ea550a220ccb1153615a426585a329ea0f9c35485930c7600146428c4b0af6186c30984408af70f4c0028c85189642dc1d590df036e434c86c86a9061218ec4e589cf2aba49c4870881f0dd21f8c843846106f21274a5b877b0af5557631d866f08c21f6ca93d1272579434e2c486e721a619bc870444186461bd48c587b10f5e187422090fb0ac633fc25886c710992e6e0028c85196218ec3598bbd0606195caae857f1736549c68492cd0bca17ec3398d0f107e312c8c89252aa4f1eec2f285e72a4d2e6e1b98b9b0646312aaaeccb1153615a426594f52a860f9c68483d3075242da3ddc6a90c761eec938438984fe0e22aadc5950cb61872417c655105d5566334844b0c65555e80381a71ec955560e681f0a7274e4c1b083cb024e138aaa9c669091d4b2682f93231d3920be24e86708f1f195c3c887f7105e4b248da45cb8d86213216bc2d70f1e172a964c22b25912e6e13f830317360e2aaa8c777002d553e2f292cca9e30caca784fa1886e0f82776d0331dda06fc7d054f1850a53c2aa6c2830783166c32592b10782550aaa5c28b047e080aaa4c4570ce91b8e9c986e30b7d3bde0de8ef6aa8b0f0c3715543a5621b8c96655418c7618dc651553583c20ed292dc0ab0c920a6a8ebc819042a46e48f7500f9ed63a740d3900e9f2b192430e4ee59dca06fc7ca4ee99f3606fc7744ee19dc23e440df9010a2e306b48075103988e0c0c5c44f9d964a0c0c55c4eeb9dd63e740df90309e0b3c147de81bd1d9d3c160dd81b91e093afe7918f3f037e3afa725ce691c5606fc725504b83164d6a7c6c39d22053d8632a91d69a673fdc7c681bf1db91e6626d8f74800b00146888d331ec2161c26587990d66412ca38811726b64f2c040821f1a121acc54d89d1139a132c65883e9033e068c2ae83d3165246bc0f092a718963e5436595428f332a6c2658bfd28961ab40978f3703c22ca4a9a87989ec334cc00284cb1ec21acc8b88117279608544e889cd034653d401751719ec2412e359832913a2273488e835f042a1b4c0d181a1235e00bc26383429ec32a6c2658bfd289604bca958f6a9a670014265839d17fa2a6c0978d330b0e0e44a2595451e711e665de8c4b06060dd418f83b10f320cf2699c00515360e745fe812f09960e44a25952b1eed2066a45809305911fae26d8f608f77206433940058f7627344e88d111a66496caa08bfd000a45c43f582e90abe19348f747ebaa2e2ca45bd83070fd50016aa08bfd0d66496c69985830b0e15fc5bd8d11060e1eec18a8bbd1396273c2658a9b0fd62ca48308fef20aa001482e905b03ce07a49e584271896459482581d7045a3e9caa3c50d090d55065bd8d11060e1eec68486a92a81550e0a78cfe9a671eec6889543062a0a3454d8b7b1a12132c658864d07a602ac2b493231a663abc75483e705d20f061e08632aa872dec1839542aa8b07840cf8b28aa872a6c5bd8d09099632c41e980ab0ad23a0c83980bb004e0f9aaa0c20b18960dd499a8799076154fe1e083e6aa7b08149e5553b8cae19caa9cc5fb2a6f1b242ef552f9e06403c0dc8fba8f77496c68887bb062a2dec1838a9b2a6a2ca40f083b50f721d64a95952eaa6b2a6c26583a72a2e512c5fe9533825e3d8a927c12f249d1eee5bd83070f761fac5945525843200ba3f5c4cb153607840028fef0b1a161c9d1905d20be) (ReplayFast.packedGroup 6 0x46f62218671237a11f29ecc12f1c854f3e9d881668fff54143ff53c78ad64a929dfc56b10bd4a9632992a4a77b09ec99291f107153e5637a827b08863e529c9c09329bd4e0632f8577284e1c0a99fc66104fe4cfa993d42723354c5631582c6a5df21843e684dea5c753d4a7b8562a59743fc89393cea59319642e752c78c6e1872950c2832ab149d62b3918ea4df0d94179525b8e0a1e125cbcbdb172d0d1e1a3869ea48301f41f0522b84ee0bfc96552298982075c296521f807e00f41b152178cbe110c9a051d1830253ea344c6f30d11460ea6894e89f4f1bd48868fa6a2af19848cd51358ca618e49e947af8ad61bea30cc7af0c311a263088689109a1ecc30cc86f279d184630c8610a193198498a919aa0df191c9e940b18112039405850698e3254d2833c1a3034246ba803c07d27013e9e342884a9eeb3c2c7e381b920353a9e915815297f70c0ca9d4bf78606195c33a4bdb808200fc2e14b97aa4a1b8a4aece5f2016116c80343b99d4e40640d38f748283062c0a042db84ee0bfc92d40bb812a02ea002c2db07722574002460b8de20c8c363860b226a1be24aecc830d4a32bc2b386fb10b6449c95e8c4890bf0c8c352885e8d0f10ac24343b9800a1a9416d8a990ad61bec430879b18924c1c5fd86b3195e15ac35286fb10ca1d6c433871910c21e6c624930717f60ee45bc819f164e02ac352856b0df621943ad81e103650ee6194839d033e4bbc0f08b2685b70ee400282db0c361a9431c91830df10ee600282db07721a9431c86f910b6449c4ae446997b62cfa1dcc2db000a1a9431c86f910c6216c89388670e322e5c420921f0d6621843e687e1103a4af49488b3f0d0e0c742348c3f07723062234c6b30c964b3410f86e927250ee618e868725c649c41e9820508d21184271866f07712e5e00286a50c721be442d9127172d2f8e884869e97b74ac461f4b97a57a290a220c6a50de212cc22046858c321a141c5495da57a49d45e3485f8966217a47ec66f219122c617d82c48cdb153436593268c2b0dcc37745f388520f6a251c1e10381128634793be881710a439042db800a1a94920840b05b618e437f88630f121fdc433871918b62d2c18383b51ec2318c2258a53074602ac0f0925b25922b9c13b858323aa2e5216dc40b18b6102c606829312b2257400286a50c72490437f88670e3221843cd87cd10c61fdc3f0881d10b61bc42658a53260e2f4435982db172a0a0c2508c630cd20f0463c859324e20f4c97185f30bce17c42f28c7f0d923df463984b30d8e414c29c87250a6a0c94377820d06e61dcc1d981e90e39128632a849d0ce240e42f283d3259a31e216dcbd1052625644ae86a50c721bfc433871910c61fdc3c887e1103a0c0c32b87d92a6a3d841d883b50cea179412f817909461284966871d0e4231e43b9873725c64c7c8ab80c905b517761e990388817177420580050d4a18e492086ff10ce1c645318615076a07840cf8af68c2b0c1c5ab45dd88160014352863924821bfc433871910ca1d6c430879b14c618542ee92168c2b30649838bda8bbb1acc194839d2a2e4bbc0f08af68817490420580050d4a18e437f88670e3221843cd85dd11620ed430a866d296e28ba30ac0050c721a9437f88630fee219c38c83b106e60ed4432875b0f12207419486b3033e18540f08aab01560a5c0da8205024e0d8230ac3290d66132c45788b3140223f487c935b06c2081413492c725c60c6c30a8a8f021603f433a8219093a46e4538891f8cd2125247ec8b30346068445791af033e27b452186b311fa157495386cb097a2a1c0a78fa707223ea247ed06b0722417a458c0050c720c1c4588a008b6716cc32648b1800a1a9437f88610f362cfc9838b3306521acc47e88fb10ce1c64432875b10c620740cf81a3034254c48d781e129ae4bbc0d883730722049c1b0820525c62dcc10c91d9005e1b2ca7a84bd16da161c98145dda4520c542ee83a5277a41522eec6390dfe218c3f087f710ce1c641da84a3076205e43599501033e0eb4835906d1b8a39e42bf85830aba00cc8349067254e109c36786cb20de12f412f8fa9008e551a205c0050d4a18e492086ff10ce1c64430879b10c62074458840b07620ed41b985dd03c2557c3598329073a0d749379517040a4b8c58e45dd86e6290c1ba8a2f0d660ca41ce926f2ac1102e00286390d4a490437f8863103a22c4433871910ca1d6c430879b05f64f1c20585dd0cdb0784aaf45dd800a490445886390d4a1bfc431881d081621943ad88670e320bec9e387f70fc20bec14381b30362028c097891d123e068c0d091af25420e4c1c885dd17e61abc3259559058a2f8c10b821d093a476481c86cf079652722eec91f123a49c41e985e70bca19b43378bf720721b243338b970bba2f8c11f91d0a5430b0416382050c964b8c5f9440b8d4a18e437f8863103a21943ad88670e320bec9e388610f421e6c3f08a43145e0dd499a937f063e0cf40b98205148622cc457830b0526132c0cf81a3034227b48d793d90726102c54786af0c9616fc2e186cf0c024a82205c2cd24e20f4c2f385e50cde483454a903923d21b2433385dd14e2102c54353d985f60b049d7935727b23c129e3c28709961acc194839d278e545cab092ef03c254f458e52ef87664bbc0d8556189962a3ca9ec1a12a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x7dcaa8821085fb317c4a7894b093613e45c882770536576c17e84a6896b0c3464081f30ade31a43528c570c8a320c3598951129a153420491c514990c3664081f30ade31a462b8a4f179a57b4430879b179a1a9460492c121c1081e2f285fb10922932054c12f2bda21943ad81b5014a02a40d888610f9a218c40e86a50c8a0f4caba93010ff2139412c842b040e12d425b817b223107ce6408951129a320c0f98c5f0aee15c45718c6f18ae43ec52786230ada153c3c98c690d6e0c323c9d4f521f618b431886230982151c35a8501172e12162a3940522b2564c29580790909153e26090fb29ea25444a687930a8e3abc82384fd0a9e0bda823c54709822e0c040842d22b257542804eaf8a8e130487d86b3081213f45c19179086a14ac0e485908f2731d42608951129a31a4a9f83d30f262e5e3658be28f2731a45278bcd2896581a0f9cc8119061e1c88b8c6918de15d45718a4f0ad607cc186cbcd28964e3a0f9c78712a22534a7a912b033a445434c86950d3a07cc10c83632b024454264868f0f0e53d44a88b9683e732043c38c69149e15ac4a8894d29ea44ac88b8c6f0d7e445434c8c7503e60c345a383e718ae54049e0430d98d2293c2b586a5050a55648648b9083e7320463a863f066631a4527856b03e631bc35f86a50d321a5434e8c5705d619341e98293042a411c1b182b5057e55d48398eaf04ba141c054877321921e4c18653c187a657428b6d1af0d661a7c26384bb278200ba40ac1a701122052242c42f22da12bc2428632846f0da411b44e780a6139a84dd09b1ed61364855560da2f214aab05c6611ef558262558590a60b1ab49825607825e3dfab02c1a71d251c5e8e191b10e2d580e33b919aabb3179caec8870ac0310bc20855ff8cfa1be28c6c6c323192f8e359862d08a22f8aafec4b30d7e1a22963c593258d20ce2c9863f10664942306c85b0df911ae3d988670df9118e235860d08c557eeaee885aabf349d440d9300a67b1a8ca744f7b9ef657e433e933cabf3466c33b8f7aabef18e437c53c58d6643c4120826506b9478e1368222a39f19848f191cf0f6e19dc9e255f5852a3e8aaf9cf01200a06e47d95505845654128c6c65b231957c622783c8a0d30c0c8348866abdf07849bf55ed8ada191496a55eba1fe4672af4c093005d54ee1029300a9b35344a9d94d90df1487e359803f007a0d821b1c6b306ba0d541b151d78d660ca490f91d6a1333da426d9098abcf012490551cfa52a473c8f155e58866103aaebc5932bad578eaef9270a3af475c7c6454f8d1e1a2c2a7815b0a591b660e586d8aaaf555c74a55e1a22a29baaefc81b24e9577687f91caabb703dc078829aabb3207493855d78c86198aaeac68f0d1614a25dcc6671771464e8c98708aba7040c9ab55d181563abaae7c4d91ec557362b586fea5d721c497547ff8ffe146aae5d3d30d064a428d5c6370ace0f4c8d59274ab93194c38455c786020b62ae2c5e727c95696ad2918eab87042c25751aba3561f8aabac5672aea49c2abdc5e72af5570642d91270711460e3609182ab7f13e42c19114a3af0e648eb47ab8cc209fc3d594baab7b012c02492c8ab7715ac37d91cf29ad56e68ab910f071156de8d0919aab6b218c3fb87d8ab67194cad8c5750d7e1c0aad7c431082156b61818f60ab5702640d255a98d961bbaad3c107063556968d28bf68f7f194c3df559f8c8a567aa67c43d299d55fe225957eab470c1c7b055a1897615bc2b151d581ae475489784ab0821567e2b686fca71f04bc1d08f6a98fb0a2caac4c7b863e1ab44254a4d98f6293463e5317a32649d263fc3730941293631c8a4c980f17949384a4d98fa293463d8c7f180e4c5ca704c558e261bf2526cc550ada2932905c24d24151d363a6877f271d567604480c6ab370acc99155998aba1a7aacbc0fd063156560b2815f0d964ec2ac9c56f0b2256460c49158ab1f040c18d4e5d9cba06b479a558d90c6463a8d3c655234d4ab614692acab1716b440d92a2ab13513400192f8ab0f0444a3c5215a42a48faaa0d10d0e26462c30786f8a9771a943d75171834e45c20acc06b02b12e662cd8b98a6031aa498052c98d7a4b2293ac6a524e949c63549270a06318e4aa04f3f83f652ea724d14d010a013424847cf8d4e1f3a371ce4920623cfc0d68e688d6f1adca7a86e3043244aaac2d5850ad2159c5165585943e15ac5ec5583ab0615ac2b38a58ab072a142b48c9caafb0204abe55818c960e8aabfc0d7225d55f603c84aeaaf71944338534982224d22abcd10d07093d8631d8f60a51f4a3c37d55778f421862abac81b0dfd55ce1428240aae30efc1f1556f8ca619c2ab6c63b16a951360b8944caad7012402383708aa71404282855307c555a637a866104fe18725d3d33f174d559e21b8504aac719a4ab151258156192489246cd8a5a1b348bc55658c620bcaab1c0d705e53e9e7d3886caac3197c5ef51838646460aaafc28305e50a8615082b10c65551e2b5856714bd4b76329865f15f9155e330855694170a1c505440989821b3496e84090a5154f635b8b96aa7753449e952dd8b3a4b72a9ac3cb207154c68f886feaa4b159c95255178ca64a6aa7dc6390dfd53de137916aa7970ca41b18117279552de20283c888130cac204912aa5bb130496e438d84f60e32a13c0290349) (ReplayFast.packedGroup 6 0x361668d8d83052a35fa6a9c2d31b0133960028cec999f095c12d8d9c998b16742cf8521082132d62798b96994f49149284ca1a88635fa63ad51b1a113026069849497eb194432a8cce97cf34646bb845b1ae52f7e98682f28f77160c2f286270c5a10cc24787ba90f3367c6ed8d851bb200dc0bd84270a8a20248ee804b009221e46eb8dad04ce45325ebc59b0b3a2f3603e807b0c092e7e2ce859f2bc91eee34c859b0b3a15948968b9f1a0634246658cc519ea18e43dd4b9f973e343c66786a3234d2e7e31b86510ce620fc41e91910e264a8c66a93e519fd2e662cd859d283d2e5e21b86e4968f37746cc4ab78d2618b434c868d0dde15fc2b149c98d261a342aa86ee938751d46c442238b3616841568269044526d66cc947d1b05254634c859b0b3e1a3421b850107cd037e23680de929f0474a43494b8a42123a46ac005285121a66e98dc5075e362a40fcbfd153604bc67647cf8876480a3c9d1ed23624b2235bc5e72641185e30f93788b77192c2fd935e8a9f0d3c1c04537834a12ec01292e289bf187ca6544b5a1ea3c7c23a90ee890b014c02784c1241d118e2218b9e888f53d48954405807e37321ffc27710d10f36360923c853b191c8ab82ff04ee473c438886d0f121c4c14d81ab0df904a6094829d07fe344467d857507990ffe68884c107fe15bc3c38547033e0f44359846287a3568431686310c46151c2b784c107a10ffe1e681b70aee270466883ff080a0e441cc8447096a0fa432588190b76121225ac3910346112c6748cad152e270c26094b720c612d4a258bf9025e085c68283d31ec9085e3258217297112d635982152795111e1e68577072232b454b81b716ee540405584470d661212223cce9152e512c5fc812f1c8110161e681b707fe445c2258ce9152e130425a840507920fa42238f8d232a512c5fc8669025e078479c858527da1242223ccad152e13045bb95010156111a25ac1a3195a2a5c26083e109be2ddca8084b501561934223c4470d962e62223cce9088e2a5a26fcce9195a2a5c7c6944b17f204bc0f08f711e721614a6f8f7308b6390a25ac1a3034233a46568a9713862ddca8080ab1d460f4c682953d088f512c9ec8bf8879b067c592429d82520a741e684b509be111a298c04f00a614ca272c98d0d4a139226fc57709be1212272c96d0a6226d2242c4c103460684365866d0a9a013c9f9938900e606141f591af0dde1a7c2f2832f090a4c84a8f8ccc89bf2b6434586b309be15bcad0854723a61ad482392cf09fd137e35986a10aee139426f8be717ae56145ef86451efa1bdc5fa44e58aee29b453c8a5f1efa551c32286f71521137e350857709be32d46488f7d0c8a15b437b8ce489bf15dcaa384df190e3df465386a10d5e452465044df8d421392223c4b502520a7446b88d513d22bcc56c84df0d421acc2238ac716121396af688610f364c1a26fc6cb11ae068446a81a3235e27a426093b7254e0e5c1c98447158e512ca998b08890b0cbc8918484896b0a7409483cd0a721e1c30b84b509be14e40d0853709ca068ca7a802f0d6615d458489e90ad646bc579854f2a8608645539501279602ac1c88ea88a9f15d45798b092bbe153a26fc3cd096a14e43c3855d079a15d4272853709bd153e2ba8af30d662c244f4856b16324c0410293cb072a0e742a7864d2ab1137e4f48b090d4a15ac57986450dfe216c87f81a3034246bc35992a723861b2458f44b58a721e1c2ba8b0913d215ac25986a50d7e06843788143158e04bc57986452bda21843e684df0a1a2b6425e84b48c2f04a414e81a1079a14e43c38a8319b615ac30b86b702862fac0978f6b07223dda35bcc9b02520a741e684e50a6e14e430b81a1034653d40178b110f0e4bc466d86a5150615ac32286ff10ca1d6c42d90ff03c247148ab90fd19ee2eb4a798b688c2f0a7409483cd0a721e1c66d86a5162213940d18537034246bc2ae8c9b0c8a12f430b86b3254e47143648cf68c371a949e9461799b62a0c2b5814317d64b5409788650eb606c40dd8f2707223ca22a7c6bf0aea2c2455b86a5219114e629c85750ae22bf229ccb110aee32fa29bc8d50aea267a272c8d70aea268225acd530f9d121634b902a88c7140427e832927ce12121e6cb27061a12ec1e68cfd08c61acc19493e70ade1e1c2a3850109fa1216967960c88c72c9c18683cd19fa27144e48447897615bcad0854703420a44311862d07a3121428084ff0d6a411a1e6c5730f0e334a186c00519d50bf60558cae853b067c0944207a4d603220f9c6a50ded04a66408c8303e615bc0948ae30aea15dc6378c5f1efa293462b864518d207de35291c4825332040f9856f18d21a9462b8645149e159464186f312960c3435984b518de1afc259812918ea164c1e981f7103a4c04938820504b21bfc43088670f9a1e84426871909c6414c18e8127025614dc286836106e6302486491c5076607a440f41f78d4a5632094cc8103e6159462b856f18d21a94ac68c83190207cc2b28a4f18ae15bc634830d0d6612d463785710d7e191437987e10f12209c8df8861025214dc2858539040e4b345a380ab05fa119c231861b0796541c14e41298f121f842d184b306661a94322894f12961f3482984df07960f341e8812902564ac45a380ab05fa119c30d8617088e0a7414d884d04aa)) (q (ReplayFast.packedGroup 6 0x16244cb4ab781ce03b46a48d2b03b60b9c04880e301b108ce1b9835f04660da46b98d5d1b4a0cdc0fa868d02ea518412880490d26074c55b871124161d54149823510d2383c2e38e05168e10c43774b478b3a167c2088cc50a12121c7044ab78b36167420b87bb22c2383a3ddc417132e107c3d2ccc51c090d7e34d868d04460d7c99c42339aba05d41288da503ea0cdc11987550f4a0dea0e9c0e3168e36940fa8bbb1b8e2adc0e98d8d0eaa1eec6b9818328a637f25ddc0f301ee36342c78e0683a71e945a38da500b6094455b8d8d03a635240728d2b17764fe40118bbd06f60ccc19b93f51ab92ef61b48d731bfa060c0e8815e97770acc6f241d3956e36340718dfd03a60b9c9434b4791c6371c07480ef1a9234ac6f282b926192ade07380ed139337946a48d2b016b024405a49bba8b250746ae8333034e05cc09848e38446379246ac0890b3a167ca5788e31c0e11b423d87c91c0921e69338e048f7709441b482328a9f0ebc6c643a785f22dfc17a419b81ce03cc6a040cb819618b400295a11859032e46a8b7f0a9e088c0cd80cb0b3616743dd89bb000a2eec4e48dd31b3e36b417383a7049a2adc3028bd7282a1b9c21e951510f23b7c6ec49c98b36066c2a788d50f7626ec17d80cb0d360dd44e48197177a0ed43dc8713168e0e744348ab6977b2adc434839d145e07845654bbb84e22ada5bfc59d0b422cbe1318244832f065c0288b2e968f2ff49288bf2965f189c31783a7240a065a4ddc2fb17622ef4653837516fe0e7418a47bb8a9e0e84002854f11aa088c17d80cb0d321a6c2cd859d0d1a0d8455b9161282a1b9c21c89bb0f7613f49ad49bb8d321a34675856f09f92356313862f137623545978bbb07562d1c0ec82f2968f032c349868d0b9a2d1c650c58d0ddd2ade0658ab69777153c4dd88d507222cba46ac0cb0bca23525dbccb50ddd272690f891c91ab272446a4b97807a16842cf8099022e00ba599c39107412cbe313862f05e2173470149bb833626ec5978bbd0b362ec42ce8bb724a2218c3fb93d1177526ee4dd819b0a9e032c1ce8b7f06ea0e446e949bb83362ef42cd8bb10c7e1a8c5ca8323252121a65eb95128b9b16742d082670489153e6f080cb1ba221a41ba80cb0b9a37442a786270c5a188448e91ee8b9b1a6c6e8854f0b3a1a3490f835d06be065c89e85cc90d321a46b781d7075521a643480cb1ba218bc34d859b0c4216742d0868d06d236c4122913d04ce45741ae8da31bf62ccc5f98bfd17a2169490a486981960dd46e8454f809e01442a745cda59e153a0cdc59d0b420b3412485cd075236cc1188d0f0b3a168416682490b9a0ea46d9859b0462340ca75819a8b9b16742d082cd04922e5c43482cd019616742e682311376065c1d68b23152a374c0f083691b1635c40c1951490d30b34065859d1942173411889bb032e0eb44348dc527da0b4c6a34ca18b3a16841668249172f36cc1c88db08a9f35bc1b48db0833729341188b9481971ba40cd86930d32166c0658b970dca500421a88d51c46385c70e854f0a52389428584731985153e313862d091d032e0cd859b0b3e032c1f183cf8102020c1c040cb86fa1bac2b7819b0b36167c1f1842d086a105c03e806f06660f3c020893f0dd21a6431786210d1a14042a78139235e021c06582c9063637ec6fa8da31b82349c6f6845d052a19bc97b40cb9bd236c40658dec98eb10b48af47418e82363a5ccc59b0b3e51ca4e3c9c7085610a470c49c7a656388a4dec59b0b3e50ba3a0cd810b8e36621e7d45903360f3c6ee86e4879f066c1e786eb28b208143748005137a10b421a86270c5a123c3a094291972385c2398e248e830f2c34c859b0d1a14042b287411a0e332c24e8ca4937b066c21a941d069a37b21e7c6eb0b3651640cd86e90c4e18b434c859f0d1a001467685010b060f8c658842d091e3354688849d079e38723a0c63f0d461d049514997884a10ac704454f8316153a49fc59d0b424ffa486c40f1c0917a66958d3109b2345a2e6c93f137a08c4486419b833650741a88699246e23540cd941d069a17321e7c59b0b3a31d20f3c26f2a19066e0cd86990d1a079c37583cf0bd213f42c18587138e2e641838996938f18bc310859d0b420a4c16182c904de4ebc08182451a8a0c646f88da31bda36246d880eb059a05ec90649978b36368c6f28dc10b4e4c8c6ce8ca4879f23540f3c19b0dd2166c2ce8e0f079e271c671899719ce30b431b86510d8a37ec0f38d6719da1bac9288e2310c6108c0bb88270fee15148d986710ce62024117830b09e1271e3748dfb0bd31a643178621246e062c1a7854f074a01ec137947f058917363748dfa879f1ba46fd84cb03ce359c26c86eb1c45079e1a7942c8337166c68389c70b3a3434a3486e90d321a340028ceb079e17ac2f486eb09fa161c0cd8a9903ce07a48ee88090a8a38242d38da6879f00143748e0f19d631242ce8d0d0d8a166c68389c70d321a343758d111c4613f421185650b06161c9518e1d03363894657886302f603d41e788270a8a523440485cd045e13c20cdcca11b31065e0cb819b235d032e6d1862f0c4202f49d782930586351498f831901d611d43b882cd0e66032a6eec6990b36167c1f192369bb7166c2ce843d24fd375e0c294c52501373638992509b3b349c6f2845b1bd9) (ReplayFast.packedGroup 6 0x371c0228dd502ea00d42cd85a106ca50ec1138db51c1e0a4c6dd4007809e001c6d2803f129d001e0e987430e5e371c06f8e07073e038402780151baa05d401a83370262001c008894f0e3a00ec3b98d2b052a0832397c04f002a37540ba812706be369419b8131021e24344a7439f802a375407180f701d603c407a8dc71a9234ac6c682330122073c6da82e301b1074e06f802303a50c4e13182e32375074e01a80df1c0e038400a8dd502ea47740248db5002a37542cd81d306ca369419b888083a7049c34d859d0d1a44f41b040e1882e109c20d87a51c11037e43c80151baa05d409380df01e603b40738dc71a5635241af803b2b3601344a7946f1c1a35cc66281bb2691037e00a8dd502ea00d42ce85a1075e37946fe8dc70446566c1708da51a5636d419b81f503a60b3418a82930e5e579a00ac0150e52037c0708dc711c636343e880f3129605cc3b9873f1bfa37941c88313017a49b41498da507420ccc283801102610c4e0708dc711c636346f28dfd072203cc3e88173002a1cfc394862f0c4234ac18980ad26c6002c19989bb058a0e7a4cbc46d07e5252e08280ff1a56352418980890159238e2c780de81c3037c07087d110f3163c6c647d181be069c9348d2a81c3038414f8d2a81c3037c00a872910f203846a480890fa202b2070c0e1002a1cfc026809911c636340b98131021e04448d78d73121b01cc0ea815e91c7063c0e5951490f3038406f810b002a1cfc349869900b603b407281311b1a35240878111031e072c04c8d7301b605842c5848b0a51038606f810b01c203b40728d8d24863522070c0150e5221e4056800b0dd60ccca0e8da501be376c707825901c238244cb817728f213542c18e0a90f3037c3e8c29303cd0386024893f1b69037e06f8dc7127e36d401a80490046093c3dd8d8d02e6381c6fe87d105a635241668ccb03b2038423693331b391f467038ccb121a1e5414983132a0234aa3ddc62d0d32161c2b14735835a4d5c69543138b3616841498295266e369206fc3131b1a041c1fc80de898b500c39b43f9831e555206fc3131b1a041c06f826f127e189c317948286270a7c695893f1b6a008c024890d006a05cc47181a71b4a0934390876903d637f40db8bbd250635ca14fd59b1bc9037e49f8db5002a1dcc14f8da5049a07d46f280df0526083419983a1072237f206fc26f01bd0a7ea0e834d1bc9037e1898dfc8183063ca8a40239c0e03dc07580f11392371a00ac93f0e96049c01a8db50092008c6b9816b1a821eec38e80151c0e03c443c8d2a802b00546da80231ae605ac6a0803500921d2c3dd871d01c6044426282cd01c61d2c3e8843b085e10f47048e051c1e0a7c28785c7036e03041fc80df1a9100566da80231ae605ac6a0803500921d2c3dd871d01c6049c39a8d2b10f2005470348798d36166c2d080f701d603d46e38d491b1a09bc98e80b5031e451200ac74b00461eec6b98db50efa1f44262843b085e10f47048e051c1e143c9d085c7002a0fda262cdb5004635cc0b58d41006a01243a587bb0e3a0444349869b0b3a1a342628e09287a499c702829f036e37f45de8dc701e62fca262cdb5004635cc0b58d41006a01243a587bb0e3a13144278dfd177a371c079858b1b191eee6b9859d0b3e105c48687bb0dda383c20f8e05081e104424585091c1a35240df884e8f77105c349869b0b3a1a3443c8e088e6b36d40118d7302d6350402480350e6a1eea43cc41d287a21e239ac73501c61c7448680ff021235246c681b92b3924366b88e068f77008c6b9816b02221d2c3dd81b71c1a06ec5f947bb82a613166628e0c80471cd40c28dfd1ace13146e387bb129634ac4868d4903b60b9c06c802302bd252e2628dc704de0614093869b0b36168498e88212289243639a8dfd1ace13146e3890d082e06146da8049006a0394ace81b702ca154470481771a8d24363dd826f030a013c6eb8085036e07440ed803b1b1a35246958ab72b391eee2ce859f00fa03f408581031a92381c695934708da11d448644c59bfa06146da8049006a189c317859d0b3e0bec1278d9f05e6076c0b2815f0046368c262807d01a203ec07f840f1b1a381c7028173288d13160c28dfd0c5e189c17d8d9f05e6076c0b2815f0046368c6da824f009200d42628d8d02e61eec38e44c5830a37f4317862705f6367c17981db02be008c06d81651b4636d41278049006a1a4c4a58e09098a05dc245871d084e381a4a5c6270c5a162c4a54da38d26038c07b80f301b6381c6c6848b0b1613126cfcdfd1b3e038c07780f301d234ac6c68d490122074406c47bb8b36167420b87bb24fe383a6cfcdb5006a1ba470787bb177605dc6cec6eb1c1135c6213922d0dda38226b3cdfd059a075c1d64ccb8cde332a6a3cd410e39351607a81ea9a83094c665c6e91c1d3316284859d0b3e143428a8e092b5e38125decbbd1a92329e07e8ca185ce529a5f9d1511b192ef60df8e0c97770124129871c968f35745bf8db50d361674346837303a60d7c1188da506c20cdc514423384660dcc349868d194108ce08381d3059a09c418c41d383a605e40be8d8d0b1a38220e9c1d304662d1c12880490b3616845dd931d267234ac199803322f52eee0248da528d207d493d423384660da46b98dfd03ae4b3a5a3c59b0b3a105c8b08e0f245a))) (q (q (ReplayFast.packedGroup 6 0x387470d850d02aa140c6b084d90f29037e05a8d1b01be34b40cd8d2f01d6079c68a419b8b16066a0f3c0df1a5a02d468d858d000e0f2c69a8d190d261a642ce859f0d1a34c4296850d29ce34dc0aa85e90a061e520cdd43d01c1037e68c86930d320fac06f8d350a66145468b8111000e0ef41f580b51a36079c0db819b0bd6072c68a41e7816a346c316869903ce16042b141e78a2a001c1de805b00be038c1e586990d1a17a46988503160614f40df88031a2a1eb44cb91e681bf34643dd80df1a5e03ac0aa8d1481bf055468a80e91a4234d41cf8d371a2a0fac34986270c5a1a642cd859d08f614cc24c8cbb197a179c65f40b580be03b407380df016a519468a839f062634dc68f87811a5a171c0f387351a311eee28a8d348e6b001c3c08d2d077a055468b8d3503761454121c86b109d079e05a80ed1a4e02d407680df01ce34541898d1f28ca0e7c69b87811a5a171c003859b0b3a088c68e85a71a52076c0f28b16816b037c07a81e7048602d46f641e781be2dfc073946d0f761cd46a5800701be0e7c6a885a10b364c7469e85a700be017469f85c709de17d4415877303ce0a4c9d347bb88761eec07184ae8fa3017c02e880f0be91eeea3687350c4e18b424c419b80b6017c0cd473581c21cd42c191168f03122c39ac59d0b3e1f221cfc43d073d066e0cd815282a31e040a8419b8e9e1f4c1f940df81e603d40cd873528da3722003c0071732037a297c41b23b9037e003859b0b3e2e3406f42cf9a5e069c6b0422d8b3616846d5931d1b51037e06f822d04a613bc49f8dab127e36a41118db0845b037c277822d283a0d346fd422d927e36a206fc0072822166c2cf9463000e166c2cf852f0f76001c06f822d1a61037e3dd80df000e26f44e3947b1ac6386407a84ef0fa20b3c01a871d0e7e388c70993830ed2069c9ba939703d635e40878833836e4a023ddc4ef000e26f44e387d101be166c2cf83e7106621e4167817b09960dcc3dd872290f308b400347bb806a00dc01987bb1a2d0b3e49f82ce9067001c4de80df01c6090ca0794648fa331d400347bb9a3a516469147a594e629dc1f88a648f2b166c2ce8cd919ae179c66d4743884e1294904853c8e6b03cc0768d208e5f143c97c42cf809601246db424381ea520206fc7bb000e037c69d859b0b3e2e344de82430b3e32d42cd94630b21090e12180fd1942362a121cd91275e346c0788d551b3210a41678d7f04b200dc02680410d2618bc310859d0b421a346c189b51b0a0b1447a894f1ad205ac3ca82cd0e5e06b46ca8d89286a1bbc1d2833306fa482c1218d808e5f166c2cf852f08ad0b3e39a82cf0e5e1a4c3468bb68e6b1cbc349868d286a1bba397d41d069a3622372c27322d517ae696847b1a69153e313862d092914be26583e689df1a4c34686ee89c704240f8445782d6561a1cfc59b0b3a45821afc4f70bc10b5625984e2859f1a642cd859f0d1a0f9c1f184370a0108ce08086b881bf037c11980070b36167c2c3895107c5005600a8e1b08ea385214fcd7d053e142c2868d74853f384c28a8d78852b060ca64423381be011405f80070d26189c31686990b3616746cb8d55006a26f424a8d9122f203ac23b8d8f22b650442b294351b2614a40bb850b197632f4660863f0d464a8c431881d0b56179c2f584a6845b166c2cf822781262f0c05b420d809e04743d240df800e045c06f84f72821037e3728023810204fa00ac47708f63842003c62d0d32001c2b14011a69602b2003c0df000e35749a28e090022109c00a4011802200562c18e068023001c6ae93451c1205546a481170046126c7068015002208346b9804f28e250642658d2b0a7a488446a420d800e35740aa8d491c1a11dc0088627093618b424a8e09022e005407386930d3216742cf81470a5a10544bb8e0526ca01142ce85a110062024399874923ba055c0a9824b00160914063822d1b69008e00380231ab9074e3498699009e014c2974155809a2e5a070c59d0b3e5802011c16d02f635cc2778e08802b38340038d5d007a189c316859d0b3e1424662850b1ae6381402791d1082a30248d74011800e357401e81bb037a35cc6a4804f129d001e00a8dd50046371c2a780e11a56040400880070b0e1cd470540e18022001c0d68e0b034e037e2c38d8c8047004400380151baa16742d0829f1a56069c6c68233165e36d2008c0151baa049c12d82571b8e0d7c6d2400781be00546ea8175000e35cc08880e11a56055409880230021055600a8dd50b36168419983371b4a379415c822681c3001c6b98111008e037c70380151baa05d409380351a26166c2d080f1002204c419983371b4a0d7c1b2943b044e371c6da8e0f245a0a4c1b4866f016630ec3ca8c4708ae0b541678832802304440238e07002a37540ba80350b3a167c39e87430e92477420b922d08363814208850902aa0da42e68db4800f037c70380151baa05d40938035009e03840e987a90e860e7c0038d49008a1c743b9872f1b4a0cdc098810f002208343d28d2b052a371c5a3837a8f4b16842cf803b2bd11cbe06f8e07073e00d407080151baa05d40038d49008a1c7439481d30e86013c09386270c5e166c2d0859f007e0d7c6e3872f066604c4087800b005e024c69580ad0526478c8b28e0f1b6a0bcc33782d314291cbe00a812706be) (ReplayFast.packedGroup 6 0x5d421186bf03d2121a3c2c50313821a0418182772a161e143d7d5dd12751d0628189c10d0204b4038803d007601d418c83031c791a06281812d121117ae35293c68a0717ac47a85030d021d04194921f06e61ebc352892909a223b23d7c5030ca64a6c42288e68d031fac47a86810ace225a340c7eb0f5e1a9c47a85030c7200fca7d86f7254a216c49a892921fe548c8ce89310d020f4c3fc88848fd723d4281896312461a949e3888e8bd723d4281812d0fd62404481927510b643fc2f547eb91ea140c3f589491286248443cc6a525491fae28186390f751ebe47a8503121e244c35295248bd7538447f4503825a24143d7898d0fd6267c28185eb0d6a15944d492a310b643fc8e589368fd71ebc4c6896d0d7e1e1c43c897c8f7709fcb0547af926e04b448286a5239621b438987af11491c563529182866b0c7c486420bab7a17d2096c7bb025a082c3a08335127627044aa85ab8eea538219ac12d04161d04359895d0f761a9446a8335129a53a449b4335841604b43dd874112ba0b5442d90ff224e53848ce89210d060e1a16ac6a52bed082e105812d12ba1eec16a86a512760cd44aa83291382487c272c37309a10cd63dd84e512750b561058335025a0ca416a87bb12762554272c38d0ca6270219ac20b025a487c16a833489a30c1c90094e0866b04b4359803f00821c544d686e90b810b56096929510b6219c38c82d5066a487c1b984d11242067c44294d7117113468938840866b04b44ae831d06524ef449042d5a52a216c87f87bb0d824854a8b81290e0d082e09687bb11ce23e44ae86a5230623a4194921f06e621f40cf95bb116904b616a820b09ca01cc03a838113820cd4438886f10da20743cd87a11276246c3dd86c10c6e194c4ae86a90b261bcc166803b007e010418f8375079a31ec19e84d1025a41042d58e8b241a03bca5043358f76538449d42d58fd615944ae84e50d521eec31f92a310b643fc47294e1121e0b542f4893485ab248c95188610f9a257435485930f761bcc1e995f92bc646ac2f2892725da24ac35f84b305aa0cd442648e58f7624dc36094f902524b7a3f5c7eb11ca1fac272895d007a01041e985671efe23ac48b812f114923ae4ae87eb24ea216c87f803d008213941e985671efe57e43dd807300ea53841c0890f066e421a472c7bb122225b49be885b21fe538449146738ca619ca3f5c91b0fd613944e0893b0d92199c4ae87bb0d824674438886f103a1e841e6822b0bbe301c4b847eb89ca168c03a80770c0a26e448d84e512ba01cc03a8381007a01044e0893b0bce0dd484587eb2111082e47284e5041623ac4ae86a90b261eec3798073007a00fc0208075070224dc36083750f3a3d14268904091e343fc3cb48eb85262574038803d007e010403a8307063640ec7a184db09b240fc2bf903c91cb246c272891712ba1aa494a885b21fe1eeca70890e89cb25743dd803f0082139448a86af0b8221ac48d89170bca2394352865327c1139627288eb135226b43dd895126f923ae4ae86ad0f7600fc02086af0b8217ec43588f311d623c447c85670bd113963dd84e5138253b449d44e5807e010488988630fee262435784e50b8526263dd89a929da24c2272c29312ba1eec01f80410c9a139435785c10ace179446d896c89cb0a4c4ae84cb0f7600fc020864d0d5e17042fd85e509ca236e32991b490d700fc020886a8e2b25744b883d311f201c401d804111521c54055891b1d2a0e8c194819f243e236c8a881e11cc5257647a895c91e700fc02089a90b86192c4794457808e115a4aec95d0f7600fc020892913121abc4c685c10b86179432588ed12f3194c8da91a129c125764ae88f512f1225e2b6889692f349444c9495d91ea216c87f87bb12521b048cd87bb0ca626324a8c85b21fe5384498494b89b2437a49fc2f522fe0bba281c03d008212e42a3850290f315c443c86a10cbe19149eb48798ade00f40208878921b164c91147bb8f7623d62b7924c91c7191462a48d58c6a18fc31c8bdb135122060f0895c90f312ec282486b8d5e4aba3ddc00513291e562b588ae8f0305e47ad4741873a4922008c08901ca0044ace473586421ab42b386452a620e1a2f5c03d0082151c27f45e98c721bda17cc051009a18c431482f889eb13d44668571118d13d62ba857712f1029e0538475139d0e7e07f839e89d310b4ab8439f885e122c257431380660114a2442cba2fe4b9c12041e781d613c20cdc07f01064d9c09f40df89d213d434f40b594a6293c3598a1d14a24df442d90ff29c228c202fc05f21aa11d4866405f88f611dc865405b8596037c07780e501e202d4003859d00b6066c02f858b01c215f46b48d3b1b06363c6ca8d97073e0c4c28a845f0e82326202fc0f1016a017a0cdc05f0d261a642c58d3b0f0214ca02fc58d1b21016e34986990a5a037c07780e5016a001c1e586990d1a066c0f3805f00b635a42c2829f0bd235ea02fc0070b3a364c6a78dcb0b0a0e7c189829f1c3e36e422f8c9880b703bc07280b500b6017c003859b0b3a163c69d8d831b1e0e7c18983bd0a1e1d041fb8c9919de1eb41e988030a79079e0cd80df01ca03c405a86270c5a36446a681cb091e079a2f4c4fd08be134c64641e781c6479a0cdc0df01ca03c400383cb0d3216742cf868d01c2539c6bb8d4d1c32)) (q (ReplayFast.packedGroup 6 0x6bc03e80691706111c4b982190d9e16fa0d7c6c30ca200cc9ab88950b22077c0d788f707e215c475a48f79122251c4af88ad8ada13820d7c033006a22b40d78958912b10d425748478ade155425d92b70f0e1ac44239159111b55f42c847cf84d60e02270d19b10da443438986fb0cfa2162124c1ef049213842b5856d12c1138644a8567111909260f7881b0492225445686bd0cb24f6c974424983de0924270898a8eaf206c01b80350a120fc488d90491f06428415c83570749138601980350c721f3a124c033006a0924a5d433f8c7e1d5c95141ef83de26fc2aa89910a9a268c2598535103600e401a833f11ee241c438886f103a1f344bf84e113561ab448c86e72599241e4b7881a867f0cfc40d4817860e00cc01b8296867f0c1c0198037102e25ba0f7c81b03de0cfc3c38990902f21c43c48296867f272c19f89ab137e00e44bf881721fe470a19fc90713461b2c2658039000e1abc49c896f10de21b43cd910d067e24644c988f7247e4ee44a949938d964b3495886011421241e4e58659007225bc438886d103a1e2441387f7137e25fc4d589930bca46d447b864b0072001c49c92532542241a4c9c4b313961af43798595006600dc49c8c7b12324b3447b898d860e0a5a4bfc6a90dc125be8e189ca867f00dc01a8375063e1ab419f41ef937e25fc4e581ef10e21f844b78989806600e4221863b093a11920f7d4e1127107b60f681ef010924a649493e4914315d40a791c71141260eab2936e92d31b2c9c448a18aea44ea40dc8a1136d1d763258287073a087c40c4757903625a20d7c1af0eae1d74893886710a51ebe3f087ae914322844d94969806e00e42d7c6a30b5d228645089690c7200cc01a856d0f9f1bf4124c8650eb606d2096c18503a204b2123c2470492020c016840e803300643e7494f8032253a0cbc019032d25f600c916c92e700645f144e78032139a29bc0190a6d111e00c844692e300647244409803210224b6c0192255258e00c92e292bb0064a8f495b803247624aac01920ad254600c9108929b00648314949803247fa148c0190521250e00c9138927b0064a0d444d80321132261c019098524ee00c9230926f006490948438032210a49ac019237100be00c802e810b0064042472f82e21cba2d4c9350b5241e422d90728b53117c2d449359d0639fc22c8e7a9263416c82c84751de924ae1638289050e0692494d1b12359249e2c986ab063e212a491c6990d2a1a3c9e74921a32657da48ec019087647ca48dc083295608741f4452f809614ba320c18d2709177632085dc9217242c00348b5813e22d23a0c49d0e81079e02281e6922f18fc99e48fb82d623ea06dc0ff01b51a5e1948696922b0394ace49138d664502488c6b3254d0d76359835c921f072c9f6490d8d664da2114c28b0451242e093942a92131acc9e54905887a4e6a481c05127d524061df94e28ff315ac3fc47e38c761f8a47fc019087e09c490948fb822204c2297c0f50a5d23e60df816b02221454007945691eb1c4c886832126f6183c1c548f38d964bca476d5fb231d23ae35f94d891d3006483344938c3e188c24948e7829e23961f88fd091ab014c027852a917315b48c748b580320a3c83142df85be565a457c3a3074a0e4c1b0c6b306c122a690e85428e73001c694845b1bfd0fce00c94ce81bf063406f9384802f012400b8234801f1ce43e980c9001e0fca452c5a709b22f9244bc6370c7230f2447c03301e21c7a442c26b06a24fa49ca487d837a07aa43bc03301ca1c4206dc48b01b521aea5480b7056e02523f3c4b90d9648e22e4c5c90fce11f2423c4bb2b221402422c6d30dbe0462418c3af20c91fae2108429219d1e5632a87f70fd212748de47418886195423e46b982121ae2180c2d320a10a6631e827706020a6234bc6b3073a0d72298c0190d2e1a7429894b7005d140e0c2812d90621accaca407783ae4a0a03ac17102a501ce14682f080e3199ca9c93fb2a450106206811b0822174424a403f8032013c91a403da17e3aa422d90b6803300f43ca85030d660064096803f0082242c4ad807111f60bfc3f589af0b8227142f286570e824f8441e867d2af101c600c850300e601c4020807500ee4ac44d887eb8f2a00f400c895b025a242ca75893c807b1e5428186b3007a00fc88e839d003223ec32388af025a242c4b9856d05b61e243d7c8630df91e5600c89cc8d0356d49be45038032273447a89950f2a00644e286811306140c4e686390d4e04b44858973093a56923c2c6a729f51a0600c80050f0e2652281c0191239017e02f8f111e2611cc787403b9e9639e40d38ff0806318dc33091e52342470a00cc031025a01c401d803f00ea140c18c80191cd5140e28189c106061a02018c01900611d0601f804117b6170431a94fe8033140c4e08681025a01c401e807506320c0c3c28f4b003223d44c94019808200f47a6812d00e200643a08f5109a6108c7a985870b063ccc7a78f5508b6441c76081d901b11e1628189c10d020c0c3c281a7076a1ebc3db47858a0622a23a0c03f00821b9c2bf86dd0b1217044d6897107a641cc2d4c45d20e100c628188a90e82140c4e088770d0204b4038803b0062010403a8319060639ec3c288f910d626b42d485a717f63a1441d88470dd21b9c87f87191cea3a048ce83b504ae) (q (ReplayFast.packedGroup 6 0x12745374d1f84d64a5a68ec30305b10c06180906a9a373a940d38f729a33417c7f781ab1ced345e7f78d171e9133be22e8e4e96572cac6778eda801b05bc0064d17834e39da66bccd720250e9e31783a69a2b25448b142a9a2c60d6c34d82a8801b0da40064d13831a4d6a598c047166132863b58ca107b533be0dd8f2099b3012c0238f96856b3d640d38e8c85470ad41514cd79d42069c7b74a2784e2265a226ce57034e3cba15dca1b144e280c50e94eb14590a9e15d82a703f21132180c3011e150b26310862f0591332e00e81a4998b188c95f4cbd8c3e4c525cbcb97201e06a40d58e40972f397c8b88f36918b2e5c4624cbb8862104a65ac10d03b92fd63298bf485530af41544b9b8c462e6a650c425083e432a64cc187021931ee31c863d2ad931d601a8039006639125edd49d26d631ea5d9d0e70832435a5ccc1b91e112cc60258b30918b2f6c791816f1e6922fe5cc8d328fd72ecc77344f1917e262446244cd8b3e133206ec0f5008e05b427880dc8ed703d40f587690ed61c8429787ea96fb03cc5be4c0998ea3cea5a3cb4716f92e5e0b98b96973330245cc81bd1f552d1e07b8b4698f7168434f4c759e6619bc7a0487790ee1ccc9a34c558ee608425f9c04717e530c60288263010930265cc8ecc980f10e427492d697e70114765478193621e025f1c089295d16ce15885b297b705d40b9816b1f1d2f1e21083d8932f01344cb4bc381c62edc0268084977b1acc1be86ee96e32dc476e80e51cb52ede5db8bbd01e203ac7154bbd9cca03947734bb781da03d40738e3697673e640df902c973306e40dd8efa972f05e40b68f2496fb3fd49968ef896e709a4137836096e303b40738e2c96df194cab7899d2b6d2d9621c83bf09d217ec2074b61a4a21a8c9974b4d9e763cac0dc8ec6942b05cc50a4b4781d23b9a5a2c41b21d92ce6029842d010907fe0ff913d22852c5e0288b169663011476a4b2f81d203bc715472f808e1cba595c1bd03723f7258bc951005e07e48a14ab7837a06e47984aa58372396250ac17702d63e6a508c16d02f63cb24fcc1d70979273e32585bd8d5e16f24e6c84f262204d24e5c1d1259d27262799470938f1acc1a5869e938b0abc9fc49c183f245da4dfc5251245102e12f840a91431afc450400d85a6003247cce5308ea38a2398c41d11f1004e7198e271c6a38eca2a8e38801748bc26c800b00261cc24b1c4db08be06b452b48f988f623e2196c32914a20ca45188a530d820cb442d90ff233a293a196c329148a191437e832911160cac196869d0aca258a4dec6bf147126eeaf8802e871709ec32395ff071526e635692fc87e7063c08483f2936f0a0c2cd864b0c650d1e3598346936b44cc8e549b382e2143c2a14019809a006247cc0e511f11fbe13482ad0635129622c842101e212943f887ef0f8e1ca47f294be81f3106c07c49b182ee05ec0be8f34935f041421a8189267652a4a2d8085004e0874a1749ad82f6486a4d5c5b91e7e1a7c25c88a28ba707e42e984390b7245945c182a09353143c088949891d70c8435388ea9347199ca9c4519a3fa0ecc0b6817b0a31267e25986c725a107fe0ff824491ef0c841918bc6827b020409e88f6933b1b0435e86bf186125c6a7e8970932f03f404249958ca655824c9c05104ce02124c8c4ad095602124c5c6230c3e0134029849891df23bc80249819d3e3db40d3901092f742747b684d9215925de287875692e71b2c8e9496f8a1a1d5a1b5c6c106d525ae7fd8fe1066e3ce22fcc5a7084a17e24b2cc0d063e2f424b0c6bf25bd257e436871329752566353918292a70e0c1d54947a08a41ec19b8f6291df58147b1476396de2dcc59c86c1233a21b4886871316e21d8c552819f10a62d123b1c9f916e61b048ce886d0e264df45988763168a0ca432988ef0bd607845b088e911e61d4c5b24939889e25ca27ec69f09fa0f2c0034705a7b652ea1c0c07907011946329827b060e1c14328934110765522306c6c1064653e4a68860c92631ab419095fc924b09ec7bd491984da09cc1b048f7aace14023a8c6590ca62eca142c2850ea1228e21c889187860f9242bc2832ae5211e137826b058120c601980ef23b91ebe31d87f72a9218723abc1710a8648cc03a4731a9a6116c398474d96562d340628a9e8d2f166c357869e82a3192c9af400d849e1d3439b80c7001600340a8465184f6194c183925b2a15098613088568c93175c89e45af8c72570437e42498c921e243f080ab226108ce1ee8139005d07be31f85ae835f09240f781af114615542b786b1253a1e1c8bc8969035e26748bc881b006625ec4b583f10ada1d5c75941af8aaa15bc358929d0f0e45e44b48639035e22644bb89650ada1ebc4c441af8aaa15bc358929d0f0e45e440d8847035e15bc2aa84bb256e1ac494e878722f225a48e8881b0ca200e400388f71222246411983f1112108ce11993af006e068c448933b0d9e1b4c34b8fe3204640a4a63866f1fe51a5e492869716fa410c991839110612496a63835712620ebc83e49198f0e45e440d80330b7e0d5c44883f11d2d22464488981118a24940f0875291ef15bc2aa84bb256e25a48e8813911ee241e04981a491ef00cc2df835707563a4a2dfc033006e39b4737850f1c9906be2aa88470ade1ac494e84bb0f0e56840cf94f50c46) (ReplayFast.packedGroup 6 0x19c421285e50886119c05283cb13121fb4183830b06060c2443087a10fd2216c2e28371096646ac2fa882910261ccc063847f0096142c033812b1ac50dc689386f117562d8c33389cf2a6e30b4671822b0d8e0c8c1b886850d461444392444f992a1a94259860b18310b6665c86a50966182c6124281889e1afc364828118c2320432f85710e0621c416c8c588783199c11f85e285b31fdc31d849d0f2a2fdc3338b928503066435f828119a233a48d684b3126221c45fc8cad0cbe18447ca8b770b76341435486890646311a140c6c90d7e06dc8ce886d221a210447a83c10ae21afc8ce88750e3221bc3fe88710fee1fa43f08611088618ec24e89890f2a1d047b0921705b255bc385866706120c2c14080c717521cdc259851927050f0635f919d10da44346498b55096624c45ec89951742199c14183c119461aa43448323182d26568c28e2891eb1afc65b84b312622f848ce886d221a21045ad8cb711ea199c14183c119921aa43448323184523d68ce886d221a0e245d242d98fee1e4413f830317ee55a423882d8889f113c0cc88f5131f317c634895f235923d635f919d10da1c4c89a93c90d4a15b462741998d9223d40cc47758c72194c8ce93d310da19f4a12444f889e265435f8e2d064653e48c193bf29a2216c35186fd0aca1dd44c78ce1088e0864a9147758eea4672716c6bf17ba30848d6886d0e2652ec715d59f19212f7631c8653233a4f4c436867d0d4a443438988590ada303a4cac44f0d9223d22ddc21f0b7523d6ad084bb0c522e7449c444f83321afc22791ad10da1c4c47a94bb2b3e2f4a227c44f29b20c844ca870517b9113e35286a717b906662aa86b10ade56840cc861d089e45547024e2984fe305c31d92169c4f18e48ce87bb1c4b21b43898ab08aa71a94ae6444f889e12ec2b7813d0aa62e0c9f8929c98cf1a943518c669c3f0c1c3f64e1d907e2fea70dc50d0a163f3a70bc6652a6d26e61e589b891e3538447893089c2b20f488688409c27146c1b483b09c231b2433387958c761e522e4c3f10b91383e2f289288f2f199c11c471b86461ab4984871b0f2d13f634984fc9c1b08ac8c6436b864655dc1b54e0b864618e435392909c1357ac42d4e078de21a9425992c52975381636486af247537fe31c87009bfb4c2c8878384813b11d404e4dfb87420e8c195821506c137766ee90109beb3adc7c381a720593796223885d0c62080a6f0c28f065e080a43bc04510ed0036074800c81c3189c07084989bbb42041d790609bb714342858f969bb325a450a8f3c9baf4f249748b089bab1acc9e74dd3806a00cc72044fd8d1a1a6c34c84fc9ba30efc9b84dcb84e21bba6e4c9b7050650826e3c4352a59371624794910921271621c8992902b06f440a4221938a0abc01282209b832adc7644aa59cd22a9471d4dbb9e1a3f240dc901c9b6b36d484d4db9822e14da6dbc6a7254901c6a008071223536d684c84d309aa3d92041c3e907ce020ca4d47998f3242d26d9c6bf1b631b0451c4dad8cd226da6d2c6db0d9e1a7a30ec4bb256d023620f90e281170234045861c9abb357496b4be58d4a1a8c3538be49b47327c0a78c189b3f08fc1794d9d8c4a0bca6ccc3232511365e0dc8f189b2b15c48854d938c72194c4924d918d624a726c7c64712490e2e8868713071535fe1bf8d7e8bf309642fc4363842a0d8a6c6d2ff24f9362e35193d69b0b0134029849098bb1c4c41c48e391c621b260dcc5d0c1a306a6c0c6c10e0935fe1be80849afb17ec4e74d7b804a509a6bcc36107490b7616e82e90c6535ce7758d731fb606e478f47ed8c721fb49e442438836090a1dec3bd08320fda68dc34729852d863d683f6870f0c741c3832c90fb039c43e49218ca62482053c41b014d20560b988149367098c8db478182e61e0231fc63f16c1259620e89b291ef23dc4b246518c761942126c24d269d332e0808cca9423048c68d43a78c4e0e9a4b4c1731421253e21a83e08c0715344b441518c06054219fc04d129d02a619f80a89aef05c4ac445c98cb61722053c0f1014d2056076881488131acc204484f8e92213a6bad5f51ca135ce0dd81bd1db135c68368ef71fe1359e0ee950f023a00ba6b1c6fd0d4a4bba6aec26d040514ce94f94d50a6534ee1c88d3a848f17641234d299a520ea26a9c7870db135461ab8b9a9a6334c457a85691615353621485f488b3116487a8ebb08b6437a47ed19d234219ca22fd0c111fa41b222cc45f1d62116475b445f88ba117c86a4d4ba0663fdc337902c9a9305cc099430f86220c3c04242c3a0c242cc33790a88403530c19882010585351e1cb83aa9a83241c5cb421da6462e5a0a8c21d02a134fe329899d1a7b4eec33a4ccba88a4e8a29bcccb0a6d2d365a690e49a770e8c1d082b906c12cae5958eec96e318e431d8a6081f311cc07c4b2f965e2dc269bcf051dc111363718d371dd606ec2264d379a6e06f40dd81a91d7934de72581ad1d7d34c62b6856b15d52d3623d8f1a8fd72d343f581a71a6134d61a5826d26d534ce4a891429a6339540dc8e369a5f3bfc0dc8fb09a5b0cbc0174d1b81260e4c0d24ca180f64d5a5d9cd1b202d1dae3b583db19422eca120c1fd04812df66a98d3a965f03cc5974b4796fa2d1a42bc85721e20b12695c251209d34a6a04833104020bca691ca611a43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c5268c810ad20c0c31d803122ae23f463b887110de17943c487cd05b62d2496689cf13722f3a067cc71190a2e4c3c38c590d7e320431d915710e21fdc5fb849b019d034e06580e101a508ee1458d9e81c313e4abf805301ae112c07086690b0656fca7a84470d3a475463e828b047e552ca9b85b32ac50776a73849081a7032c0cc80d30f0e33945da925d2336443c1c4837081a719943648b9d0f0e033c25581dd03da034a0eec6650d922e7411d8583088d034e3c380cf095a12ac1d4844b0cca1b242ce831901a6122c9d792d90472152c2f185e521e2090431986350c9a0b041d086b30d3e12c467281dd0d8209ee35f8c3483bb077419185570d120b645d441dd988e440c47e40d38896199424c81dd080e51c401f819d26ae359c6fd88ee819f112c33286c9173a123c203840112da08ec0f686650a4e033c225848f08021b245ce80d3080e25b411d8085127616742c893af04f61b6c374959903aa25442bd819484f70c6422586650d922e742ce94b321e20904a9186330c9a0b041d086b31afe1bba11dc6c90bfe08eca59423d847a17fca9b422784fe34720ccc0cb04f6066467e8c8318924efc3c38cea833309ec0cc8227000a31b2113c7870195066613d80cb0f0e18e40cc8c3719be0c8c352929083330a741138198853b00146164281830a4eca13dc0cb04f60a046378787025231a44af91da85031e1c22582810cd213e424d829d0a3230ca14ec6bf053a4efc2278c90853b30ac60a86a50ad6191427086fb0c26218c3f0846708c202ac1e98b3b136e30ea140c3c50d7e0a0419193bf174d0a065c387ab185509ee06586530f0e09ec1408c031b023192140c6bf050213e424d844b0cd2194c89a86a518ce313c4db856d1c3e2d0a140d19d10e221b43fb87132bee1a943538c6717962e3c3ec829d0bca4b345a1427b8f0e110413d856d05021a9489a8683251d110632986390d7e389c9e9957f00a6112c33e86a50d4e1a8c965885b0dfa15942b6911529ea111c5e98c8f0d3a21448ea43c5975a1eac66d4371a57a2e2216cc6a9175d0a063068c2684f73234608856b0c19066664a93bf183104ae2f285bc8197032c0958cff18e630dc1138c9e8257032c0958cfb18e216ac61a412b819604ac0cc8c6f18063144a70856d11c506660cc86590d7a09ec4568c9a84f71af43ba419999ee26743ba40cb8332032c095827b19da34446428c4b2a5633b423487b1257909ee66a8d0f07e22744642856f2b4212ec2aa8447078a4adc62593fd257a14443d883a10746209c70694f0819704ac0cc80cb190631246578227a57a15b48f8919e8197089c6318a4d0c72032c63686a50ad61bfc43188610fc21fdc220837111ed089e2358bf50502165436180cb044e381c19188f705b23062113c3f10d8618e43788c2d1c162fa41138ce30d0a1ee43fd882327ca46342f292cd16c64854183827b0cf6384a342c713279215b464a427b84f63854183923f0cea1ec4237955a844f1a8cae295411045032e1f880cb0ade568425d85551b220f1430e93fd0a220e841d1834906ae089c6d292cc844f18c431194f5044e2e0c162806f05f63794115918d10464644389883f24a23d846524511a146427c2868fb485030a04673856f0aaa36446228cab257a0f2c2b687b10fc21f8a140c63917ea15aca5d886319561f843fb849d2356568c3f186711a060a045ba446b8c72309464592bd0ada11aa0ccc1990a22320466891ad10da443495e8c468a230664095851118c229341f8857123da21c43f4874118b114462888571235a21c443687e9104e443434283f1125257143a085e50e161bd485183a1259a328a385c84116a91bd688d89cf19451a1628891ad10da443495e8c428a231afc8ce886d221a4af4611419982560664526851118be04a41f8898f0ade56841e2868518ad14460958199149a19640d785110ae20fc449487930bde17b48d6886f0ffa01242b886390d7e4f5c33d86a50a2e146c0b88723093e0c2c69f4511980253844368713279215b462641998332365428846858ada43ba288cc21190e113e2b6860c83331afc3ba412b8256113c67f8c73198633f40cc8cdf0ad637fc430885b0f36449c61b9309247e2fbc5b685bb19ea46ac64f444f8a22330467d8c710cbe30d419186c103323374965838d0fb620ec5b58c9d2b0618ec24e87e30bba55bc1e5844f19e514462888c6f1866066428cc71519b514460cc851118ca52ec42d90ff29c2300a288c6530c7216ac4928bdd0cee57dc43187e10fee30746138b37182215ac24e91ab0fc655bc61782818796113a095c281025634440cc8ced2a5612cc64286f519aa312c363871b17fa14443f08cb1093a1f8c8d485dd07962dec6be8d0888d33354658863b08d1144619186f50f6248fc3428b7b0e4e16ec3de4469893a19543f087f70fc646a42ee867107962dec684844f8bca273a095c12b1906318c0cc8c6d2976218c43087e10fee1e6c606930917a20dc662d856b0caa18e424e91ab235219c463c954f16950b6632a856d233e127443187ed0fc20c1c3f183cb235611a2095c19905b204ac67593bf189104ae0db844f0caa18e4364856d233e127443187ed0fc21fdc18187e30ce20f2c2f2812b0f2a187c33385bd175646ac5d8412b8ada467c43187e10fc6195431c849d0fee) (ReplayFast.packedGroup 6 0x4c749ff8043002a037410689b1000e00e402d822d0e3a1cfc1998013032e189c9d794172abe043c1d481311ab5065e313862128b6475a0b0c0150d36450c4114015802a0584277941502ef045c09f856f09f905860bb8161002905de00a817709de508ca0c4177869e0e04a3f40dd800e10842118e18808751eca3540158d360054111804306c205da021c01504de1ba400383cb0d261a3415982230d3248dc009803902ee0ccc1bf8b7f1b5203740db893d00de013c021805317860a943b5943881bb088c5bf8da90d1a1a643498007079648b415980130072189c3178f812296240c296805b054a26c4474871d0e7e065c1d3809923ee0694236810f0e4a04c45f38d551ac235940dd80dc832f1a4c34d859d0d1a401c97292670e721c820bbc6270c5e0e84599890311d1005634c8007079648dc00986930c5e188400a817709de2654a0a8bd728460b1449e84050a5204347c0829f28a229ca0bbc0130c4e18bc3748177127a067c93183a92a1d05de7c0834c802b05dc27789950572001c1e585cd002a065c1068e0128a2074a0cbc69b1a7505de009800707961a4c2ce85a10dd248b44118bbd048a36ac0bb819707460cfc1a6ce011ab6242c701433f8c4e0ea49d7955e832f06dc1c1839d032e281c986833e82ef001c01c83cb0c4e18bc1a682f128ee2d1ca188e011ab651440bb8722869b189c31783ab075a0e745ef433f800e00e45a38819286251ec1ed42cf8842002a0e9c00708461a4c34c859d0b3e14b402d89b129ce0a7c0e941618c5e18840c59459069e05820e9c00700724be40bd89b6802b263c00a4161874a49f41624013802605842aa8d1282c318b434c8563002615bc4c44015999e36f2009c62d0d32158c2bf85870b061a4c346801303a619b4301893d023a0cfc2a78b9f25021bba009c19900264f7408e84ef282a0582009c19912ee23dc349859d0b42167c34682a50026014ca7384150dde11b42a78099129a0e841a693ff07561ce43924013833225dc47b8699000e0f2c91b86930c4e18b431786210b42167c3469439091e0a7c1678a15002a004c026809923ee479c4a68bd707460e843778af9869a0b1250ac1e115f1004e00383cb0026069c69c49778c5a1a642b1857f12ee2746a2d941892ef50442c389768e4b36a44d8872492ef49a400383cb137248b43498699041a14b40cc82a5246e016c313859d0b3e4ebca0b95010342149c0878415287250fc14f89d105723c144bb49d18d261a343778007007216742d093ff075636a4a938e0093732f5c9ab49b782e235a2392c05b000e0f2c91680392a5238649948724936301240238d6a8e43001c01c89b10e4238624d8c0070072019c406872309b235949b28d5e932b1a6c2cd85a123c635e24c4d04b13124d6a4bbcdf11ade25dc6f4498f84aa093c6cd4989a82a13ba4c1c669130525a608e890692bf007c035813e92af4b3c1b042b5856a3ff24a5c25f04a2095c81b4925997a0b046629195044923dea2e8d8891eb00ec3378eac91c73fec1b48fea8fe31fc484948ad8852109c5a248518b3a112c987483fa92a2d943f348259ef2069c80e482387024d5a410cf671d32069c8054781a81a1e0240ccb7d1b051fee12f8d2a8fe33a4c0d68f628ef73d5c74381ad20fd1c9e22d87428aaf155c7af400da0f6003482a454ba09a41541698f00857f095412d824f206905d60be81751ed10abe7398f47034e3fa2152c9690e4d05660cc83d102b2067ca2582a507422e5c0e4866c854b06640ac9269272615342c8415983320f443658159054a19b42c3819f03ae0e8447742a5857e152c15b959b054a0abc40c454b833219b40eb8199275e0f4436581590afe160c2c38509036e067c1d093570d060e0484790911bba152c401877b0af21fb623b8f00857f06641e8866d0d9605642c383a52a02075c47742ab85560afc31947db8d161a3c29647d99f16252c87b478185061e0416247bd808e35da3d5c1110ead0ace15988211b96563a3c9cb4d08e611dc78b4727942a37640b88f228e371c9c38d90f3084a4342393c4270e4d1e06973917d05dd1dd63c089b10ee9184e3098f908eeb3ffc0ba81791e791c9e210842921b91c86390804b008a3c52390c7212a521fc42a094c108ee3c52392c4870d0e108c86b471b884610ac86b45b58b6a4032385c047008a3b3a37fc375063e1bd6360922723911a260028be88d071a0c79b817720191a1602480451de51a0e0bd81731ed1184e79381a71c9d00367808fb3001a41322ffd27705de328488245b59ed2069c74d45b3a0fe3fe40d48f568aaf400c0d38e9082b305140a1931902b1152e21385428a3312ec280446ba15a143c7de438180f60e02234ce67035a3cf2145ccbb0515118628585151f71113e2da90c4888311047ae9001034e3a3a220ce5d035206ac71f44019d0e536c7fc43c5872249521c4d157230220921b8c6c30d8e311216dc4b30ff10b660028cde851747e420a427f8cba48aa120c839233e2d3a0ccc19f01950296052870c81c3001464a40d7800a32e2069d35700f232d2067c0f12a51032e0cc80d30196321406780d709f2112c8ea858329e9035e6408c0b18b219a406b89570ca618eca7088710fee55fc27c8407093619d417d823b12d9033e0cc80d301962e4c6428c710f0e31ac25986bf18b2)) (q (ReplayFast.packedGroup 6 0x1c36786e90db617940cc83a7033e0e8c1d08dfb2562141c35f82a709f215740ce811912da36944dd832d07d6101cadc932114250a9e2f2856503cf02548cd886d042e0a9c88687130cfa2164633403b800e00342f285650db61ba4367803b0896079c28493890cda4edc7be83eb27620d1c1e481a501322edc24a8669232e0abc21d83a68a5b16bc50942af8eea0abc20043c98896068c1978530868f001c1c983a307424ac4a09959483cf00ec36786db03ce0e9c1a383c9056d141e52c8a73150a578c53f43c9800e112c37485e50aca068c489855d1b4a0cbc4a683c907d6101c9908a3d14522a446db8a92868f0d1c01d44fd8d4a44d20f3c0070076003436786db068e157415b81e71b490d1e36786db03f60ade00381190baa069404f809903bb185c0ee41fb8d9e1b6c165403b800e003436786e90db617942b2803b03f64e2433693b727620d1c1d382b707560b3e7498f63211a4244167908e856f0fac0d18913065e257404a9321094a0adc54844a5a336470c1dcc6c114790d1e00386cf0db619b49d893b727121ba420085090eea0d1c2ea81a52722026415d4347800e100428487752b2a0cbc03c94dd291e0aee5db82af98ea555c2da82af0d0a0944a9341fb80761ba42f2856503f60e9c04a82bb22c60cb4190886d042e0cfe886871310a50aee04a82bb06410afe74f90ad1eda427416790a885770cfc15341fb807600342ae81fa8513127484741fb800e36940f383ab11dd079e1cb88ee8077001c00686cf0dd21b6c2b282bb0a1213049c4866d276e10cc9d8855f059606941d183a11bf61754144809905264ac4199834729ba103c1d585d10c660a8c31a800903f60e9c1c387b310ce21d437e8c4114dd00265db877518ea0ee49238bb30076109c2a182bf10162024243877703ce00242838eee8577001c36786db05760e9c04a855d059636941d08387221e0c8220ac5770aea299a19fc2b7152e1a9c51543218e12466c35f89e30aee299a15dc6cf0db617942b282cb07460e8495882bb01c2339432284150dfa216c89392bd05390aee003800d0bca1b6c37486cf05960e841d192b10aca157408c8da51baa06946a38099057614e4162c8251d550aee63a8321057615d42bb8cc1196617ac60e42bb8eea31d49238bb3058a0aec22d8e8886431dd46fa85571b760aee15d83b88597001c2ae92e085770aec15ecaff093a2bd215dc653084e18e49e4886310b61fdc87f8673233603dc12d86bf1196121a15bc86d0e26085c155d4fb0f0a1a9451142a994f629445378a85145a0c8425986bf235a1ab47d340958ca6197c536400d800e4ebc04a861f0c46189415b800d0db61ba436782ab033e0464a8095990c960af41548159059634a44a382ba859734a417a42ab800e188c30f82ab2a0100360038095056e4ebc36d86e90d9e0cfc2ae9357023254046d2807b00f2241c0af8397065e0b2c69b800c856f0adc991441598f2578c63642a790da1c4c37d8217842e2982100caeb15e62bd42f58ace83f70a9c4ee40958abe001c36d86e90d9e02540fd84c1033e4e249db9501033a4d5c08c95d3086601ec20a84a50ba208049588bcc882b001c20a41fb800e025436786e90db64ebc2f2856503320e9c2ae93570232574c0cf8da500fa01ec03c81fb12e2125433284f907d610ea277ca071406283c4758a1688774c845098a4d152216bc54941fba6ae01ec03e819f2a02067421d84a524b207ec4dd85d10825129615c8dfb0b8626ec2e886048877001c0cf9501082b0aac1548200817702ec50443a7800a29f21c4c2c910da1c4c130821724ea463c3538a22842f29ec10b8a9684c3295452c892914b902ee5308a5f0d02287a04ac0070db6025433694372b29025636d86cf067e025431593af017609840ee802b02ce34da130c0070db61b3c04a862b275e157408c95d3071236944838d470bf617fc33542178c7621c443687f70e2619c493a8d2081771b6c367833f012a18ac37493af074e17ec30085c3298e085c334849103ba0984933802b120e0e5c05d4217800e104c2ae8093023254041e48217005d0e9e36d86cf067e02543158389800e1b3c36d855d01264d5c08c95011b4a01ec483948b12224daa05dc1670019025600380bb012a453c29f437187a6017a1a7c00516190d36438886d0fc21c4c8cf8b2513d62bfc8d48aa883bb21440ee433f800e15745088da4859326748cd42c581c22bb45758aef15e62bd435f86a922690a9e4f089e513d627a48d589de853f19841c4423d8cae461a11dc6bf06e108b6333823a8447199c11e420d865225f20e9c17b115102a62b680a880a301441534197806e17e20bbc6c30ffd058620e872e82ab06b425241318ae6267a06ec41d1351016e5b087108087042c21d8948800f50442c380070afe504200ac10f02c5004e541857114d9001e34c80070c5a002e2c18562800f001c277941502ee001c27780150d36458ca1d800b059221a44e1400b937213ba003c0150016516409880dd0026001c01c859d0b421ba49ff8da902aa412c5db805b2862132c021872282632744005405b8a9e001c2cd8e191b4e38847118d4f0b4e11dc53440439b1205ec6f8400b8086005406e8013000e37c46f68d2700163562021c00707961a4c34c859b0c4216742d0868d0dd205841358bdb25b6) (ReplayFast.packedGroup 6 0x5384003886d0eb221c440e863b06521acc09385650aba06d434f80ab0d922aa459089cf16361aa42f39136828f06640938565028e4f2442d886521fe1d6ca708ad503c206c20a3c6bf0aca38249e440d38896247a054c0a9074e034c52f8a9714f249d4352885b21fe04be51f84bf230604a2069c007001202a41d385650ca6034c26086030d9619b41f58147059e0aa40cf812f0d661024ad483430b8212940af886d0e264a8c15b412f8ca604bc1d082ab10b643fc32984a529c22834519828914690aa600381470d96057415d865305510b3e0a386cb0982075c003865302ba0eac48882a9825e0aac42d90ff18821294a708a0d146904be51686ff1481034e00480a9074e159415489f9097a067c069812f059e0d041d18387259a2a32069d3af01a50aa605483a70552067c1c443878b261bcc1c343898aca0d0452085ab14a10e1e53d8a851482294435486bf09663664a704341a792216c87f919d29c226f2154c56502ba098443681970e260aa49e482bf950a29042ba91cc85530eac2ae8f8107810986329819da33a56c46d8419790de21b43d0871305562a1451692fb1481057e54986b7151904be1d082ce8153001c00482610982180c365866d015204bc3598bbd2b52149403b850306860d041958409033a075469993ff07fa35fc07186830d0a423484b8197208904be08e815902be01e49ab812f130223bc4a98128825f0e845998383057d02a600382610cda1b2c301850900121c6c05486b3177a56a429280770a060d040db812e815302a467280e10aca05641a7919f10ce1c640f0829d223e1a22054c00704c219b43658009015206dc15482bb8d6656a49d89280855302a40db82610cda1b2c260850900120474940914b0eea1a4403c869726ae0aa420088ef19ae20843378d17194e26cc15d42a996660aa215ac8f517650aa60f082a9202e1fbc47a42a983c23ce480f9019202a3f844b588a48153001c130866d0d96180c28480090e3602a43598bbd2b52149403b8503068204be0ea82c3056a1fb484740a98d96142438d8159055211b415a83a1074a0b2c4e786a1015204ba15ac2c30d0615e440888070a8642942da90af2ba619bc82e42a982b21b2c260811d2502452c34895a900f21a5c350935701522b2415e8adb06ea0ad2054c1592a2e02a2097cb0b15ea2b24097838684c315940cc826107120c342098ad9055215d4094860d19f50aa62ae84bd05523e041e083aa8827098418685650712066420984330aea04a45f58cfb19b61cd464d441387422ccc1c18129082510ce4c093572ba60e046ee4413897a0aa21c4c199069e0d6e5888b251612375c42d90ff15b212fc42f812884c300240cc835b04c215741c4841307820eac15788ee8827066425e8f8107a700140f0829d2606337a1c4c0070aca0e241e085d5075623bc0498907108a34521c4cf8107524f241c4886684c30d6c004826119ca001434495ef185909860cc856504c20b0c2ba83d317da493c66e43d38aea4f2442d84bd21fe34dca7093af11023042130cb33074a273c13083a987520f2632994e12b6230d21d4c87507131c640f0901721b2407a1adc00903320d3c32983890aba0d6c57a8adb239221c44368789221a0ea41e092bd15c90ea600392bd15ca0ca41ce93ef115e2aa410283a88783001c19493ef12250d6e0cc835a877353845678a9d075302ac4c6438986b62c2c57a8ac9025e0e1c7b38f651ede19bc22d8f492ba639021c3cb33074a273c58d83d31ee10d6e2b2832c81532af456788bb15a602a456b4349a792216c87f95c886635384568432d9bae216c87f865329c20d348cd42c39302574c1614261a7922f9442d92a521fe56cc6178bbf125a30440548c26842f15dc92f420195fe2c2c5648b13057a04bc2b88f8682bb27844f589ed10f22762004c007001251c42f285650cda080436d86cf0af60d4c8b9819900f20e9c9ab815d09f24bfc2ae819d1b4a271c1a4832b065a254416089bb080e0fac3a8833082bb02540ae80950bca21b410b871325460adc2fd919f04c10ade9e48a8a8403001c00494710cda1b6c367857b04020e9c15b80070db61b3c2bd8095064221b4886855d070e3692100c00700121b6c367857b28e219b410082b7856e001c367855d1221080600380090db61b3c1a980790af651c42ae91e726ae36941a48d471a6e0d3c8908200869b1afc56a403b869e08044ce803b069a467429c434796222b645928b09277e2b8a198d3211526363c4fd42c5a34a20ba15fc12905890abe9d789691a6d0aa66dd93af05890a9e2bb85751839079e5518571154102ee57b849d160100ee1a68706801b0c0c53c4009801a00ec37486cf001202ec33681e724520b3a0f3c5090eea0564200840906b6075489e82ba817700ec004819f001a02ec27c819907520b3a0aec5e52336470c35f8a810bf6141a05dc03b03320e9c004800d000e067c36786db0bca15942ae819d0232369405d832b137610cc0ae84128177001c08c80950bca02ec1c484cd066217f420683c082bb17ec28386bf03cd02ee27780bb057e0aa400986810c8a1eec50e4009800e00ec36786e90db600342f282af0a1213049c4866d276e0fac219815d0726346c0ce81d503ae0e8c1d08dfb255e25742618293066653748b08009074e0a9c99083b8855f))) (q (q (ReplayFast.packedGroup 6 0x13166dc851887bf28645038a1707be460c50244c388e2198a0f3c1e70aea15dc5ac400f81d611d400744b78a4e124433295ae892f0994a8c446b8aea3f22230c65308771afc8cd44338cf62282209ced1275e3942200c57f00110ff6288846108d5050e16381428013160c00443d38d8617221e4c60b14850f0639a8a4e850303fc8f34007800e0a021dcc00724e50ea600389c68713001c63e4387800e36921b1c00706c50d6e00393ee85bb001c16e4355800e4b82151c00705450d4e00393b2868f001c4df4343800e174a1a0c007135504b6003812c865b001c4224321800e21aa186c00725590a8600382a081bf001c06f4309800e23ca173c0070c81026e003809a85bf001c9db42db800e5652161c00712b50af600395588577001c27542b7800e244208cc00702310ad600383528557001c2db42a9800e0d0a152c00729090a76003916e8493001c2924227800e4ec210bc00727690806003935c83f7001c92b41b5800e45ca0d9c0070c6506c6003869e828f18e4ab7407da59e20fa01dd0692791008e32986591a15004e1f891f4801300242b794d50c061594004803b0ade008c1d394d5079601f40098a61150a294454b86bf233a21c43f087910fc629bc27c8491142e02fc1134013836206cc431885b0fc243fc0a3801282a336cc3814013812a1c248cd80130d7e05420a3c44b09f2123c33291c3028e2a420d8ca7914e6292432982a880fb15941d383cb00fa0254190887110da1f8438981b10366298453787e3152d06ce0cb87008363295c53c87e314c9054652c87e314cd008e004856f29aa180c01d83cb0aca0e9c0118a61150a2a5c5b8819f000e194c35f89eb0aea1c1c43887e10f221fdc3f18a6f0896124424780bf0c3e19943348a9313aa00c45fd830307fe2a3442a89ff0b8e054416f9076804715bc004803b074e5354301819f0706159401183410251008e0cb8565053a008a0cbc6390c8a297a011c56514ae28dc53c89e10c8a1b04a7081b10046065a0d8d2df0e0e1a944368c5d13e9057e5b9950882872cb468b407da9aa112c2ea92411b8900ee0af80090aca15bca6a860303320d3c01d81b1036a0e840a194d50796157c2ea83e100fa020420b93571b8a452c41085b51302184c0d985390a1a1d5c31c8b03158612dc3fc41b58baa550c1f341b1a9aa180c0cc834f068e0cb457a8aa90ca22b9201dc56f02be002401d855d000e008c0a194d50c0606642b2855f03620e4c1c88da5069e0d6c0da848f092219a49d792e5056906c60d0860303320d3c0d881b586b60cb410041b1891e124430f8669275e4b9449540238eba0e742ae81a107d2008c1e0403b8aba057c2b7800929aa180c0cc834f079600ec0da83a5036254042da8981097a184c2868aa3158653b456a41b5800e159419493ef06c208141ad81b515ea2aa456d824910e253820dacdd710c6216c3c490ff077100ee00394d50c0606640a189110d9253542b2855f26b601e46e2803a83670af459240bb81762c9a0d8cb09164a2b1c5888b5305b505163f980cc8287050c0a2802b056d057e00481b303c2057c00483830ade53546728603036204a467d902f205a409c35f850f0e0e21cc3b081c5017e11d42488cd083631574003800902be15bc67294d50c0606c40f081b7036a085c80e8391072e369416141b58abe0024a6a84911b8a4ebc06880fd075a0ad40fd88ee8363001c0db83cb28e2512c359832905561a7c6d286bb0d920f243df8871103a1fa40d88cdd16d633e43ae897f19e5057e004815f036715bca6a81b70abe17541f083e700fa02046e2914b23ce34dc1d195430741057e0db85650ade06d42b7800902be15949e4886510ce1d6c38c94d50c0607842b2855d036607840db84bd000e336415280a3204a0ed417d83091062202415d83931f02369415a42bb8c2640344b2900882bf001c0db80090aca13dca3894d50a56512c35982bb0556244435d815f036b06d4186415f836e4f24704815e859f112caa942bfab9619dc33e9326857706dc27b85d526b60ade04083e0836b06d456c42ab800e1a54aa283550ddd0a76352829d263628e214ec6a512c1057621584c4801315bc00441478a5a2932097cdc11d7d02a641789de8013051c0048a5f152e29e435283a7262e04ba004c147074e002405494710cda051c2b2815d033e0a745288a61070e194454689cf13fd0a76329829d10b643fca708a3914620aa635f84e082bb51c4336856502ba09844368713053a29845428a41057e15d40a783ab1faa3f2c22d935b0346125c72c429da9f64a8c3528a751072273c4fa428985123ba40de81bb1dad0a2695a902e828f051c1868147015251c4336856503322b640da8b2519f607842ba93de836b06d442d90ff224e12fc95e8128836b52ec8cf8c90828f02a4a38866d028e06641a783d30756057e1a7800507a60a740f08cdf029e0e447c84147815251c433681990012051c0af83ab0752194c3798adb16262c2c57286c129c20c8c259838d0c2221bc4268aa90d52273c58d415f801202a4a38866d2896051c0cc815f036a30d466e8c9d07921b0443887bf103a2dac4e7839d19e654ec48441b58ca61afc2ba870310e21fa40d8c57503c240746a58f9f205e0eb417382e9029e143c2938c170e82308a0afd4710cda066456d8b0b15ea) (ReplayFast.packedGroup 6 0x59e28192b9259e4e2a067c421019d02068e892b902ce0594491850109fe00ac04092ba8c033894ad945ff97262e545c8865307be2ac442d90ff23922e022f5c1a303e517a664985b59922325432985b517a64df442d90ff2392303a2e8c54d09dd16d66078c951922538443987610ba22bac2da8c8d14ae07849cc45b5992a16d462783290d6613aa2e8cc950b6a067c62745b599220cfc43694e1181d04ae1f594d5025621220abc16d2432055a2d7c4270856439a2b4c187088d02a64f489eb0152216c87f856913d916b62c084008b3f160c2c3857f09dd15a6a7089d8815327b44ee864524ea27842b486b30152274c41c92510aca27942aa87871b2214644ef92cf0cda27a44f19293060e12742b892d91a7d15a64ee864526f6275a054c9ed13ba49d44f086450ad2276c92886f913ca19dc33e92cd25961e1c2f289e9107602a22b4c6b313ba49d44f083290f0e12ec4ef81b10ad21b244f345698eba27941ce85690bce27a22b4c32913da470c494887113c6207426685ad040a24220a0d4f510ba12ec0d880a10039048e0da8140803b007409144f5803a167a277c01d09dd002600e8008880300742004043803a010a1f9c01d07e507b600e81ec89af0074a7b430f803a0c3a246c01d132108ce00e8232890b007445a4447803a2472204c01d11fd0e6600e86e4841b00741064359803a24e217cc01d088d0b0e00e840885230074a9e4275803a25b2113c01d0585087e00e895083e700744a64143803a252205bc01d0919021600e829080df00744a1406d803a4782035c01d127501a600e893680a70074421404f803a24d2026c01d22d500be00e802e80430074042401f91c63e4a00ec04d00a6007424884850042087c035806900da01bc0278199119a231c46f88e1003e46b425a886d0e2615bca7d86a51191013e10f802111ae12140cc401d809e0074010806900a6013403780b7116e0be489784ae816f013c01088df003e01ac036806900de238425788c30f0e232435288ed1179007e01085d0803b087c00f801d009e06941c883990042235c13a806900da01bc05b84af11861e1c4c58851057a089c31d895f1192234c18c81430ad607ca027c21f00d201bc0cf80cb11aa13042be9115095d008601083591b0a01a400e80b70f0e257c2c785ea8043087c02983591316361402692ab009e13d4295802100de16d44d089a712ce21443c3899b07c2261c2b4858f051216bc26b85e9134916d602983591b0a13d410f804f0aea25d43c389990ad216d42c28e1b21d214547eb45b589ea014c026804f0512376c285850d037a3b521acc4f500d601a400f801d00de02dc25785b506b216442f5856f027d16d6029804f09ea14ac0db85fe86b301ac034835889eb06dc035806903e213d400e8069016e01ac00f848503ea25d42ba85eb0aaa04fa27ac4f50b12361227ac1b70b6a007403480b700de12bc10f81b7009e0134242801f003a06941c1855512be1fac2f584f5025212744c245ff89ea26142b989a681bf037c8b145f9889612622f5c21f003e00740db81a5009a013c552812f1302069c1c8901c8ba706ec77145d1843e15b446145cd8ca634f22e4c6372af5170e0a78fc084eb01a40359554843f22ac13a821f10f601a403581f1003e0074026804f1b7606941c88d3684eb087c43d88b30aea15dc44e889311aa36142be9116843f170c44488a711665384436871326fa220c88688710fee194c31c8069003a363c48b887f2316227c13a864b259a087c2f280b7116219ca2e1c19f111516de7c08d368b6b01ac03481f08a93191c3dd83de80fb152435881fb00fa25ca294d38b250a13fc29486b509d1048e0918d2d034912d63c984b48b5f3b940de81bb1da50bfe17f89fc8b4f0c0c1ef45a581960f7a2d0c5e50a7d167e3598951036108c6362830324a608c48c8860f1c3916761478202882354442084387a6d60e1a27cc5770cbe031427c459b86461b046fe40cf88b6033a2bdc28909a6408478981b91f9515e629587db09721b3494643a9a02e2e647e1434b9f8e39440d68f288383078495e875f03810aee2dc834b07520aec45142a5822a0a940b1452386a24fea28ec1f929b90a96291851d0549157e21e8992823b04740e492b28243243c36c8669024102e60d6872d0171155e1df801a8aa3365c7e9454f872254ba2a0ccb119522bd46448ba10d7a1b521b8cb0106e22c7202fc05f1f0a13642a0453f8a9a56a2299d13d03f245fc11c4531808a03b401983da85af3edc6778fba8463197411882d68a5b3f9c77881b91f49149608884db0265144623b8814844f1e1c1a7407d844e01f494086908a0f535429985510a550aa634b86af0b82501c34882a91a3d140e113816689f312043f492ea89d71b2c16f44e18c7620ba267c5a5109907d664e8c9f09c2326a0a5c6c10de21a9c18f837509d613e494a92510df21bec303860923361bd4437887502961e6c3d0884d0e324cd419e83cd29ae447c12a81f5041e133c9a88d4889f31b04430885b10ce1e8487f871925ea12fc0dd911e89d70dd435394a10762181c9ea87b889c33044a70886d0e2613849be8bd489c313845768c1129c221b438986c109f2314452c87bf24a213ac5a844f98b563042277c0090b2113ae3ae8c9689c3067c0658a58899b1b2c35884b90361)) (q (ReplayFast.packedGroup 6 0xaa405f8a7525464b1cabd856505a229dc17c822d07bd02b600881e503da02a405681510aee04ac0b094e1146d0586221865510e21fa423e83eb0c0504ae0f28151015a00440b0817f035e2a4c05a819d13fe21c432588270256180a0d7c151026304c493a417f8c7605fc2b386a523561bdc544417f951a2a4caec819c82c3054405686cb015207940f685770886195427c83df0cce1e54431887124ea44ec5204151802203a60f680e903c902b605680a8827700440f284430caa07b409d40ad83ca01f4008844303da03a427c83df02a202b4542415183da079400880e9088619540a8813b90e221b43f487f70e2611f40a3927507d617943cb87a481d3195431d8a9b14fa1a948d59275058a159c78e8a8f10c6179450087e12a6a273a03ec5770ae62a1a008c56f002215540f2865500fa36442aa80e9150e4a4c25d861d2b420be40cf863114a60584195813b06b2043452186bb0d920ff495e8a9506ae1ec41f89505040505861d0940507f903a62aa87e709720b0c8bc407d802215540f2801701d21b2c03e40e981521ac454392930ae618740a092cf0d92290c4738a94802f15546c84011802215542b78400802307940f6801700222a148d6846310e22a4c3fb86c90f2a199c1db40ad888646b423184f910e2100c549401783ca15c42bb86250c1d00460f285550996110c32a81ed0c760ee435d86c9106e17340d7887110de1f843f487f70f4211f42408147009603a420f825d0ade364400883cb0e460584232817d011210cc0f2865503da118c1f78a3d06061bd41b78327064a005a008c63b03da07941dc86bb0b9a110c32a883710e21fa424087f7028e11f43f088750d9206bc2aa856f0c3a364409383cb08ca022412e80e903ca07b42198463147a02d418180ad00221cac0a7938306f2078c0bf44338bca2a042f381f7016a184453f43b98772183c25d82b70c1228921dcc5550d6246b443887f7028e1794377859f03f618740c583450771100e70883de880312ec36590fb06b212e20dac61d036a49e21dbd5ad07bd0b1631d82c524e90deeabe84e2861302d44fa42618afa14020f2c1e514dd013e02795a083cb0794538420b816a06740fb89f310da28849668713254629a20f6c49d03da29c20fbc13126f907b6690849d03cb04c493a8a65033a21c4436881d221a4df451080b513e612ec2b785551b220f2c0f28853148d07963ae82b714d21b2435186e114d504c642d871321fe04c20cec65329c2466c6d981e50ca653848cd8db3094a04c43898c41015215341618a1b26fa2902098d4e103ee53840ce81310152310451a41318ca6082c0ce8131107a1f94a7084a5146a180c51983eb08063d84ad6844308fe0bec1ef80bf045a088c17c81ed080106760ce820b8ca60982098c653041604c4130c43b0c2504c60ce94e10262538451a420ba9c207de329819f01523104ad88a3903cb28d40cec6531efa1292098c49d146502d605a886d033902d605a86bf0ca604c48cd419d8ca610ec05a4131833a1c4c9be8627026202d435f81e5060e194c43888750fee1c648cc83b1076a097c0bc87a71a89079618386532392545c26884e510e221bc33e825f06f20ed43c487f70f4255ac40b85f3233102d60ce8131016a189c1838653113622640f2919914721344272825f06f217cc1da41e5816a20ec87f8528833b02d4542819d026218920cec46110da44344208a50826302d432981310f6e43fc0ce4131860e02d40988a85076a077c3298db304c213f44388a730fee15548cc849b09dd04c635f81e529da04c427e830882630794a768a2d0d66194cad8886d221a48fc52886270bca0c1c1d883730b3e04c454685e715261b2437782b70a6a12c445041e58c4e290432995b110da1c4c43888270f1218f418386bf0aea1734214937d24a20ed41d8881703c6079412f837b0f521fcc10591dc8263194cad8886f0ffa15d435f86270bca0c1c0fb83b7096613f4520814f0a360fac96c83b118fe194cad8886f0ffa2a4c09895e0876f18f418386bf0aea17341848a7b0f0e348a184c6532b6221c43c486270c7a0c1c35f85750b9a10a489a83b50762205c33d867d03c6079412f8309110e45ea184d5b110de1e8435f88a12ad61c8a0fbc6bf0c7a194c29a855503ee29ec51b8433226907dead8886f0ffa15d435f918909660fac45092d9147a07dc52040b5860e189c2f280b50bce470c43a87190ca621c43fb919909360c2454686af0a7e0dcc1db81df0ba10c2605a91c310ea1c6431385e50c7a0c1c8e283b10d420dcc29f40b5816a189c2f283070ca60c2427283b50762077c1b985d10a7e126c3508f1c89cb194c3dc87b70e2643fcb019294861329bc9768a92816b18b40548c4110da443405a863d0e2615dc31385e50ca60c2436094ed09ca14fc35086b327ae28b2184ca4122264c9450d8a3706520c2205ac0b5108228c2316c19f016a28c43288a32816b1b2c31385e50ca64724436910d247e02d42a684e50ddd189e31e83070ce620ec87f94e1107a1c4c47e8677252a2902312c19f015117ce07a85f2826b13540d681348c27184c5434621899200ba309c60f150518464fb92cd1449183e52585ab147118360d1820c8c17068c01746098a524f8c4364529a9c228e20a8c65302a112e625c8579280a14a2280c5850011) (q (ReplayFast.packedGroup 6 0x1a62c58d86803300046f79387000237bc00c89c91aad00660db80691bce00546df80f3000237bc0c3806100da07ac3b287ad0eaa031c2658df70032058c015894e8033061c2cb85950a1205b41fb83fb1bf2019423d80911a8636bc1338018818f01840db81eb0eca1eb40c385970b2a45d4087816303aa14246fb8d4308f60fea034c0151b7e03cc0008def030e4d84290890122ce043c08a8165099637cc6ab81b72925000621a80151b7e04746c38069026e00048a58185018d016e2cb8595083a016a09bc0350066355c6928181020a0082000c0011bf210ac00a8dbf04ba06dc034811d1b0e03cc21a806102e2379c1df81370a12056c010810501fe34946a183131012026a09bc06127fa006c6ab8d4300da01141ed4001823a361c00a8dbf026e00046d7812d1bce05bc0b8825b04aa373c6d0818503f22434324834106a505be2ca8035006e206c0b78d571b42175c01682bb26d905c602580f300c2165c2ca87110f5a0fdc2858df682df00dc0b8412d877e12242d8812c8003093c0004137836e00546df811d1b0e03cc0308065083a379c1df84890b6204b46d780910efa1d543b9876503d60ebc03681591b9e07b46ab412da9ba17640fe9129036502462cc8595012101a600a8dbf023a361c034812d1bf209cc0634091846a0b4c048412d849610ac0008daf04ca031e1d78dce800306dc0798061000202466a181db1bbd000602485990b2a0b4c11a87550efe1c4439b8001018d01a603f914a802b005421a80911b9e01a46c3818312aa01bc12582691bf236840968def02f220ac3b9817b1aae272c6ef412d830604b4155816280d301a409b8c991bdd04de00a80911b9e01a49fe8d5700da077c09b8df309aa042c6fb889508da074440781791bf2073c0b741d180c21db443e8d4303aa12f20e7cd571b9e16642c9841d1bce37449bb8da082df01842cb85950a8a200c40387ad0ed20fd443e8de70aae350a09bc535001101a600a80911b9e04b40348dee825b061c2b4806f049609a46fc812d1b41024613782a880d3005421a816f0a1201a404d842b1bf201bc0ad8090813701842a140919aae024400a80610b32164c032841d1bce0efc2448df70b6237446d0817b066e1dcc09b8767099621f46e3809b1a8501a629a8015086a05bc6ab85091016200c3bb880f0f5a05e46fc806900ca10740e740699aae02440ef85970b2a01a41fb805d039f379c0bd83bf02e34dc46d0416f8a12042c030818109ae01bc0108dcf1bf2092c1348da1025a37bc0a2c42b028a05e2048c015021610d40368d570302135ca38806f1b9e132c2798df91bde05e427d935880db069c9348d2480d337bc6c381d3036e452c03f8ddf1bee517c0de8d42807f0d0c6d7401580d213bc0348d87007e373c6f58187086e00546fc8271144e01b46a181031a4a024410081628123165c28485211bee379c5f193ad041100560c380f500c216642cb825f085202446d082690042265c0818d431a4a0114019939d011205bc00a870c8123097c01b816f193101a601f8dcf012237bc21b840900d205c46fc87fb04d2368409692b903a2377a096c0370b2a164c0b6816f0fa21f5a048c107030600fc6e78deb00c216642ca8427025a30c40108daf049609c413480491bf236840bc80371052204c40780670eaa223c07582351a4a350c1668091039e0362096c597087210b46fc8de702f220a43d694331bed00fe1378249007e10dc1528d87025a377a152c1df09dd09266f580610b32165c071810701fa040c6c38d431a4a01140448033054a37bc2138249064a1c446ab870d034e043c4198530854b06141688d5709e60a92192c0650206349407e8d430112041c6c380e31bd609246ab82d18a2237da124c5970b2a4b3c9fe81b70a120b4435983450492379c1fb93ad29590b460db87df02b2132c4d642a9886a042c01f4263884605ca0bdc5990b260cdc10841798b2a164c12f842b0be905ce2cb859309b20f620b8c26300d105be2908de7009601840b6841f07a905b62cb85950a1214846f3841f07ed018e12782531b7e10246fc406180c2361c0b68d6d02e6355c08a81791b9e05ec6f7806302d2165c2ca859327fa0a949b08509099613cc6f394a31bc5018603180610b2e164c08e8d6d02d605bc6ab8dcf0bc20aa426587790f6a05c2162c5950b2617d20b8c17107b237bc2798de283db16642c981ec855316642c9959103db20b419982111b4107967bc8f29037e3b120f1d0951f6606fc78041af9ec606a4802417f82fe06bc0dd81bd082506be6dd93af1d5505fe80e8f931cc206fc9d78ee282c342140df8efc82a3573c846413b83460072095c5e50b9503a66e6886c815b08641194011802203a40ce812b015a07940f6887110da1f84413910d0e2649d409d86cb098205442b290fb033e18c4314835914a2180c3368bc5070a07540e481d707be174417a842f2b85054626086cb0c76177481c8a8d079615349c482a907d617942fd8849152504ee436871310e21fdc3f4812b015a0794221865503da18ec33892750bca2a142b8846308fa2a4c1f586c925320f7c0cf8a410b362942095c0ad002207940f68a7b033a21c43fb812b14e615c409d83b6825718ec32a88710fee19d417d81470bca21b438987e90de6110c36584c10a9a180c1f594d508fe) (ReplayFast.packedGroup 6 0x19e0008d6d0222003c6c38d43037237ac07a80391bc601846a294930eca132c3d687492882142404d80671bcd026e20d80f280cf04949494015800637bc01c87451bc5003e00780031bde00e46f1806709da37cc26580011ada00546ab8111032210dc6f5804700c216642ca80f1035a02e40998d430e7a03ec487875500420b34125823528f236bc21489c51bf1019e01c8de3000235b40338df70a2a0062033c0011ada00e46f180031bde00546ab8deb00ce0064037c5970b2a090a033c0391bc6000c6f78437000235b46fb81bf0242350a00ac4f30bc1000e6f580391bc600046b6806f1b0e000c033809b022205346ab835f002a37ca04dc003000235b404d8d43037e37da04dcdeb00de361c09b80610136355c9d78d250db211b448780670072378c0008d6d008e029426594d5059d029607884270b32165c29e94990e860294401409b8072378c04d835f1be5026e03380158312109c03085e12b22132c19980150a79019e019800fa7263492001c06f1b0e37ac01c8de30136355c1af806f1b0e37ac04d8d570312109c0008d6d00c237cc00780030bc256442658333022a005621380391bc600046b6804700c2200c40288090f5a1ca43ea805d1bce10b400a80b716723494071810701f611748ee8dbf1a8612a418280b0802b202c3bb880d000235b402380610b32164c1258067042203dc6d082691b7d003e6f5806f1b0e026c6ab8189084e00e46f180011ada003c6a180fb026e01d4a26874f09961f4c02e8de703362ce2007cdeb00de361c04d8d570312109c01c8de3000235b400a8103006e00cc6d08d25020204dc03a944d0e9e132c007821b085a379a09bc001018e35b2081c0eb0072378c0008d6d008e01842cc85970e1e03fc3a5846d08ea054c6f385092525026e04d8df681ff16642cb8206802b021c0448014813700046b68111084e25ba037c1df0a6a13ba02ec5970b2a143c1fb40398b2e164c02e80391bde108c13183d707b2355c26584d31be601bc6f5845b1a4a332c004406f807237bc2c9859700ba108c1ec84d300cb14046f940498002018c6b64039809201946ab805d007200046b6804700c2165c2ca8593178e136c6f9806f1b9e16046c380f50dce37e412f811e80df165c2c9805d00ca355c5e384db1be601bc2c08d8680df056c07a81930b2e164c02e842107ae116c6928039000235b402380610b2a179408f824b04a6097412c8daf1b7e368408184e70a6501963738df90b26165c02e842507b2132c6894063837637da02ec039000235b43e587c30f6a1e0c399874700c6361c02e841700ca108c2108425083237bc6f58df91bce01bc6df809b1aae02f407f81051a8634940dc8915269a0b34169846d048e36ba04dc749000235b402385990b2e044404d870d036e06e404380db1a8502f60008d6d0b3216540c683991326373c11b8dae813700046b6806d28ce23ec1ba86ed1b9d01be02e84251bf210846f584231bde018c6c387b50e8e00046b6806100de06346ab806d0a4a15f46f9405d80c6361c3e5877700ba038c05e405d80721ed404d8def000235b4023806100ce01740b28dbe80bb00046b6804700c21ed401c80670496026c6f7805d1aae06343e284471bd604dc6a18997087e37e45dd82591b5e368417190f0826f026c6f7805d1aae06340318d870f8e1cac3e187ad007203cc6f381370206349404494d3268a06ac6f940f38b2e16540b7405d80721ed404d8def0f861eb40008d6d008e01842cc85970b2a0444386805d00ce05b40b28d431b7e0224692810301e6373c02181431bd610c46f3816f88ea0fd2079c25704a236846d789c11bbd01760318d870f6a1d1c3e58777000235b402e80f301da03d46df8d251bd601b402188fb1b9e0ccc0bd82211b4105b60008d6d008e018403381651b7e329c6ef416584b609746e7815b8dda37e204dc0631b0e1ed43a380011ada14d40ad8d570222136404d8d4882b716540008d6d0f861eb40b28de700721ed40318d870f96203c3bb804700c2056c03c818b1b9e05e46fc80bd00ce095c128825b1b4236bc6df81f90bb20b846ef41658a1e0ef205ec5990b26017407980ed1b7e349405e94c70526083c6d0415b8f8a20149ad84cb000235b403081158a7a031e2868df680c71f2c3c18115018e132c0318def09b217846ab40638f961e0c08a87c70e561ed43e18039000235b402380610b32165c2c58deb02b6038c08380fb0202019c6df8d431a4a018c12d8255294a02246d78dcf1b420a4c38685230222355a0adc58b1bd606443e58783022a1f0c3d68039000235b409b8de7062e37da09bc7b50f9600046b6804700c216542c9843109ce092c03380eb01ee350c6df8a270fa237e208ac0011ada16542118421084a10646f78deb1bf2379c0c881090abe0fcc202810f9b5e373c1268da0818f031c2c68dee818f37dc3e28805000235b4030850d0a7900060638000813701b427740498b1237aa000c001270e37ba000d2cf1aae00046f18061084613640b987c5100a14f428484bc802b537c6924001818e4b3c6ab8035002a36fc0008deb01ee018408e9283270e12f46c38dcf1bde142412d84270136202c4048777101e14bc8ee817b02f2379c0248da11bf214746d740c783ae377a048c7ad1006150a00cd4d51bcd00060008def0032))))) (q (q (q (ReplayFast.packedGroup 6 0x1065f280750136562c6da9517185100061608a0b197a000c662859f01ca020c1b281df040a0e0c2b194f521f603b4ac884b10d2a128414a82132a22179496b8041017e03cc04380f90de22f9403a8001074e031c6d9879c81f3167c67280f70252116465640f781ee03e436b8459182d03ce2cf809b01fe339407b86bf233a21cc3b080f301522c2c4788ada81e703cc0e140ffab164dfc6da8c2881cb0d9407f826d2b22039207fc4a12b224ada07cc0f301ef33fc66e8c3511e22a12079c5751896207c1ba814f1e4903765f68bfd0aea2b2204dcad90252026c4bd8ce88137562c5f88d0702962c6203bc5710ae6026a001c58f01e6000c66284a10012158a001c2c114163cfc1ad80f900120b0450582871e7e211c0018b97197a03cc1cd807701ee1b7c3698205198a0d94492838100ce0f3ca9b802d095e499c1f1849909fe07641d380c7015203747dd814f150607dc54240f79e7e0a1c1cd80770cd903ce0cf8a0b058209b421e86050d9203cc07b80f9842a03b207bca0b058209b421e82870c0a1b24079869d073632f41b289251aba0e7c11683ac81e709b415b838681db068c0f9855d29e9039e75f8ab71d7a06ec09740e58dce301c27f40dd80ce02a404c856506e643ec2b185912b421a5406d85e3017a031c11d831f029e0e9c1b680cd8aea489425f40c79476290451b95f9146502f6ac18a7281733e2486d89631d7102c69fb94f5005d02960b08fac81372c341b88af680a74f0c02940919c9e3a5c2878e9a8113424426a8f62810f34c405440758ada15ac2f4406f85da525a036c5e711f901a63218d8a80cf28b40338a2f14561e1c5118131143d019e50f80111455019633681c90ba1018e5308011152d01861ef85a705fd0176365850680b706bc8494059878a2e5a02bc6c106d501561ce820c809b10742d74049a5d20902023c2a11b91010e3478346807f042c1904039a176430c7e38f77216e136406e402b9d5638c40df8e50804f151c2bc4021a0a23f1c1b4908280330e040f84015a22e15e2007c4cd07c1000e1a8928a800300646f78137000235b40078d570222005400180470b32165c01380750e961c3c010808726763492013c027003237bc09b800f1aae000c0008d6d00c201246c385851bee37cc0df84d51a86013404c80db1bcd008600c8def000235b40078d5700061cfc0104027803237bc09b80011ada003c6ab8111002a000c02385990b2e06dc03a874b0e7e1c3c043933b1a4a008609a80648033003c6ab80030b1a361c03680191a4a03b401380211bce00046b6806103d637dc3b28515109d009e001804900d1008601c8de3003234940018df70cfe00046b6800f1aae044400a8003008e11b42458d4301ca02240df80fe8033008401c8de3003213b46f984cb0006003c6ab80011ada162c6c38df70a2a0eec6f380e70cfe122c6a140218032132c0078d57000600046b6858b1b0e012403689cc803300e46f18003129e009c99d8002801f00e46f18003086a16642c98019031a13cc01f80431a4a0414007894f07d200846d0802b2956548414992cd041e4d4c05e4043808600e46f1801909e601546fc841f1bce52c417340558dce0062021c03f003200540008d6d008e018402a8755008636fc077871f101e015c3738df880af00fc16240438032063401c8de3000610d40008d6d0b2a010c0858447186209a40874055807e006400a80011ada011c03085950b2620a438880ed01de361c6df84090bea37e201fc0391bc60064279818d0006092c2238dbf04b6097412a8dcf1bf236842dc88848033000c01c8de3000235b40308def026e015469280191be643ac6f3841d0122017200cc0570032368402c80570032368401f80391bc600046b685990b2a373c02d8df926e616e401683c3077e34d44868de70362107402e86490fae36bc3c1823680b704dc0308144807f00e46f180591b9e097c12d82511bf200fc6df405986a250b200cc0391bc6000c21a801904aa095c6df8dcf0216135a00cc13700c200646fc842b028a373c06680150072378c0018435000235b4023806123ba20c407184d71b7d006602b80191b9e01642f08d8680b304dc00a80030072378c0008d6d008e018402480ed0356016c0ab8de706d204b46d7401980ae04dc00a80391bc6000c21a80011ada011c030839901c6016c00c4057826e00e46f18061099613dc6f980551a4a015c6c3804901da06ac0f58769100e14ea02bc4cb0072378c02a8d25026e000c21a80011ada01842cc85950b2604240c4959100420ccc12580571b4208443b887790eaa203429e842b1bf20fcc4e28dcf049a36ba02bc24b026e00540008d6d008e018413682691bf236fc077868680ab49a4001404d883a502c02e4015800600e46f180011ada00d401b803300ae016402a8d571b4234944d78d870092003c6f780150996031c3de40158072378c00180351aae00dc6d080331a4a003c0828595103610d448d83e9009a3812007c105086a0634279891b0041000e6f5800f1b0e03d401c8de3000235b40308597000634940318df7002a355c08881a722ea07ac26587650f5a03e400c4063800235b400780631b0d000e9d7800f1b0e00046b68d43037200546ab80031be606a40334003800637bc6f580391bc600046b684ed29aa379c03785151bed) (ReplayFast.packedGroup 6 0x4144f7856d16690416082809b166d041659f850916762cf40828a9d0aea0d22082c19913dd03d652a801114d903b6594814f189503260c282da81870cac1b1408f85fa2de2038ca83025a2a1a036d0bd00e23c2423d90b880971af40364031859a167c02580c305260c5401883070c7a194c0648c4329c21b0443888fd0fee02d48cc87bf011d032606186530d92032407686650f1e21c48e4827b233903b60618593060e18f432986f3184653b4a7086c1071a13445f0887110de23f414f8c6106ce0adc3c484b1099e0a62064c3070c7a032461194ed0d8213445f088fd06e61acc2d040c9a38204ac976408f8be209dc32986f30f224b1cae380eb011e032439b873b0f821fd4aae844508aa114c1fa907509d241ca061c2770b2618f432986f301862fdc41e883b106a43fc3c595c908f2571a061c2770b2618f432986f3018621c4ae4846f08ee20d43c683fe818709dc3c895d708e2571a057c63d060e1b0447e865329c221c43fb9199085221d438c886f0f421e24a7695170116205c26883b50cfa09f413c837906ee03d4ab5871d0e521dcc05781048097194c05a80c3026a236c8cc80ed08520c1c31e94ed29c21344438887506f20ddc3c488270e32205c14d8297076a09e40f482110ef21dcc4098bbb0e3a353402592c88187030c09ac6530285030e18380c30ca60ed409b87b68187194c8cc849b0146030c05a859f060e0a4c0ef8d19043a045c87c813f0aaa13ba061c0c305260e92061c6b3026a0c1c31e80c309a21b041b988fd016a17943df853f1636066405a4135826a03b4045c3070c7a194c379897909a25384360837910e221bc436887527a61e243fb87a10e261c6433c867d102e542c8cc93c9076a55ac07887af011606ac205938c826b0a4c1d181350292067c58d414985260e8c1d28333026a02d413c819f11a2233c0768145860e194c4bc84d129c20ddc1bc887110da21d43c487f70e261c648cc93c9076a10a40f481ab0e3a315414b4135816a04d43df4143907604de87f91c901d904d636080ec826748fc88784be81f303e47fd412f94f200442f4412d816a27da08ac011022904961848a788243026c0fa411d8136184a08aca63016a27c2084c3070ca621c443a87f70e32466446d83b5076210a407a825f23bd041610882968143298c2ba81f4813704242c185890b1e445ca7a80a101360412087ca37029629ea04dc1090b1e162407280650982067c365835907a2056404d8a5f14f20f0454b41098cda04742e841079ae64ebc92a40a189824d5429587c909dd019633680650b3e0412032c065222e067c05080111466298c2d58a448143019487d80a129ea0564359821f09d501961308064820b445c08e9387111a452a006c00d07bd040e25e819481ff0ca44ab40f99dfa06e47d64061972e02a418a8061117d03de315861f15f20b1a079c23f005d037e36886eb01bd03be0088a988067097401980ef02ba2452076cc3b187e030e0768653147630f444b82bf180a0ca407986a51852133406140ed978203b4436871326fa30f2076ca3b02b22b5c32980ec81e703dc079885a81ef22e460940c3985e1afc329892f126630f444b8a3b03322b5c2ba95b310e221bc43687e90ffa1c4c2a98c290f0e12ec60f82b72bee19ec3648c3907e224a42f785ed0a2e146c0a48723093e030c24140f38ca643fc0768ad70ca6470c8cd8c390d7e30bc2a682c302b228ea076cc41238656c460f8c391efa30ba072c00921f5036e04c80db0a55038e146951881c34b3c9424019831e006205bc2232b5d026e0ac806680e311dc2398f0680bf11b420784b4804356442c6815903e2042407d80e32a22147c05b80192a2a00842c381590fe20eac1d682cd01c21dec6e9809b00be05d408e825b0e16039407680711ed206b474d4071884e01c2076ce99035a3d9a038c4870e4614241fe84cb00e236d2072d0ab1e063a74853842708ee21da070c28d058232f4505926e80bf017c82f402182b2544428f80b70042161c599844e8043161c2c6815903e2042407d95110a3e02dc00c951503be0e841d2838329ea2ccc1c9811d0f02187433681290bd6008442b8617081a037425a80d724c24f2442d90ff0662538415340dd80ea020c67240218f02056414283e5004234c403a8ce501ee0372010c02106022e2c5c28aaf0c022e2204dd0b11eda06b474f407b8c3e367200cc159003101de86281bf1e15017e73b81ad1e91010603d84968077063c3e74003a72600061608a0b197a331400081a10346067c102859f0dba1b9c368858d0b1215342aa855929ea522402a8b9706ca019c05483a70236031c247814b00c50006020828714160b040008f3f073607342cf882d2a2253d41f184ff06b60cb437486d30006331465e83f901f612540ef82c70c6a0e0c0d180ed21f647ec02a81f90bc6557c02f812900761e4c03b808305b100ee06b926117ca020c37b820b15f600ec5d14083a4c2021c03a841480bf13fc22c80e10bd207d42a086bf0d4a017c96f807514a9010600184ee8003000c020800109dd010616093f71f1a01049544001839a0002020c92504da1a42000c59f198a0004489885d0bc100062cf82c1197a282c072944f0582282c65e859f01ca000434480830006081466283830ac643ec03384a10bca01045ec80dd08b1)) (q (ReplayFast.packedGroup 6 0x46b40904039800e1bba01bc31f21a500ce0e68f8c805703b467f40198aaa1872006c1bf0ba5001e006837d06fe1bac00c8009000e164436f86d3006a123404d81990065006e31084f4800f003400d80070dd61b7c3698019001200d41be837f09de123415a809b005600ce1d380951b66018c019812e805700ac1d5926924a900ae1ce92690001006e37586df0da6003400c8009006a0df41bf8037091a0ad400d94a900b200aa00dc09b003500de375801909dd00ce0cb861a805700241d583a324aa424c1d380890249001e375800d00320df4003950d09dd006e031812f074e045404a8db30d4a41bc4fe40078dd6003400c837d000e0c6408584ee800f1bac006801900120dfc187802b05f25824006837f0dd24b3437586df0da600640048035000e0ba47c68032800f00ac006837f061e0c4437492cd05f61bac36f86d30032002401a809b29ea164424d8905000e17ac00d403583f60d1428c4033853a175401983e7010e04ba019c05b05664952003c6df0da6003404d80070dd60064004837f112a24146c8829d007e00cc4ce80350dc604bc04387d9194e15ea01ac0370a724984041857700b2194c3828c1a80670b641d380d70ae61b8a015c00d06fe1b4c1be802d004a4e94a7884f503f60b942b082a30185006e1a792dd059221c43fb801b15c62b6458c89171649006e818867480330064369800d0ac20d6200cc0330032161c36f86d3001a0dfc1be93a503f600b400d82db0dd61ba48a884e32a22085c07d81011af63e341f0803b00560e9c04381248057021c0f2802b0bd206b401e40338032161c36f86d3001a0dfc1be93a505be07ec0148025005a006c0ef83730756015414791510182138ca88821701f60eb4069822d072224240ff820504320bcc3278033006a4404164403581ae339403a805e806702a41d380710ea6031a00cc587006600341bf86df00360b6c1be86d30dd61ba4ad394f50ac604649d493130bd61a740d283ab0746027c49f93c503c60062019c01b001a0dfc36986df0dd61ba4966858f2b4253d42b1821722a20304a8893a90bd6224408080f70a4e0eac8fd808700da17a40978cb700ea00f200dc00d06fa0dfc36986df0b0e53d417c802500524e940fd82df039a067c0e585e100360e8c58b805305de152c2d2401b8b0e0be4369800d06fe0df49d281fb29e208ac37492cd0bc2067c0e686df05be53d401284f50dd60dcc1758199074e021c51b8057149100662a58fb31e023a4c848909700664152006c00d033e024a006c09300320e44049804100321b4c36f86eb074a025c16583550ac21464a7a84c127ba0e048a8800d250e4ebc8f38dad07ce13bc00d8039006a04ac02880b88073041c01c4035806a3de402c8051817a15d41d3403589aa0164033810f14f9003600c8093070245441c983950da61b7c1138061079e0d5426093dd059653d404b86eb0a32158408c83a500821ba41448b2b001a13bc01a91fb24ce046c028954a806b44bcabe400d88560e048a8812d01ce13540308169074a00349038203055a0ae46b8844d165e097422b8014801b171421584d5006a0e048a88d8d1ae2097400685450352202c4048bf3101e477418585f681270e8400c408d9ce2171c73e4041803201041d04087810e023485b84d51ee1023626c84d31eed021e3cc90c280c31f3ca66820280831b7c06480190da61b7c37586e9012e0b2c1c885190077021c8618f77218e3f1c862842b0a1a1eaa00cc6d30dbe1bac2cf81b50b3e00ec36986df0dd6048ca7a806100320102030c6d30dbe04642cf803b29ea048c03081591a8101862cf86eb00830e9c1e783e11b6a292453c85ab146d00ee2cf86df0da604640d180b1033e4a0c020803b079e1b7c375882d0a321b4c08c81a30dd20e5c1ad82df098e158401781f902360184277808d29522e5c1fe8070811b13bc00093af129e34dc1fe8db5160501861c0826b1b1a0c6c15882dc80831b4c36f83810b3e04640208061072e26cc046835a80c3068c05840418b3e45540cf838122a24a0c36986df0232068c3748061051a4d5c5cb80a901264fdc93b80e3008200bc882893f0f2e101c8f34093872e0d6c04682ed1a6d01860cf915125064a1c9ab800100c1023634e84c9098e068c2ce802e80fb10a4215808c806f105403e8a70802b3f1c0db8037012600543c38d5310ba3b443188629272639441a581892b22045c7d995150a6e0d5c7d482f51f1a1ae46ba874d08ba3f0a00ac093006e3f242c6801500fa1e1c20a8a70812700dc7e481b71f2606f4768809324ca5682049c17f1f8e3e4c0d58fc9006e3f0c2c8845d0a8e0282022c787050215542c840379f8e00dc02280a4806f3f1c7e481b71e5200dc0bf8f9329ea06f47688093050212ac4b183e11f7d024e7e3859112c63e847df40379e523f1c06d81b701d6163c7e1834b0202024c7d99151228e00da06dcfc90b1a3f1426a8a7d0aea026c53940a58bc23f1c7e481b71f26344c0de8ed10b220e9c06d8575017901162f08044806f3e8c01b80a481d7178479494f51f8e1b649d7846d1ca2163c7e181551f7e54441f0404582fe06ac7c9403784ae00dc76880eb1f9211dc0de8f93008a16342cf8fc51f8e05f4213952908ba4e4c015413584be094c296412d8a9e3dd2095c469035206ac7234105967a) (ReplayFast.packedGroup 6 0x2bc15b8a970d9207840118752815f33ec2ba80ae817333ec5fc80cd25f500fe6688d1125a621bc3fe86f319f6053c2b986c70d9200fc67480b90a360fac96c8d05066a2fe419481fa8173334468892d310de1e8467d84b1056e4bec5fc403f8d9233ec0a78cd10ae606dc36384cb096600fc28d83eb0172178a01fcb2519f633442b98ce909662b640a786c7045602ec685803f1a0a3444969865f10de22843d0853506de0dcc702403f99f633a466886a90b262c9456c814f096615cc11580bb1a161b1c01f91e90f3e212c3798d1081770fc432d8176807f2b6418f8bf90d660c7467485a304562c9467d8cd10ae612cc0a786c7017200fc1f585db22d2146c0d88801078e1e8c3b7861506dd00fe6888ad9063e2fe4359831d164a33ec668857319d212cc0a7865f114214d436482390362140c2fe88910b3e00fa05ccb250ae62b640a786c71772344438380c510e61d840e340b1964a2b641c18cfb029e34442ba84bd07563f22057cc8103822a5a052c54d01c90286040803a813f329c0004097a22a021a045c26d1bc1021e29c808a80834f9404a40278d6211b42a39285259e009a01ec095002e2bd45948b130d62155424e91ad08c621c459087f70d9201042704035a35a021a00bc03515ee02a405d80950ade15b431c93c910c61f8481c83cb002d00d604b8095235a21c43f084f1015215bc25d91ad10da1c4c265937d013e2afc359803d12522bc42aa86c91b2200d415b80391c0a17545c6403da35a21b4389937d0996027c55f88c10bca028457792cd153e00f456740a181d246b204fd1ad10da1c4c43887f70fd21f842b88639093a118c3a08f6109c215b41f683ef04ba40e495183d9293e17d204bcb15012a025cabe80a903ea15b42b784bb093a18e437e88630fc240e41e5855505ed025e04a81f5093a18e4054856d012e20f43ee8713207244943c292a307962a8c56192b1161d025e0fa80952b4211442b784bb093a051c7b085e505f6025cad68ab4812f02a404a81f5093a18e404b8ac30d6615b422186fd214e218c3f0903908ce44941e580a3154635442824097812a1274054856d0c5218c431184430c720ccc9be90a710c61f8481c8467224a0f2c0518aa324222e6c1b28b3323d502565808afd01522bfc198886d0e26567c574407780ee3f1a01fcfd9007e3f6a049c1bb2035022e5938cfd0ae6334a044d27115e9021ea708ad48107014c500808181360662029c08300e202040f080528107021c038808103c227d2040c0710102026c0438083097627d45af950310da1c4cacf85b4810701c4040809b0112021c2cf911503ce020c3b1809301162d7a049c6af0281022604d808881171b5c082408980e2020436481050dae27dc5b391c310da1c4cacf81f481032de4038808716c6026c5b6878716ba15cc2b780890d161554364929d16ea45e4082808111cd0226038808716c61e1c5ae8b5701362db42b9849d08862db43c38b5d0ade1ac42aa929d00720f2c94985e50c7e0f4c3b192d916e9021e04394bb0d4a57dc4fe4087800a216c87f80712a06026c5b4885b21fe538408240838d464944490885b16d243fca81407d90ce21d48884071820a02a45558aa729c221b4389959f153d01b604d8065833e016a030c1590075017e070897280b7032c01d405393fa27c43c38010807701442cf8a9700c600ec02991170c25014e0288a9b033a21c43fb8b7117f60f7c3348a61103a02d44ff80530f0e553453d9271151900ee028806315362a5c0ce886f0f4221c43c880b513fe00ec2cf85e5222e184c02992cd151a179c54986c90cca177c115823d07be08fc52092c300b5014e01d80511536019c498878714f50146028803b00a6019c0fb8959147d014e029805f007601840328a8b0b764b3454885e512520472032c917147d0186029846d033a21b438982d5025e0674436871324a2014c236801100be296c2dd92b1259a29748bc85e512521f9c30940538076014c0308a3f033a0cfc43640618076017c02980f50646460c36089170d4a4cfc1ef82830f0e018453a4053807629c454c80650f0e014c30940618c960af202fc03b00c20e2c436805f00a202d48e18a9080bf167c030805f00760be40288d8f0a92025411f838913461932030c3a300be28042cf89fd033a07dc436806705f2001c389832b06ba494410c876280bf00ec054805f1402026c30985752215017e01d80a9071621b402895030239016e17c80a88077016c01d8a4e80b7294c5278a51148a1e1c0988a488077004401d405795b22c94584885f16210136456807d009a43ca029ca9b14fa1a9425983c880a30e9c3c380ef14c501062f2803880772ffc01d8a44807f134c7e5403b98b6316462b803f18a61a8c01d878700ea4a9201fcc5b18b200fc5e486a72a2e315a01fcc59008216ec5a083330b46316c4a08945007d010601d8c5b0d8231645268041259a179462b8639136a1c5c47e85ff04560bec33482832abe4cc4178404198b60ccc2d18941128a31645a0803f98ae00f6057808b04f2051201dca4518ae313401e885b21fe00ea01ecc4d18b218e401e8a4d0aa64f2437c85e90aca1a8404d828b03ea032c04083f115be0eac2e1403d989a315c62c8639148a00ec436871326fa154c5e485e90d66494462985fb0d92155401c403b98b6))) (q (q (ReplayFast.packedGroup 6 0x1b048ce8871103a003c58d8b0b005a2c8400f85e5011100b62f38088803f00b400f804c805b003c0268b29075a2ae47c680311551007e36486b302320ca40d886670f2e54dc1e3823f0c15003e002805715522ca43298adb0d82467443887f72332126c183863d11fa1794413805f1642003c115913d0b9e4d7c1f5861f0c462bd4ad1848f0129003e56d8b290d8200148ce887100ae2aa43fb8069001e2b6c59486c1000a4674438879100ae2aa402f8b2104fe2ae432987f72332126c183863d11fa007c4c18aa9060e2ca446e88d915ea4c3404680ab0211007e02b800515520c1c56d8b2929da2b2435986c10c7a23f42f28653233a21c43fb919909361e4402f8b2104fe2ae4026828d001e007c0168493057900b687c83292a3a057c06a8de1022e08cc09f401f8cd216f42e08af50926547400f400f809a2b6c59486c1000a4674438879100ae2aa402f8b2104fe2ae414683070c7a23f432987f72332126c2f294ed15921acc0348669001e11241df830d0b822bd400f951d0c2d007e00f82f2801f2b6c59486c1000a4674438879100ae2aa402f8b2104fe2ae43fb94ed15920c1c31e88fd0bca01a433486532332126c026800f056e1b2c88d85bd00e22bd403d801fa61a167c2d4400f95b62ca43608005233a21c43c880571552017c590827f15721fdca768ac9060e18f447e85e500d219a4026828d0ca6466424d83290d2a007c0168071085a003ca5a40718d6616f42e086232a3a1252016c6690b3e0bcc06a80d1227e2bd42d4802d296901a604a95a315e9017e002805715522ca43298adb0d82467443887f723320c1c31e88fd0bca1e44379805f1346385c1d68ab9062a02541ff8dc30985017e2e28b2915b61b04002919d10ea1c6443787a100ae2aa418385a30456468c5548b290ca61b048ce88710fee466443a8719060e18f447e88dd11b202d426883b506ee07a408f405d857a025202bc00516522b6c360919d10ea1c64437879b009a1d74564831f06ea194c37a80570c9652841d9859f05f60c2c0ef94ef040a0cec19c86ad024e04448ba80070b65015e56d804d0eba2b2432582870152015c1c783ad00ba1e6c9848b0b099a001415e803c80bb0174594405795b601343ae8ac916521b0402b923d0f42017643794e10009015e026875d15922b6c594805705f65284329800480af08ac0268adb0eba2b24594805715721984a5083030009015e02680a915b62ca4002807311e219a4585809b007901463c3803c809b001456d8ae50b562ca2025c6b100bd010e31b804a80171324005403f833e04ea017c39d0c1900b64b9805c804701c4554401f8d3a010a009c0f10e4d001604d8005010e004c66d800514f2008c1c1812919d6476c43687131c55004e04d87870ade15546c892930c3a1ac402b8097036e059c01f80870342068c8ac959100f2479cabe93570142053c00f86c90d9e004c1ee802f273e0e947dd80911d9e3ed47c88fb705ae06ac053401f8d6212ec0fd8355072e57ca009c03f010e1e1c2b785550c3a4564ac880a100f24d5c04d8d9125261ac402b8097036e059c03f84bb034204f41f1802d044a16fc0a786c723ce55f45db8b3102d245541e58383025200140098605048a0a4c026801f015e01443918fdf026a095c69740519f363b5c2a88faf013a3f3200fcbb7166206dc7c0812d01f20ea400f894b094e23e422e81ab0165004e0db801300a100fe0438097036e12ec15b80570d921aec35883830252026c011856f0aaa1e1c0b3861d1b2204e40568357073a0144323806907ba5404050814f0c163784115803f153232bc047856d1cad00fe011803f00fa4f4c3d1867d23d1028604383830252026c02b802319fa2a0c0fa94e52b3d01a604b81b7010e02b41ce80510ade1ac425d82b70d92026c3c3828b00ae059c35d838302520284009c0230c8e004c6868d01007e01a2009c14f002623946694013829e008c01f84bf27a6492c437867b0026331a056c007010e12ec15b8329012e06dc0d1856f0aaa36441e5861d0d621b2404d87870516059c1ae8205015a02be04b8087070604a402b80a1029e02bc25f8d0d279a334a057c02310e221cc40e876103de128c54540a18136008c67e8cf7249633c204bc087033e015c0118087070604a459384bf10da1c4c579959f0151021e050809b00ae0014011808716122c445938ae3097615bc3c385551b2223ac04a8917012e4a4c0998ac716324b6402892cd1c1e2c7a043c09b00ae00140438cdb18de33f43c383230d824e0465f40878142015c1d5809b029e12f405780871f9102be002878708d633aa02bc09b00ca2b6201fc65f0cb23332002c09b007e06dc02b83830252001401180b1150652ec057885a816300fc00280232a0621b438994bb24ea297a02bc03f036e2b6401d80230ad6001436086a500ae04a496f86070e09015e0028715004501460298022807f014404d80a9004600fc2658b272976216c0578057025102be87f84bf15b10146011809b0332067c028403faa8e008e04d8c4700462c940cc8a968047344467d85750046053c0db84bd075a3f22011c1b7004602c46404023952e078467d8575097e33ec0118ce9096615d40a786c710de21cc3fe87610a3607141f580bf007e19a42fc403f99f6334401f83f11a15008e05c8cfb0976) (ReplayFast.packedGroup 5 0x17ac01f86950942077407d890f1b8a19a400f94e71bc238141148027008d008601a85eb090a1e1c04d8033065217842c78587000e008488a8361094208640ee864d057a243a01ac58729e900ce2c58191275212da018c03b016a07dc033839d00a500366dd800d1da206f47c9402f8aea026c51c814b150900b60d680dd1d3d009e1c893af013d00861ce80330007000c06095150312244a00fd153080e03ca009c01300c20eaa00bc017003e06fc79381ad1c9d007e76181ad1c5d005e8558e9d21423dac78187311f75004e00f9591007601842ea83a12a22008400b81690306009c3c3939307c2163c23690952122423c7d98e93211a14340a88012804f0e8401d801f00c200840c1800f0db2078a00fc3a100c2003c15783a10076007c011c59f172d007e03081172b5650141d08d37001d0066ad592650015005e0c88020801f001400b800f003e2b2c353937d10c21e6c56e8037024e167c00c834e803f005c04d8023003e1afc5614023801e1a9c89a95170699007e329800f0c72005c8ce93d310da1a943898ac1279215542b2804b00a1005e00b801f15ce026c002801f002e003c56695170d4a0144570401f8b3e007c34a9115012a026c054800f000a014403a93c910b643fc01a834e803f026c2cf80a906521acc00782b7096212ec2648075005e008c024886310c21e243fb87cd000a0c1c40b834f000e236c32985e51c3e00e429a858d2572344c4628361040a0a5c05180ab0dc6110446081f50bd215c412f80cf0d4a137200bc01f002e003c56e809b15aa1afc89a8004803f02a400b802d0646003c03a928e802f003c35286a70d4619f433b80170046007ca6887bb004e2b045628aad0c960a0c15e809b007a0012013c00f002e008c00f867d0cee534430c91910f76009c016c00501360142013c00f0d4a1a8c582809b1566192c96685bb16060a0c15e85e500822c1a00fc00f0d4e1a8c56e8b1d1596192c95892cd0b76001457b80a907961794591959f0ada08c44318abb0fc20a0c3f1805c802f003c0028d93069e1e1c0078005012a007c00b859f004d007e00780051b260d3a007c005001e2c6c0268adb16521b04379919d10da007c5648927096200b4590803116161b2435881b1065e2ca456494ed00460a1c360919d10de1e841e6822b0ca6528417d8f9d27563fb411193af071e2492018cadb16521b048ce801f15920dd418f886f0f364c14054402d96521b048ce886f0f422b2497a886d0de6249c08983cd0d560dd418f879b10e21fdc41388dd11b2010c2f385c9045e0c2c424841b0a263a9c0b5833c803f0134194801f099a014200fcb2915b6)) (q (ReplayFast.packedGroup 4 0x44031803114c50026036800f001200340db85b68013002464c84ee8013098425e82f90052001cabe8162800f00143c3844b003e0294032800f00161acc00480071a26156c086857f0b121b44a7a911502323e8425b869d01324ebcad5802101be03f41c8845f002a06ec0498e61202a258c604400b8b3e112c00f80a50016001ca7a84b70026067c0d1802101fa03449d78005001e00243c38d13075a00641d38067005e117a00cc0590025002e2c4800680131b9c003c01f0f0e00242779115000e1a74250802700164d6c48c848c8017007c00484ef089653d4052800b04ea17ac0078019097a0eac006400b803e112c052800b00b635ea005c02500fe009c00f8009222a001c25085e50d2a112c277800b095a126ca7a8005014a1e1c042819f00aa31ec0198e0504320a44a7380ff1bc2137c037803518f6003c00a8b6f02fe368c01580ab010500d65b783a6806719344289412804f007c0049115000e12843c384ef089653d4b0480a50026512c2f5819f020612b42468993011500866e2806b016e036200fc58f003e004c01d80810baa35ec225802101f602646e2801b2a2252f2010c01f013600ec04085d50a4e12443328410803f067c00f854d0b5a53d4019401f8042068c0d0844b0b1e161c00394f5222a445c042851f2a22) (q (ReplayFast.packedGroup 3 0x1784003837b2726000c04d82950db2167c2c694f5081a0f840068391001500362f09393052a1b64007800d01ba01d401684591f0a3222006c0172161002e007807701ba113a004c06d000215bc42e85550c3a013c3588d91028253d4311959107c61b3c10c935e800701b40008007002204540318a6303ee00c400180668003026c0028009000e01b49a191f7001600340008115001201b4003828109de002c04c93430b3e53d45cb801d01be4fc2006c007268600ecad581170045002e036800700120a042778099001635ec2ea80130da2006a005c00700da002c036859f000e002414084ef268601640228d128017) (ReplayFast.packedGroup 1 0x14036800300261acc000856f0aaa1312000c06d0002000c04d80070b3e4e4c2f0803b052a1b641d5800a8007000403695110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31983 : (runProg 6 (evenMask 217) (s31983,get4 s31983 0) p31983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h31 h32 h64 h77 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s31983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,Z7440,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z4767 u78 78) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5420 u91 91),Z1797,Z1797⟩,⟨(R u124 Z2706 124),(R Z6582 u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3987 u78 78),(R (R Z7694 u30 30) u111 111),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z4871 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2001,(R (R Z5582 u120 120) u126 126),Z2001,Z2001⟩,⟨(R u57 Z2921 57),Z6824,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4206 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,(R Z5011 u127 127),Z1186,Z1186⟩,⟨Z2185,(R Z5853 u120 120),Z2185,Z2185⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6992 u30 30) u31 31),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4549 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5208 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2493 112),Z6298,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3503,(R Z7149 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R Z7465 u111 111),(R u65 Z27 65)⟩,⟨Z911,(R Z4788 u78 78),Z911,Z911⟩,⟨(R u4 Z1831 4),(R (R Z5460 u91 91) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z6678 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4029 u78 78),(R Z7750 u30 30),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1103,Z4910,Z1103,Z1103⟩,⟨Z2042,(R (R Z5694 u102 102) u120 120),Z2042,Z2042⟩,⟨Z2946,(R Z6846 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),(R Z4314 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5049 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨Z3353,(R Z7034 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4608 u120 120),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5256 u102 102) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6361 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,Z7200,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,Z7514,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R (R Z5499 u91 91) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6738 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z289,(R Z4075 u102 102),(R (R Z7784 u31 31) u111 111),Z289⟩,⟨Z1123,Z4942,Z1123,Z1123⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5723 u126 126),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3012 57),Z6889,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z490,(R Z4373 u102 102),Z490,Z490⟩,⟨Z1315,(R Z5103 u102 102),Z1315,Z1315⟩,⟨(R Z2266 u60 60),Z6054,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3415,Z7080,Z3415,Z3415⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),(R (R Z4714 u120 120) u126 126),(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨(R u65 Z1692 65),(R Z5321 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z6454 u30 30),Z2610,Z2610⟩,⟨Z3620,(R Z7258 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R (R Z7649 u30 30) u111 111),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4847 u78 78) u102 102) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,(R Z5540 u126 126),Z1945,Z1945⟩,⟨(R u53 Z2821 53),(R Z6784 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z333,(R Z4118 u127 127),Z7813,Z333⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨Z2160,(R Z5775 u120 120),Z2160,Z2160⟩,⟨(R u124 Z3092 124),(R Z6936 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z541,(R Z4473 u102 102),Z541,Z541⟩,⟨Z1338,Z5151,Z1338,Z1338⟩,⟨(R u109 (R u77 Z2339 77) 109),Z6146,(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨Z3465,Z7126,Z3465,Z3465⟩⟩,⟨⟨(R u32 Z761 32),(R Z4741 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1760 u102 102),(R Z5371 u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2663,(R (R Z6534 u30 30) u31 31),Z2663,Z2663⟩,⟨Z3675,(R Z7402 u31 31),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3729,(R Z7446 u30 30),(R u1 Z10 1)⟩,⟨Z879,(R (R Z4772 u78 78) u102 102),Z879,Z879⟩,⟨Z1805,(R (R Z5427 u91 91) u120 120),Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z6610,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3992 u78 78) u91 91),Z7710,(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R Z4889 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2009,(R (R Z5661 u102 102) u126 126),Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R Z6830 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4246 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1200 32),(R Z5017 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,(R (R Z5862 u126 126) u127 127),Z2189,Z2189⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7003 u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4566,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R Z5220 u91 91) u126 126),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6310 u30 30),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3531,(R Z7164 u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,Z7472,(R u65 Z31 65)⟩,⟨Z916,(R Z4794 u78 78),Z916,Z916⟩,⟨(R u4 Z1837 4),(R Z5467 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6714,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z243,(R (R Z4042 u78 78) u126 126),(R (R Z7756 u30 30) u111 111),Z243⟩,⟨Z1108,(R Z4919 u126 126),Z1108,Z1108⟩,⟨(R Z2056 u48 48),(R (R Z5700 u102 102) u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2954 57),(R Z6852 u31 31),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z447,(R Z4330 u91 91),Z447,Z447⟩,⟨(R u121 Z1268 121),(R (R Z5056 u126 126) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),(R Z5994 u31 31),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3373,(R Z7044 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z665,(R Z4678 u120 120),Z665,Z665⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5275 u126 126),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2579,Z6394,Z2579,Z2579⟩,⟨Z3585,(R Z7229 u31 31),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7548,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R Z4816 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R Z6745 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z303,Z4084,(R (R Z7794 u31 31) u111 111),Z303⟩,⟨Z1127,(R Z4950 u126 126),Z1127,Z1127⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5741 u126 126),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6898 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z500,Z4382,Z500,Z500⟩,⟨Z1320,(R Z5113 u126 126),Z1320,Z1320⟩,⟨(R u124 Z2271 124),Z6070,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3422,(R Z7108 u30 30),Z3422,Z3422⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4720 u120 120) u127 127),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1706,(R Z5328 u102 102),Z1706,Z1706⟩,⟨Z2634,Z6470,Z2634,Z2634⟩,⟨Z3637,(R (R Z7262 u31 31) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R Z7655 u31 31),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4853 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,(R Z5547 u120 120),Z1949,Z1949⟩,⟨(R u117 Z2848 117),(R Z6790 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4134,Z7823,(R u4 Z340 4)⟩,⟨Z1164,(R Z4991 u102 102),Z1164,Z1164⟩,⟨Z2166,(R (R Z5784 u120 120) u126 126),Z2166,Z2166⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6941,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z546,(R Z4493 u102 102),Z546,Z546⟩,⟨Z1349,(R Z5161 u120 120),Z1349,Z1349⟩,⟨Z2366,Z6174,Z2366,Z2366⟩,⟨Z3471,(R Z7132 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4747 u78 78) u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1764 u102 102),(R Z5381 u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2669,(R Z6542 u30 30),Z2669,Z2669⟩,⟨Z3684,(R Z7413 u30 30),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R (R Z7450 u30 30) u111 111),(R u1 Z15 1)⟩,⟨Z888,(R Z4778 u78 78),Z888,Z888⟩,⟨Z1815,(R (R Z5445 u91 91) u102 102),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6630,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4005 u78 78),(R (R Z7736 u30 30) u31 31),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),(R (R Z5668 u102 102) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2934 121),(R Z6836 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,(R Z5025 u120 120),Z1211,Z1211⟩,⟨Z2202,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2202,Z2202⟩,⟨Z3325,Z7010,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z590 68),(R Z4581 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u77 Z1476 77),(R Z5231 u120 120),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6326,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3540,(R Z7192 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7483 u111 111),Z35⟩,⟨Z935,(R (R Z4799 u78 78) u91 91),Z935,Z935⟩,⟨(R u68 Z1853 68),(R Z5476 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z6722 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z251,(R (R Z4047 u78 78) u127 127),(R (R Z7763 u30 30) u111 111),Z251⟩,⟨Z1115,(R Z4925 u102 102),Z1115,Z1115⟩,⟨Z2083,(R (R (R Z5707 u102 102) u126 126) u127 127),Z2083,Z2083⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6860 u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z461,(R Z4346 u91 91),Z461,Z461⟩,⟨(R Z1282 u91 91),Z5082,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2240 u111 111),Z6010,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3380,(R Z7050 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R Z4692 u127 127),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5302 u127 127),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2598,(R Z6410 u30 30),Z2598,Z2598⟩,⟨Z3594,Z7246,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R Z7601 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4824 u78 78) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5523 u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2807 53),(R Z6755 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z317,Z4099,Z7803,Z317⟩,⟨Z1132,(R Z4955 u91 91),Z1132,Z1132⟩,⟨Z2145,(R (R Z5748 u120 120) u126 126),Z2145,Z2145⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6908 u31 31),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z514,(R Z4408 u120 120),Z514,Z514⟩,⟨Z1328,(R Z5129 u102 102),Z1328,Z1328⟩,⟨(R u124 Z2276 124),Z6094,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3428,Z7113,Z3428,Z3428⟩⟩,⟨⟨Z737,(R (R Z4732 u126 126) u127 127),Z737,Z737⟩,⟨Z1723,(R Z5339 u127 127),Z1723,Z1723⟩,⟨Z2645,(R Z6494 u30 30),Z2645,Z2645⟩,⟨Z3644,(R Z7275 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,Z7661,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R (R Z4858 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1981,(R Z5557 u126 126),Z1981,Z1981⟩,⟨(R Z2880 u64 64),Z6806,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4170,(R Z7834 u111 111),(R u4 Z347 4)⟩,⟨Z1177,(R Z4997 u102 102),Z1177,Z1177⟩,⟨Z2176,(R Z5803 u120 120),Z2176,Z2176⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6960,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4506 u102 102) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1367 u31 31),(R Z5181 u126 126),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2418,(R Z6198 u31 31),Z2418,Z2418⟩,⟨Z3488,(R Z7137 u31 31),Z3488,Z3488⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4756 u78 78) u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R Z5404 u120 120),Z1782,Z1782⟩,⟨Z2678,(R Z6550 u30 30),Z2678,Z2678⟩,⟨Z3691,(R Z7425 u31 31),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7456 u31 31),(R u65 Z20 65)⟩,⟨Z899,(R (R Z4783 u78 78) u127 127),Z899,Z899⟩,⟨(R u4 Z1822 4),(R (R (R Z5453 u91 91) u102 102) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z6654,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4013 u78 78),(R Z7743 u30 30),(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1098 u30 30),(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2029 u111 111),(R Z5675 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2942 121),(R Z6842 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4305 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5043 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2212,Z5962,Z2212,Z2212⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z4588 u127 127),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R u77 Z1487 77),(R Z5248 u102 102),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6342,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3564,Z7196,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R Z7502 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R Z4804 u78 78) u91 91),Z942,Z942⟩,⟨(R u68 Z1860 68),(R Z5494 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z6726,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4062 u91 91),(R Z7776 u31 31),(R Z277 u102 102)⟩,⟨Z1119,(R Z4935 u126 126),Z1119,Z1119⟩,⟨(R u121 Z2112 121),(R Z5716 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2982 121),(R Z6875 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z476,(R (R Z4361 u91 91) u126 126),Z476,Z476⟩,⟨(R Z1309 u30 30),(R Z5096 u91 91),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2246,Z6030,Z2246,Z2246⟩,⟨Z3386,(R Z7073 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z710,(R Z4702 u126 126),Z710,Z710⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5308 u120 120) u126 126),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3615,(R Z7252 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R Z7645 u30 30),(R u4 Z151 4)⟩,⟨(R u4 Z986 4),(R (R Z4840 u78 78) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R (R Z5530 u102 102) u126 126),Z1935,Z1935⟩,⟨(R u53 Z2817 53),(R Z6761 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z328,(R Z4113 u126 126),Z7808,Z328⟩,⟨(R Z1153 u31 31),(R (R Z4962 u91 91) u120 120),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2151,Z5756,Z2151,Z2151⟩,⟨(R u124 Z3088 124),Z6913,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z523,(R Z4417 u127 127),Z523,Z523⟩,⟨Z1334,Z5139,Z1334,Z1334⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6130 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3452,Z7122,Z3452,Z3452⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4736 u78 78) u91 91),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1736,(R (R Z5361 u102 102) u126 126),Z1736,Z1736⟩,⟨Z2649,Z6510,Z2649,Z2649⟩,⟨Z3651,(R Z7284 u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3971 u127 127),Z7674,(R u68 Z168 68)⟩,⟨(R u53 Z1030 53),(R (R Z4864 u78 78) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1992,(R Z5576 u127 127),Z1992,Z1992⟩,⟨(R u57 Z2916 57),(R Z6820 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4182 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨Z2181,(R Z5809 u126 126),Z2181,Z2181⟩,⟨(R (R Z3180 u30 30) u64 64),Z6976,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4520,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1400 32),(R (R Z5189 u120 120) u127 127),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6214,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3496,(R (R Z7142 u31 31) u111 111),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z840 65),(R Z4762 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5413 u120 120) u126 126),Z1790,Z1790⟩,⟨(R Z2692 u60 60),(R Z6561 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3713,(R Z7434 u30 30),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R Z7441 u111 111),(R u1 Z5 1)⟩,⟨Z859,(R Z4768 u78 78),Z859,Z859⟩,⟨Z1799,(R Z5422 u91 91),Z1799,Z1799⟩,⟨(R u124 Z2707 124),(R Z6594 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3988 u78 78),(R Z7701 u31 31),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2002,(R (R Z5583 u120 120) u127 127),Z2002,Z2002⟩,⟨(R u57 Z2922 57),Z6825,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4214,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1191 32),Z5012,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2186,(R Z5856 u127 127),Z2186,Z2186⟩,⟨(R Z3232 u64 64),(R Z6997 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4550 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R (R Z5210 u91 91) u102 102),Z1447,Z1447⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6302,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3505,Z7154,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7468,(R u65 Z28 65)⟩,⟨Z913,(R Z4789 u78 78),Z913,Z913⟩,⟨(R u4 Z1833 4),(R (R Z5462 u91 91) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,(R (R Z4033 u78 78) u120 120),(R (R Z7751 u30 30) u111 111),Z228⟩,⟨Z1104,Z4912,Z1104,Z1104⟩,⟨Z2046,(R (R Z5696 u102 102) u126 126),Z2046,Z2046⟩,⟨(R u57 Z2951 57),(R Z6848 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4322 u91 91) u102 102),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1248 57),(R Z5050 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z5986,Z2225,Z2225⟩,⟨Z3355,Z7038,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4613 u126 126),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z5263,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2560,(R Z6362 u30 30),Z2560,Z2560⟩,⟨Z3579,(R Z7206 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7515,Z88⟩,⟨Z966,(R (R (R Z4812 u78 78) u91 91) u127 127),Z966,Z966⟩,⟨(R u53 Z1874 53),(R (R Z5501 u91 91) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R Z6739 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z290,(R Z4076 u102 102),(R Z7787 u31 31),Z290⟩,⟨Z1124,Z4943,Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R Z5724 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z6891 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4374 u102 102),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1316,Z5105,Z1316,Z1316⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6061 u30 30),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3417,Z7083,Z3417,Z3417⟩⟩,⟨⟨(R (R Z729 u13 13) u31 31),(R (R Z4716 u120 120) u126 126),(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨(R u65 Z1694 65),(R (R Z5323 u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6457 u31 31),Z2611,Z2611⟩,⟨Z3632,(R Z7259 u31 31),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R Z7650 u30 30),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4848 u78 78) u102 102) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1946,(R Z5541 u127 127),Z1946,Z1946⟩,⟨(R u53 Z2822 53),Z6785,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R Z4120 u127 127),Z7818,Z334⟩,⟨Z1161,(R Z4975 u120 120),Z1161,Z1161⟩,⟨Z2161,(R Z5778 u127 127),Z2161,Z2161⟩,⟨(R u124 Z3093 124),(R Z6937 u31 31),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4474 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,(R Z5156 u127 127),Z1339,Z1339⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6150,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3467,(R (R Z7128 u30 30) u31 31),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z764 32),(R Z4742 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1761 u102 102),(R Z5372 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2665,(R Z6537 u30 30),Z2665,Z2665⟩,⟨Z3677,Z7404,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R Z7447 u30 30),(R u1 Z12 1)⟩,⟨Z882,(R Z4773 u78 78),Z882,Z882⟩,⟨Z1808,(R (R Z5429 u91 91) u126 126),Z1808,Z1808⟩,⟨(R u53 Z2723 53),Z6614,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z3996 u78 78),Z7728,(R u1 Z181 1)⟩,⟨(R u117 Z1062 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R (R Z5662 u102 102) u127 127),Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z6831,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4250 u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1202 32),(R Z5019 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,(R (R Z5864 u120 120) u126 126),Z2194,Z2194⟩,⟨(R Z3237 u31 31),(R Z7005 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4573 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5221 u91 91) u127 127),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u112 Z2498 112),(R Z6314 u31 31),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3536,(R Z7167 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,Z7474,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4795 u78 78) u120 120),Z917,Z917⟩,⟨(R u4 Z1838 4),(R (R Z5469 u91 91) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6716,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z248,(R (R Z4044 u78 78) u126 126),(R Z7759 u30 30),Z248⟩,⟨Z1110,(R Z4920 u127 127),Z1110,Z1110⟩,⟨(R u112 Z2061 112),(R (R Z5701 u102 102) u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2955 57),(R (R Z6853 u31 31) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z453,(R Z4334 u91 91),Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z5061 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),Z5998,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3375,Z7047,Z3375,Z3375⟩⟩,⟨⟨Z667,(R Z4685 u126 126),Z667,Z667⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5276 u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2581,Z6402,Z2581,Z2581⟩,⟨Z3589,(R Z7235 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R Z7568 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z4817 u78 78),Z970,Z970⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2786 117),Z6749,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z304,Z4087,Z7797,Z304⟩,⟨Z1128,(R Z4951 u127 127),Z1128,Z1128⟩,⟨Z2136,(R Z5742 u127 127),Z2136,Z2136⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6902,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z505,(R Z4405 u120 120),Z505,Z505⟩,⟨Z1322,(R Z5114 u127 127),Z1322,Z1322⟩,⟨(R u112 Z2273 112),Z6074,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3424,(R Z7109 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4729 u126 126) u127 127),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1712,Z5330,Z1712,Z1712⟩,⟨Z2635,Z6474,Z2635,Z2635⟩,⟨Z3639,(R Z7269 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R Z7656 u31 31),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z4854 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1950,(R Z5549 u126 126),Z1950,Z1950⟩,⟨(R (R Z2857 u120 120) u127 127),Z6794,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4142 u102 102),(R Z7824 u111 111),(R u4 Z341 4)⟩,⟨Z1165,(R Z4992 u102 102),Z1165,Z1165⟩,⟨Z2171,(R (R Z5785 u120 120) u127 127),Z2171,Z2171⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6942,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4497 u102 102) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1363 u31 31),(R Z5163 u126 126),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2367,Z6182,Z2367,Z2367⟩,⟨Z3472,(R Z7133 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4749 u78 78) u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,(R Z5386 u120 120),Z1765,Z1765⟩,⟨Z2670,(R Z6545 u30 30),Z2670,Z2670⟩,⟨Z3686,(R Z7414 u31 31),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7451 u30 30),(R u1 Z16 1)⟩,⟨Z891,(R Z4779 u78 78),Z891,Z891⟩,⟨Z1816,(R (R Z5448 u91 91) u102 102),Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z6634,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4008 u78 78),(R (R Z7737 u30 30) u31 31),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1076,(R (R Z4896 u78 78) u126 126),Z1076,Z1076⟩,⟨Z2026,(R (R Z5670 u102 102) u126 126),Z2026,Z2026⟩,⟨(R u121 Z2936 121),(R (R Z6839 u30 30) u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4274,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u96 96),(R Z5027 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2204,Z5923,Z2204,Z2204⟩,⟨Z3331,(R Z7013 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z592 68),(R Z4582 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u77 Z1479 77),(R Z5233 u126 126),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3546,(R Z7193 u31 31),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R Z7486 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R (R Z4801 u78 78) u91 91) u102 102),Z938,Z938⟩,⟨(R u68 Z1854 68),(R (R Z5477 u91 91) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6723,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z254,(R (R Z4048 u78 78) u127 127),(R (R Z7766 u30 30) u111 111),Z254⟩,⟨Z1116,Z4927,Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z5708,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6865,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z462,(R Z4347 u91 91),Z462,Z462⟩,⟨Z1288,(R Z5087 u127 127),Z1288,Z1288⟩,⟨(R Z2241 u111 111),Z6014,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3382,Z7070,Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),(R Z4693 u120 120),(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5303 u120 120),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2599,(R Z6414 u31 31),Z2599,Z2599⟩,⟨Z3596,(R (R Z7248 u30 30) u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R Z7633 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4825 u78 78) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1925,(R Z5526 u102 102),Z1925,Z1925⟩,⟨(R u53 Z2808 53),Z6757,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z322,Z4104,Z7804,Z322⟩,⟨Z1135,(R Z4956 u91 91),Z1135,Z1135⟩,⟨Z2147,(R (R Z5749 u120 120) u127 127),Z2147,Z2147⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6909,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z515,(R Z4413 u126 126),Z515,Z515⟩,⟨Z1329,(R (R Z5134 u102 102) u120 120),Z1329,Z1329⟩,⟨(R u112 Z2279 112),Z6101,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3430,Z7114,Z3430,Z3430⟩⟩,⟨⟨Z739,(R Z4733 u78 78),Z739,Z739⟩,⟨Z1729,(R Z5353 u102 102),Z1729,Z1729⟩,⟨Z2646,(R Z6498 u31 31),Z2646,Z2646⟩,⟨Z3645,Z7278,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,Z7663,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z4859 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,(R Z5558 u127 127),Z1982,Z1982⟩,⟨(R Z2881 u64 64),(R Z6808 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4174 u120 120),Z7835,(R u4 Z351 4)⟩,⟨Z1178,(R (R Z4998 u102 102) u120 120),Z1178,Z1178⟩,⟨Z2177,(R Z5805 u126 126),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6961 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4510 u102 102) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z5182 u127 127),Z1394,Z1394⟩,⟨Z2419,Z6202,Z2419,Z2419⟩,⟨Z3489,(R Z7139 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4757 u78 78),Z811,Z811⟩,⟨Z1787,(R Z5407 u127 127),Z1787,Z1787⟩,⟨Z2679,(R Z6553 u30 30),Z2679,Z2679⟩,⟨Z3692,Z7427,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7457 u31 31),(R u65 Z21 65)⟩,⟨Z901,(R (R Z4784 u78 78) u91 91),Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z5454 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R Z6662 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4015 u78 78),(R Z7744 u30 30),(R u65 Z213 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R (R Z5676 u102 102) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z6843 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4306 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5045 u126 126),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2215,Z5970,Z2215,Z2215⟩,⟨Z3341,Z7023,Z3341,Z3341⟩⟩,⟨⟨(R u77 Z639 77),Z4604,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1495 u125 125),(R Z5249 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6350,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,Z7197,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,Z7504,(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R (R Z4807 u78 78) u91 91),Z947,Z947⟩,⟨(R u68 Z1862 68),(R (R Z5495 u91 91) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z6728 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4063 u91 91),(R Z7778 u31 31),(R (R Z279 u78 78) u102 102)⟩,⟨Z1120,(R Z4936 u127 127),Z1120,Z1120⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5719,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2999,(R Z6878 u111 111),Z2999,Z2999⟩⟩,⟨⟨Z482,(R (R Z4362 u91 91) u126 126),Z482,Z482⟩,⟨(R Z1310 u30 30),(R (R Z5098 u91 91) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6042,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3390,Z7076,Z3390,Z3390⟩⟩,⟨⟨Z712,(R Z4706 u127 127),Z712,Z712⟩,⟨Z1659,(R (R Z5309 u120 120) u127 127),Z1659,Z1659⟩,⟨Z2606,Z6442,Z2606,Z2606⟩,⟨Z3616,(R Z7253 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R Z7646 u30 30),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R (R Z4843 u78 78) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R (R Z5531 u102 102) u127 127),Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6781,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z329,(R Z4114 u126 126),(R Z7809 u111 111),Z329⟩,⟨(R Z1154 u31 31),(R (R Z4964 u91 91) u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2154,(R Z5757 u120 120),Z2154,Z2154⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6915,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z526,(R Z4418 u127 127),Z526,Z526⟩,⟨Z1335,(R Z5146 u126 126),Z1335,Z1335⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6134 u31 31),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3456,Z7123,Z3456,Z3456⟩⟩,⟨⟨Z748,(R Z4737 u78 78),Z748,Z748⟩,⟨Z1738,(R (R Z5362 u102 102) u127 127),Z1738,Z1738⟩,⟨Z2659,Z6514,Z2659,Z2659⟩,⟨Z3671,(R Z7287 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3976 u78 78),(R (R Z7688 u30 30) u31 31),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R (R Z4866 u78 78) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,(R Z5577 u120 120),Z1995,Z1995⟩,⟨(R u57 Z2917 57),Z6821,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4186 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z5007,Z1182,Z1182⟩,⟨Z2182,(R (R Z5812 u120 120) u126 126),Z2182,Z2182⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6979 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4537 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u60 60),(R (R Z5192 u126 126) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6218,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3498,(R Z7143 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R Z4763 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5414 u120 120) u127 127),Z1791,Z1791⟩,⟨(R u124 Z2694 124),(R Z6562 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3718,(R Z7435 u31 31),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R (R Z7444 u30 30) u31 31),(R u1 Z8 1)⟩,⟨Z864,(R (R Z4769 u78 78) u91 91),Z864,Z864⟩,⟨Z1802,(R Z5425 u91 91),Z1802,Z1802⟩,⟨(R Z2715 u120 120),Z6602,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3990 u78 78) u91 91),(R (R Z7702 u31 31) u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R (R Z4874 u78 78) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2004,(R (R Z5586 u126 126) u127 127),Z2004,Z2004⟩,⟨(R u57 Z2927 57),Z6827,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4238 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1195,Z5015,Z1195,Z1195⟩,⟨Z2187,(R (R Z5858 u120 120) u126 126),Z2187,Z2187⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z6998 u30 30) u111 111),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4552 u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5213 u91 91),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u112 Z2495 112),Z6306,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3527,(R Z7155 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,Z7469,(R u65 Z29 65)⟩,⟨Z914,(R Z4790 u78 78),Z914,Z914⟩,⟨(R u4 Z1834 4),(R (R Z5463 u91 91) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z6702 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,(R (R Z4034 u78 78) u120 120),(R Z7754 u30 30),Z237⟩,⟨Z1105,Z4915,Z1105,Z1105⟩,⟨(R Z2052 u48 48),(R (R Z5697 u102 102) u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2952 57),(R Z6850 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4325 u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1250 57),(R (R Z5052 u120 120) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2230,(R Z5989 u30 30),Z2230,Z2230⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4616 u126 126),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5266 u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2575,Z6370,Z2575,Z2575⟩,⟨Z3581,Z7216,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R (R Z7522 u30 30) u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4814 u78 78) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1877 53),(R (R Z5502 u91 91) u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z6740,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z301,Z4077,(R (R Z7791 u31 31) u111 111),Z301⟩,⟨Z1125,Z4946,Z1125,Z1125⟩,⟨(R u121 Z2125 121),Z5738,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),(R Z6892 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4375 u102 102),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1317,Z5109,Z1317,Z1317⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6062 u30 30),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3418,Z7084,Z3418,Z3418⟩⟩,⟨⟨(R Z730 u31 31),(R (R Z4718 u120 120) u127 127),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u65 Z1698 65),(R (R Z5325 u91 91) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6458 u31 31),Z2613,Z2613⟩,⟨Z3633,(R Z7260 u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R Z7653 u31 31),(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R Z4849 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1947,Z5542,Z1947,Z1947⟩,⟨(R u117 Z2844 117),Z6787,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4126,Z7819,(R u4 Z335 4)⟩,⟨Z1162,(R Z4977 u126 126),Z1162,Z1162⟩,⟨Z2162,(R Z5779 u120 120),Z2162,Z2162⟩,⟨(R u124 Z3094 124),Z6938,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4477 u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1340,Z5159,Z1340,Z1340⟩,⟨Z2348,(R Z6158 u111 111),Z2348,Z2348⟩,⟨Z3469,(R Z7129 u30 30),Z3469,Z3469⟩⟩,⟨⟨(R u32 Z766 32),(R Z4745 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1762,Z5376,Z1762,Z1762⟩,⟨Z2666,(R Z6538 u30 30),Z2666,Z2666⟩,⟨Z3682,Z7409,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z7448 u30 30),(R u1 Z13 1)⟩,⟨Z885,(R Z4774 u78 78),Z885,Z885⟩,⟨Z1813,(R (R Z5430 u91 91) u127 127),Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z6618 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4001 u78 78) u102 102),(R (R Z7733 u30 30) u31 31),(R u1 Z182 1)⟩,⟨(R u117 Z1064 117),(R (R Z4892 u78 78) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R Z5663 u102 102),Z2013,Z2013⟩,⟨(R u121 Z2932 121),Z6833,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R Z4252 u127 127),Z384,Z384⟩,⟨Z1205,(R Z5020 u127 127),Z1205,Z1205⟩,⟨Z2196,(R (R Z5865 u120 120) u127 127),Z2196,Z2196⟩,⟨Z3317,(R (R Z7006 u31 31) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z587 68),(R Z4574 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z5223 u102 102),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6318,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3538,Z7190,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3797,(R Z7476 u111 111),(R u65 Z33 65)⟩,⟨Z922,(R (R Z4797 u78 78) u126 126),Z922,Z922⟩,⟨(R u68 Z1848 68),(R (R Z5472 u91 91) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z6719,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z249,(R (R Z4045 u78 78) u127 127),(R (R Z7760 u30 30) u111 111),Z249⟩,⟨Z1113,Z4921,Z1113,Z1113⟩,⟨(R u112 Z2065 112),(R (R (R Z5703 u102 102) u120 120) u126 126),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2956 57),(R Z6854 u31 31),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z456,(R Z4335 u91 91),Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5071 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),Z6002,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩,⟨⟨Z670,(R Z4686 u126 126),Z670,Z670⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5281 u120 120),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2582,Z6406,Z2582,Z2582⟩,⟨Z3591,(R Z7239 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R (R Z7588 u30 30) u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z4821 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R Z5521 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z6750,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z306,Z4088,(R Z7800 u111 111),Z306⟩,⟨Z1129,(R Z4952 u91 91),Z1129,Z1129⟩,⟨Z2140,(R Z5743 u120 120),Z2140,Z2140⟩,⟨(R u121 Z3039 121),Z6905,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z506,(R Z4406 u120 120),Z506,Z506⟩,⟨Z1325,(R Z5127 u102 102),Z1325,Z1325⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6078,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3425,Z7110,Z3425,Z3425⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4730 u126 126) u127 127),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1717,(R Z5336 u120 120),Z1717,Z1717⟩,⟨Z2637,Z6486,Z2637,Z2637⟩,⟨Z3641,Z7273,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R (R Z7657 u31 31) u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R Z5550 u127 127),Z1977,Z1977⟩,⟨Z2866,Z6799,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z345 4),Z4150,Z7825,(R u4 Z345 4)⟩,⟨Z1172,(R Z4993 u102 102),Z1172,Z1172⟩,⟨Z2173,(R (R Z5788 u126 126) u127 127),Z2173,Z2173⟩,⟨(R u124 Z3098 124),Z6944,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4498 u102 102) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1364 u31 31),(R Z5164 u127 127),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2368,(R Z6193 u30 30),Z2368,Z2368⟩,⟨Z3473,(R (R Z7134 u30 30) u111 111),Z3473,Z3473⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4750 u78 78) u127 127),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1770,(R Z5388 u126 126),Z1770,Z1770⟩,⟨Z2672,(R Z6546 u30 30),Z2672,Z2672⟩,⟨Z3689,Z7421,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7453 u31 31),(R u1 Z17 1)⟩,⟨Z895,(R (R Z4780 u78 78) u120 120),Z895,Z895⟩,⟨Z1817,(R (R (R Z5450 u91 91) u102 102) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2729 53),(R Z6642 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4009 u78 78),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u65 Z207 65)⟩,⟨Z1088,(R (R Z4897 u78 78) u127 127),Z1088,Z1088⟩,⟨(R Z2027 u111 111),(R (R Z5671 u102 102) u127 127),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2937 121),(R Z6840 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5028 u127 127),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩,⟨⟨Z595,(R Z4586 u127 127),Z595,Z595⟩,⟨(R u77 Z1481 77),(R Z5234 u127 127),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6334,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,Z7194,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,Z7490,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4802 u78 78) u91 91),Z940,Z940⟩,⟨(R u68 Z1857 68),(R (R Z5479 u91 91) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z6724,Z2753,Z2753⟩⟩,⟨⟨(R Z275 u78 78),Z4050,(R Z7771 u31 31),(R Z275 u78 78)⟩,⟨Z1117,Z4928,Z1117,Z1117⟩,⟨(R u57 Z2091 57),(R Z5713 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2980 121),(R Z6866 u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z464,(R Z4350 u91 91),Z464,Z464⟩,⟨Z1296,(R (R Z5090 u91 91) u102 102),Z1296,Z1296⟩,⟨Z2242,(R Z6018 u111 111),Z2242,Z2242⟩,⟨Z3384,Z7071,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4694 u120 120),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5305 u126 126),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2600,Z6418,Z2600,Z2600⟩,⟨Z3613,(R Z7250 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3861,(R (R Z7643 u30 30) u31 31),(R u4 Z148 4)⟩,⟨(R u4 Z982 4),(R (R Z4838 u78 78) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1926,(R Z5527 u102 102),Z1926,Z1926⟩,⟨(R u53 Z2809 53),Z6758,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z323,(R Z4106 u120 120),(R Z7805 u111 111),Z323⟩,⟨Z1136,(R Z4957 u91 91),Z1136,Z1136⟩,⟨Z2149,(R (R Z5752 u126 126) u127 127),Z2149,Z2149⟩,⟨(R u124 Z3086 124),Z6910,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z517,(R Z4414 u126 126),Z517,Z517⟩,⟨Z1330,(R (R Z5136 u102 102) u126 126),Z1330,Z1330⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6110,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3439,(R Z7115 u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u77 Z742 77),(R Z4734 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1734,(R Z5354 u102 102),Z1734,Z1734⟩,⟨Z2647,Z6502,Z2647,Z2647⟩,⟨Z3647,(R Z7280 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,Z7669,(R u68 Z166 68)⟩,⟨Z1023,(R Z4862 u78 78),Z1023,Z1023⟩,⟨Z1984,(R Z5573 u120 120),Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z6818,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4175 u120 120),(R Z7837 u111 111),(R u4 Z352 4)⟩,⟨Z1179,(R (R Z5000 u102 102) u126 126),Z1179,Z1179⟩,⟨Z2178,(R Z5806 u127 127),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6972 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4512 u102 102) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),(R Z5186 u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2420,Z6206,Z2420,Z2420⟩,⟨Z3493,(R Z7140 u31 31),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z814 1),(R Z4758 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5408 u120 120),Z1788,Z1788⟩,⟨(R Z2690 u60 60),(R Z6554 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3696,Z7428,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R (R Z7458 u31 31) u111 111),(R u65 Z24 65)⟩,⟨Z903,(R Z4785 u78 78),Z903,Z903⟩,⟨(R u4 Z1827 4),(R Z5455 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6666,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4016 u78 78),(R (R Z7745 u30 30) u111 111),(R u65 Z214 65)⟩,⟨(R Z1101 u30 30),(R Z4906 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2033,(R (R Z5678 u102 102) u126 126),Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R Z6844 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4310 u127 127),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1235,(R Z5046 u127 127),Z1235,Z1235⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨Z3351,(R Z7028 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4605 u120 120),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1531,(R Z5252 u102 102),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6354,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7198,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,Z7507,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R (R Z4808 u78 78) u91 91),Z950,Z950⟩,⟨(R u68 Z1863 68),(R (R Z5497 u91 91) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z6736,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4064 u91 91),(R (R Z7779 u31 31) u111 111),(R (R Z280 u78 78) u102 102)⟩,⟨Z1121,(R Z4937 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),Z6884,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4366 u91 91) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1311 u30 30),(R (R Z5100 u91 91) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2264 u48 48),Z6046,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3412,Z7077,Z3412,Z3412⟩⟩,⟨⟨Z714,(R Z4708 u127 127),Z714,Z714⟩,⟨(R u1 Z1663 1),(R (R Z5312 u126 126) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6450,Z2607,Z2607⟩,⟨Z3617,(R (R Z7254 u30 30) u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R Z7647 u30 30),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R (R Z4844 u78 78) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z5532,Z1939,Z1939⟩,⟨(R u53 Z2819 53),Z6782,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,(R Z4115 u126 126),Z7810,Z330⟩,⟨Z1157,(R (R Z4965 u91 91) u127 127),Z1157,Z1157⟩,⟨Z2157,(R Z5759 u126 126),Z2157,Z2157⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6934,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z532,(R Z4419 u127 127),Z532,Z532⟩,⟨Z1336,(R Z5147 u127 127),Z1336,Z1336⟩,⟨(R u109 (R u77 Z2328 77) 109),Z6138,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3458,Z7124,Z3458,Z3458⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4739 u78 78) u102 102),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1746,Z5363,Z1746,Z1746⟩,⟨Z2660,Z6526,Z2660,Z2660⟩,⟨Z3672,(R Z7290 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3978 u78 78),(R Z7690 u30 30),(R u68 Z170 68)⟩,⟨(R u53 Z1033 53),(R (R Z4867 u78 78) u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1998,(R Z5579 u126 126),Z1998,Z1998⟩,⟨(R u57 Z2918 57),Z6822,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4188 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1183,(R Z5008 u120 120),Z1183,Z1183⟩,⟨Z2183,(R (R Z5813 u120 120) u127 127),Z2183,Z2183⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6983 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4538 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),(R Z5196 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2491 112),(R Z6222 u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4764 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,(R (R Z5417 u126 126) u127 127),Z1793,Z1793⟩,⟨(R u124 Z2700 124),(R Z6570 u31 31),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3719,Z7438,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R Z7445 u30 30),(R u1 Z9 1)⟩,⟨Z873,(R Z4770 u78 78),Z873,Z873⟩,⟨Z1803,(R Z5426 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2721 53),Z6606,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z175,(R (R Z3991 u78 78) u91 91),Z7708,Z175⟩,⟨(R u117 Z1058 117),(R (R Z4875 u78 78) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,(R (R Z5659 u102 102) u120 120),Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z6829 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4245 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1197 32),Z5016,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2188,(R (R Z5859 u120 120) u127 127),Z2188,Z2188⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7002 u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4556,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R Z5218 u91 91) u120 120),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6309 u30 30),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3530,(R Z7160 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R Z7471 u111 111),(R u65 Z30 65)⟩,⟨Z915,(R Z4793 u78 78),Z915,Z915⟩,⟨(R u4 Z1836 4),(R Z5464 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6713,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z242,(R (R Z4036 u78 78) u120 120),(R Z7755 u30 30),Z242⟩,⟨Z1107,(R Z4917 u120 120),Z1107,Z1107⟩,⟨(R Z2055 u48 48),(R (R Z5698 u102 102) u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2953 57),(R Z6851 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,(R Z4326 u91 91),Z440,Z440⟩,⟨(R u57 Z1251 57),(R (R Z5053 u120 120) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2235,(R Z5990 u30 30),Z2235,Z2235⟩,⟨Z3359,(R Z7043 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z4620 u127 127),Z663,Z663⟩,⟨Z1593,(R Z5273 u120 120),Z1593,Z1593⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3583,(R Z7228 u30 30),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,Z7542,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R Z4815 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1881 53),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2762 53),Z6743,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z302,Z4080,(R Z7792 u31 31),Z302⟩,⟨Z1126,(R Z4948 u120 120),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5739 u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3015 57),Z6895,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z493,Z4377,Z493,Z493⟩,⟨Z1319,(R Z5111 u120 120),Z1319,Z1319⟩,⟨(R u112 Z2269 112),(R Z6066 u31 31),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3420,(R Z7097 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R (R Z4719 u120 120) u127 127),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨(R u65 Z1700 65),(R (R Z5326 u91 91) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6462,Z2623,Z2623⟩,⟨Z3635,(R Z7261 u31 31),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R Z7654 u31 31),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z4850 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,Z5545,Z1948,Z1948⟩,⟨(R u117 Z2845 117),Z6788,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4130 u91 91),Z7821,(R u4 Z339 4)⟩,⟨Z1163,(R Z4978 u127 127),Z1163,Z1163⟩,⟨Z2164,(R Z5782 u127 127),Z2164,Z2164⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6940,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4480 u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1343,Z5160,Z1343,Z1343⟩,⟨Z2365,Z6162,Z2365,Z2365⟩,⟨Z3470,(R Z7131 u30 30),Z3470,Z3470⟩⟩,⟨⟨(R u32 Z770 32),(R Z4746 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1763 u102 102),(R Z5378 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2667,(R Z6541 u30 30),Z2667,Z2667⟩,⟨Z3683,Z7412,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R Z7449 u30 30),(R u1 Z14 1)⟩,⟨Z887,(R Z4775 u78 78),Z887,Z887⟩,⟨Z1814,(R (R Z5444 u91 91) u102 102),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6622,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4002 u78 78) u102 102),(R (R Z7735 u30 30) u31 31),(R u1 Z188 1)⟩,⟨(R u117 Z1067 117),(R (R Z4893 u78 78) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),(R Z5666 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2933 121),Z6835,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4254 u91 91),Z387,Z387⟩,⟨Z1209,Z5023,Z1209,Z1209⟩,⟨Z2198,(R (R Z5868 u126 126) u127 127),Z2198,Z2198⟩,⟨Z3319,Z7009,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z589 68),(R Z4576 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,Z5225,Z1474,Z1474⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6322,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3539,Z7191,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7480 u111 111),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4798 u78 78) u127 127),Z926,Z926⟩,⟨(R u68 Z1851 68),(R Z5475 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z6721 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z250,(R (R Z4046 u78 78) u127 127),(R Z7761 u30 30),Z250⟩,⟨Z1114,(R Z4922 u91 91),Z1114,Z1114⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z5704 u102 102) u120 120) u127 127),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6859,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z459,(R Z4345 u91 91),Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5072 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨Z3378,Z7049,Z3378,Z3378⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),(R Z4690 u127 127),(R (R Z673 u13 13) u30 30),(R (R Z673 u13 13) u30 30)⟩,⟨(R u32 Z1623 32),(R Z5301 u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,(R Z6409 u30 30),Z2585,Z2585⟩,⟨Z3593,Z7243,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R Z7595 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4822 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5522 u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2806,(R Z6754 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z316,Z4097,Z7801,Z316⟩,⟨Z1130,(R (R Z4954 u91 91) u102 102),Z1130,Z1130⟩,⟨Z2143,(R Z5746 u127 127),Z2143,Z2143⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6907 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z512,(R Z4407 u120 120),Z512,Z512⟩,⟨Z1326,(R Z5128 u102 102),Z1326,Z1326⟩,⟨(R u112 Z2275 112),Z6082,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3427,Z7112,Z3427,Z3427⟩⟩,⟨⟨Z736,(R (R Z4731 u126 126) u127 127),Z736,Z736⟩,⟨Z1718,(R Z5338 u126 126),Z1718,Z1718⟩,⟨Z2639,(R Z6493 u30 30),Z2639,Z2639⟩,⟨Z3642,Z7274,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R Z7658 u31 31),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R (R Z4857 u78 78) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1979,(R Z5555 u120 120),Z1979,Z1979⟩,⟨Z2878,Z6801,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4168,(R Z7827 u111 111),(R u4 Z346 4)⟩,⟨Z1176,(R Z4996 u102 102),Z1176,Z1176⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨(R u124 Z3102 124),(R Z6950 u31 31),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4505 u102 102) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1366 u31 31),(R Z5179 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u112 (R u109 Z2375 109) 112),(R Z6194 u30 30),(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3475,(R Z7135 u30 30),Z3475,Z3475⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4753 u78 78) u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1776,(R Z5389 u127 127),Z1776,Z1776⟩,⟨Z2673,(R Z6549 u30 30),Z2673,Z2673⟩,⟨Z3690,(R Z7424 u30 30),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R Z7455 u31 31),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4782 u78 78) u126 126),Z897,Z897⟩,⟨Z1818,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1818,Z1818⟩,⟨(R u53 Z2731 53),Z6646,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4010 u78 78),(R (R Z7739 u30 30) u31 31),(R u65 Z208 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2028 u111 111),(R Z5674 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6841 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4298 u120 120),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5042,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2210,Z5958,Z2210,Z2210⟩,⟨Z3337,Z7018,Z3337,Z3337⟩⟩,⟨⟨(R u77 Z637 77),(R Z4587 u127 127),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u77 Z1485 77),(R Z5247 u102 102),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6338 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3563,Z7195,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,Z7499,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R Z4803 u78 78) u91 91),Z941,Z941⟩,⟨(R u68 Z1859 68),(R (R Z5480 u91 91) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z6725,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4056,(R Z7772 u31 31),(R (R Z276 u78 78) u102 102)⟩,⟨Z1118,(R Z4933 u120 120),Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5715 u126 126),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2981 121),(R Z6871 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z466,(R (R Z4354 u91 91) u120 120),Z466,Z466⟩,⟨Z1302,(R Z5093 u91 91),Z1302,Z1302⟩,⟨Z2244,Z6022,Z2244,Z2244⟩,⟨Z3385,(R Z7072 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4701 u126 126),Z705,Z705⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5306 u127 127),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2601,Z6422,Z2601,Z2601⟩,⟨Z3614,(R Z7251 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R Z7644 u30 30),(R u4 Z150 4)⟩,⟨(R u4 Z984 4),(R (R Z4839 u78 78) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1928,(R (R Z5528 u102 102) u120 120),Z1928,Z1928⟩,⟨(R u53 Z2810 53),Z6760,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z327,(R Z4108 u120 120),Z7806,Z327⟩,⟨(R Z1151 u31 31),(R Z4960 u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2150,Z5755,Z2150,Z2150⟩,⟨(R u124 Z3087 124),Z6912,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z518,(R Z4416 u126 126),Z518,Z518⟩,⟨Z1331,(R (R Z5137 u102 102) u127 127),Z1331,Z1331⟩,⟨(R u112 Z2281 112),(R Z6129 u30 30),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3451,(R Z7118 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R u77 Z743 77),(R Z4735 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1735,(R (R Z5359 u102 102) u120 120),Z1735,Z1735⟩,⟨Z2648,Z6506,Z2648,Z2648⟩,⟨Z3649,Z7283,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3967 u126 126),(R Z7670 u111 111),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R Z4863 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R Z5575 u126 126),Z1986,Z1986⟩,⟨(R u57 Z2914 57),(R Z6819 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4181 u126 126),(R Z7843 u111 111),(R u4 Z353 4)⟩,⟨Z1180,(R (R Z5001 u102 102) u127 127),Z1180,Z1180⟩,⟨Z2180,(R Z5807 u120 120),Z2180,Z2180⟩,⟨(R Z3179 u64 64),(R Z6973 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4517,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),(R (R Z5188 u120 120) u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2421,Z6210,Z2421,Z2421⟩,⟨Z3495,(R Z7141 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z819 1),(R Z4759 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1789,(R Z5411 u127 127),Z1789,Z1789⟩,⟨(R Z2691 u60 60),(R (R Z6557 u30 30) u111 111),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3710,(R Z7431 u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R Z7459 u31 31),(R u65 Z25 65)⟩,⟨Z908,(R (R Z4787 u78 78) u102 102),Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z5458 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6674,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4028 u78 78),(R Z7749 u30 30),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1102 u30 30),(R Z4909 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2040,(R (R Z5679 u102 102) u127 127),Z2040,Z2040⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6845 u30 30) u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4312 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5047 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨Z3352,(R Z7031 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4606 u120 120),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5253 u102 102),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R Z7199 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,Z7508,(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R (R (R Z4809 u78 78) u91 91) u120 120),Z956,Z956⟩,⟨(R u68 Z1864 68),(R (R Z5498 u91 91) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6737,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4073 u102 102),(R Z7783 u31 31),Z281⟩,⟨Z1122,(R Z4940 u102 102),Z1122,Z1122⟩,⟨(R u121 Z2119 121),(R Z5721 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),Z6886,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4368 u91 91) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1312,(R (R Z5101 u91 91) u127 127),Z1312,Z1312⟩,⟨(R (R Z2265 u48 48) u60 60),Z6050,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3413,(R Z7079 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z723,(R (R Z4713 u120 120) u126 126),Z723,Z723⟩,⟨(R u65 Z1689 65),(R Z5318 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z6453 u30 30),Z2608,Z2608⟩,⟨Z3619,(R Z7257 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R Z7648 u30 30),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4845 u78 78) u102 102) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z5538 u120 120),Z1942,Z1942⟩,⟨(R u53 Z2820 53),(R Z6783 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z332,(R Z4116 u126 126),(R Z7812 u111 111),Z332⟩,⟨Z1158,(R Z4967 u102 102),Z1158,Z1158⟩,⟨Z2159,(R Z5760 u127 127),Z2159,Z2159⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6935,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4469 u102 102),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1337,Z5148,Z1337,Z1337⟩,⟨(R u109 (R u77 Z2330 77) 109),Z6142,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3462,(R Z7125 u111 111),Z3462,Z3462⟩⟩,⟨⟨Z758,(R Z4740 u78 78),Z758,Z758⟩,⟨Z1752,(R Z5369 u120 120),Z1752,Z1752⟩,⟨Z2661,(R (R Z6533 u30 30) u31 31),Z2661,Z2661⟩,⟨Z3674,Z7398,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3980 u78 78),(R Z7693 u30 30),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R Z4870 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2000,(R Z5580 u127 127),Z2000,Z2000⟩,⟨(R u57 Z2920 57),Z6823,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4194 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1184 32),(R Z5010 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2184,(R (R Z5816 u126 126) u127 127),Z2184,Z2184⟩,⟨(R Z3183 u30 30),Z6990,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z569,(R Z4545 u126 126),Z569,Z569⟩,⟨(R u124 Z1436 124),(R Z5207 u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6294,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3501,Z7148,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4766 u78 78) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,(R (R Z5419 u91 91) u102 102),Z1796,Z1796⟩,⟨(R u124 Z2701 124),(R Z6578 u31 31),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3721,Z7439,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31983 ok31983)
