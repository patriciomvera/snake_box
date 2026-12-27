import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 17046683732) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1022424877619511318) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 140748494700580) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646761) (lf 11678048302) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 98964100251700) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 124809066627110) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 7674737355146901635140) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 102263507845178) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 117655797940308) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520908) (lf 138003206504528) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 14093884496544902398014)) (node (node (lf 87971266199692) (lf 1144040758250029158) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 9372081028500401651824) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 7231862348601457147924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457315))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 11879669901) (lf 15033204832) (lf 11879669901) (lf 11879669901)) (node (lf 14027382927) (lf 124809066528794) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 999917875672891430) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 15033491552) (lf 11476885643) (lf 11476885643)) (node (lf 1466531) (lf 9371981916323250487348) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 1022424879901212728) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566549) (lf 1044957173837004894) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 117656804573268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 1144040757645852756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332689952801) (lf 138003609256030) (lf 53332689952801) (lf 53332689952801)) (lf 1157564759124345056)) (node (node (lf 1843361) (lf 123156980039726) (lf 1843361) (lf 1843361)) (node (lf 12027736542807803314182) (lf 1022424876948422668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 140752253517844) (lf 66527500738633) (lf 66527500738633)) (lf 3309873))) (node (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 25841409253391) (lf 138554572243056) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1022431475360464928) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1153043562209460272) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1215997189231337478) (lf 17046741118) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 99517816152213) (lf 1035930175722520634) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 16846094396) (lf 123709622509721) (lf 123709622509721)) (lf 2089207)) (node (node (lf 3825475609) (lf 1035945571099918422) (lf 3825475609) (lf 3825475609)) (node (lf 1564847) (lf 8486511200076538052698) (lf 1564847) (lf 1564847)) (node (lf 123709890961569) (lf 140746884087820) (lf 123709890961569) (lf 123709890961569)) (lf 3195149)) (node (node (lf 810740302977712260) (lf 12080578612) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 1022424877082640398) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 1153011674895384602) (lf 892971) (lf 892971)) (lf 3277117))) (node (node (node (lf 598041) (lf 3375485) (lf 598041) (lf 598041)) (node (lf 7010555477762724118670) (lf 981880382990008366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 124805576097828) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 140750776483900) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 837768495663366196) (lf 10805715087) (lf 10805715087)) (node (lf 12013854871) (lf 981896877006602316) (lf 12013854871) (lf 12013854871)) (node (lf 122610379350171) (lf 138003474792510) (lf 122610379350171) (lf 122610379350171)) (lf 2056379)) (node (node (lf 12550627475) (lf 126452897726564) (lf 12550627475) (lf 12550627475)) (node (lf 104465954111648) (lf 9298194964217533874272) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859779) (lf 1153022669206519822) (lf 1859779) (lf 1859779)) (lf 3326229)) (node (node (lf 7046766631) (lf 119860458373196) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 1022424877485293588) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 7305793446681575456800) (lf 2056431) (lf 2056431)) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 126458199326806) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301325) (lf 124809066496022) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 140751985213476) (lf 2072813) (lf 2072813))) (node (node (lf 1812045835) (lf 12483338298) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 8265123228703135580212) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 140748629237798) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 1153049061109858372) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 1008918475777507404) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 119854821228628) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 1044959922079203408) (lf 69825498701911) (lf 69825498701911)) (lf 141304358756543)) (node (node (lf 120957017686156) (lf 138547525812344) (lf 120957017686156) (lf 120957017686156)) (node (lf 46734412161093) (lf 1022398488668962828) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 1153012774004375572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 15906250893) (lf 138553498501216) (lf 15906250893) (lf 15906250893)) (node (lf 16040845511) (lf 1022407286104293408) (lf 16040845511) (lf 16040845511)) (node (lf 2089199) (lf 140749300006960) (lf 2089199) (lf 2089199))) (node (node (lf 1206973497100812292) (lf 15436144742) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1130525564609478712) (lf 122610110881943) (lf 122610110881943)) (lf 7852433461)) (node (node (lf 1252047977019793414) (lf 126452897726548) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1126004372998013082) (lf 1144052852273938516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556703776) (lf 1044959923018727518) (lf 193520556703776) (lf 193520556703776)) (lf 3260675)) (node (node (lf 87650737709102135901454371) (lf 11677925422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14430052551) (lf 124809066414092) (lf 14430052551) (lf 14430052551)) (node (lf 108807456308923179341512744) (lf 1153012774138593302) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211577))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 139654889193596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078722576) (lf 138003206111264) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 140749836877880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 918829990421299246) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 1144016568390189114) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374549144) (lf 122052435230780) (lf 119311374549144) (lf 119311374549144)) (lf 66528440295481)) (node (node (lf 14563877015) (lf 1144031962157006934) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 1080983764853358682) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 1153049057351761932) (lf 141302345441489) (lf 141302345441489)) (lf 3326221)) (node (node (lf 10847144904496058220550) (lf 12482936890) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 124809334865934) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 1153025968546758682) (lf 909355) (lf 909355)) (lf 3359043))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 1035923578652753966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353681) (lf 124809066610724) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 17181638716) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 11879456909) (lf 11879456909)) (node (lf 855785096216887446) (lf 1035940071327170636) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029675162) (lf 1022425980218163268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1711436586065756220)) (node (node (lf 14698373275) (lf 131950455947364) (lf 14698373275) (lf 14698373275)) (node (lf 1153025970560958624) (lf 1080990361923141732) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 107598678076773038304280644) (lf 1153029266276384782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277079)) (node (node (lf 3825606697) (lf 131955086458956) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 124809334915092) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1153035864554209312) (lf 1859755) (lf 1859755)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1532075) (lf 139652339056726) (lf 1532075) (lf 1532075)) (node (lf 8117504253868195217548) (lf 140752723296278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 8560118003799113007142) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033385995) (lf 1089620) (lf 5033385995) (lf 5033385995)) (node (lf 3959857203) (lf 9298167918430513791028) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650685190164) (lf 1022424879364341808) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1728691) (lf 140751985492038) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122323) (lf 1035940073541779532) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638710399003) (lf 1080987063388209236) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321435) (lf 124809469689950) (lf 15101321435) (lf 15101321435)) (lf 9408965512754617893054)) (node (node (lf 158336117121048) (lf 1144052852273938439) (lf 158336117121048) (lf 158336117121048)) (node (lf 97926681079912863791333380) (lf 1130491476795719692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 8560117993903508357140) (lf 66528037642343) (lf 66528037642343)) (lf 3260711))) (node (node (node (lf 172037) (lf 3342697) (lf 172037) (lf 172037)) (node (lf 1062946280492531852) (lf 983140) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071971074081079438) (lf 1022418281220735008) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856913489) (lf 1153029268558086192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155211) (lf 16107233392) (lf 1155211) (lf 1155211)) (node (lf 33538930286613) (lf 963872580610719802) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 107758783856700) (lf 135804116066455) (lf 135804116066455)) (lf 8523817079)) (node (node (lf 14429642899) (lf 138547525812308) (lf 14429642899) (lf 14429642899)) (node (lf 173726931304500) (lf 9371927891819419615318) (lf 173726931304500) (lf 173726931304500)) (node (lf 123710025212065) (lf 1152999579327774732) (lf 123710025212065) (lf 123710025212065)) (lf 3383707)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 140752723214348) (lf 15503777987) (lf 15503777987)) (node (lf 131957033582760) (lf 1153025968278323222) (lf 131957033582760) (lf 131957033582760)) (lf 3326265))) (node (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 97318524510351) (lf 8265060175009817395246) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948557) (lf 1130525562998865952) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 8560226100085774745656) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957263) (lf 95666437914670) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 112156897607756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905947) (lf 17180680252) (lf 52232909905947) (lf 52232909905947)) (lf 1693419988130267192)) (node (node (lf 12416458905) (lf 1035947770123173978) (lf 12416458905) (lf 12416458905)) (node (lf 17248542905) (lf 9371981937213971415130) (lf 17248542905) (lf 17248542905)) (node (lf 9445746397716005191840) (lf 6493974567954688507918) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260687)) (node (node (lf 11745419427) (lf 12483067962) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 1130491477332590612) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 1153011675298037792) (lf 614443) (lf 614443)) (lf 3293509))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 1369155862660497424) (lf 8855473078959908634670) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6107603027) (lf 140752723410980) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1153029269497610302) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 98964972961844) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287171734) (lf 8855473095452583051340) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123709890977997) (lf 1022439174357893188) (lf 123709890977997) (lf 123709890977997)) (lf 1153060609606975724)) (node (node (lf 14832378011) (lf 139646433263623) (lf 14832378011) (lf 14832378011)) (node (lf 5033746499) (lf 1144046255204073572) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 1044953870336065550) (lf 65428391796839) (lf 65428391796839)) (lf 3195163)) (node (node (lf 11879653543) (lf 14362001492) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 1022401787874983958) (lf 1663115) (lf 1663115)) (node (lf 9224444023323630321834) (lf 1153012775078117412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375445)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 131956025983066) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 124804905009178) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 1153030367398641702) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 14630821978) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 98964100382772) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672326) (lf 1044959919931719728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131109) (lf 1153049061915164752) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182981059645284720644) (lf 112159112495180) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576115739) (lf 8053882964) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114587355) (lf 17181728984) (lf 17114587355) (lf 17114587355)) (lf 17249067233)) (node (node (lf 1319065) (lf 112161863598126) (lf 1319065) (lf 1319065)) (node (lf 112163408068740) (lf 1022418279878557708) (lf 112163408068740) (lf 112163408068740)) (node (lf 66527500754985) (lf 140747420958740) (lf 66527500754985) (lf 66527500754985)) (lf 3457327))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 15436021862) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 137999447195680) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 120960776011824) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1679501) (lf 16912523388) (lf 1679501) (lf 1679501)) (node (lf 93091568025198314593337364) (lf 981886980059775034) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 124808529051708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800663)) (node (node (lf 2214797335) (lf 981902375571374166) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 1035945568885309526) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490641) (lf 1153018271025725452) (lf 141302345490641) (lf 141302345490641)) (lf 3260681)) (node (node (lf 88255274414891845003001860) (lf 123157382692916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1022407284896333838) (lf 1646665) (lf 1646665)) (node (lf 131957033337000) (lf 999917874599149590) (lf 131957033337000) (lf 131957033337000)) (lf 3473723))) (node (node (node (lf 204817) (lf 3473785) (lf 204817) (lf 204817)) (node (lf 131404458762415) (lf 1008901980485746734) (lf 131404458762415) (lf 131404458762415)) (node (lf 16175079633) (lf 140754333990944) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 140752253812792) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288604689) (lf 1135002772535476270) (lf 3288604689) (lf 3288604689)) (node (lf 12819308695) (lf 1144026463994544204) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002650) (lf 1022431477373730878) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1007675)) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416589985) (lf 1035951066443448416) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 7305658328797149446158) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022418280415428628) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 1153018272367902752) (lf 2056429) (lf 2056429)) (lf 3227975))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 1450159) (lf 837768493448773684) (lf 1450159) (lf 1450159)) (node (lf 6107586627) (lf 124805710315558) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 140751985426494) (lf 2007267) (lf 2007267))) (node (node (lf 3422724115) (lf 102263507550266) (lf 3422724115) (lf 3422724115)) (node (lf 1405154423310975000) (lf 9372026965513663807564) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353243) (lf 124809335324742) (lf 16980353243) (lf 16980353243)) (lf 2089087)) (node (node (lf 10805747853) (lf 1135033558995271782) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 9372026979807314968678) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 6051252713483388846100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244321)) (node (node (lf 12416524453) (lf 15435874388) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1022418280549646358) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 7674674287159932289060) (lf 7584194637) (lf 7584194637)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1022425977131155478) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 1153025969217847332) (lf 16175177933) (lf 16175177933))) (node (node (lf 7379454317793767374980) (lf 12080021509) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450153) (lf 8043744285419708792884) (lf 1450153) (lf 1450153)) (node (lf 14698569923) (lf 124809335062566) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8560181070686570725444) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 963882479503720524) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1144031961552699476) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 124809335406672) (lf 1826911) (lf 1826911)) (lf 14093884496544365527102)) (node (node (lf 120957017735316) (lf 1135039056553410672) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412128323) (lf 1144052852273938552) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394278) (lf 7674584206371291693076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178789))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 11476967565) (lf 126458870415456) (lf 11476967565) (lf 11476967565)) (node (lf 16040845521) (lf 138003206062106) (lf 16040845521) (lf 16040845521)) (node (lf 17114718439) (lf 140751985229862) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 15435874309) (lf 13624369291) (lf 13624369291)) (node (lf 1466515) (lf 1080962874669400116) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 1130517868027969592) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 140752388292702) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 119855827861588) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 131949449314388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556818512) (lf 127558584336488) (lf 193520556818512) (lf 193520556818512)) (lf 3162371)) (node (node (lf 15100813465) (lf 11677761582) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1022425976460066828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 1153006177068728342) (lf 66527500738601) (lf 66527500738601)) (lf 3424565))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 139654083887216) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 1130517866417356832) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 1153049059767681072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11745239183) (lf 17046683655) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 1080966172667314234) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 14764761148) (lf 123159866687688) (lf 123159866687688)) (lf 16577781975)) (node (node (lf 10268893333) (lf 1080981567373705302) (lf 10268893333) (lf 10268893333)) (node (lf 2089151) (lf 8855446081551400173658) (lf 2089151) (lf 2089151)) (node (lf 141302345474257) (lf 1153025967607234572) (lf 141302345474257) (lf 141302345474257)) (lf 3244301)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1022425976594284558) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1153018271965249562) (lf 909411) (lf 909411)) (lf 3309885))) (node (node (node (lf 598057) (lf 3391869) (lf 598057) (lf 598057)) (node (lf 8781505959783715651750) (lf 8855419035764380090414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 1022424878559035428) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 118761215098940) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 918833288956182580) (lf 11879456911) (lf 11879456911)) (node (lf 12819161239) (lf 9371927886321861476428) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 1130525565012131902) (lf 122610245066907) (lf 122610245066907)) (lf 2072701)) (node (node (lf 14698111123) (lf 131948912345093) (lf 14698111123) (lf 14698111123)) (node (lf 140750240546992) (lf 9371981940512506298464) (lf 140750240546992) (lf 140750240546992)) (node (lf 1859747) (lf 118756785750030) (lf 1859747) (lf 1859747)) (lf 3162391)) (node (node (lf 3288670245) (lf 123158993305676) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1022431474555158548) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 8560172043696106668064) (lf 1958091) (lf 1958091)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 3959775243) (lf 131955757547606) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 124809334931478) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 6789194543922755797030) (lf 1941709) (lf 1941709))) (node (node (lf 1812062219) (lf 12483354682) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 8855419039062914973748) (lf 16174686377) (lf 16174686377)) (node (lf 1531287650685304900) (lf 140752723427366) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056371) (lf 972891882009526342) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 112159112331340) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1144034160575987796) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 140752723771472) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099734106334)) (node (node (lf 1318945) (lf 139646903238776) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1022399588180606988) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 7231916391796985692180) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 15906152589) (lf 139653010145376) (lf 15906152589) (lf 15906152589)) (node (lf 14966907023) (lf 1022408385615937568) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 1153025970023153712) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 16107044869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 8265060181606887161914) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 1044959920468590648) (lf 119311441649815) (lf 119311441649815)) (lf 16980549813)) (node (node (lf 1252047976952643590) (lf 131950321729620) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126002723126591642) (lf 8265123247394833252438) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212121) (lf 140752723886174) (lf 123710025212121) (lf 123710025212121)) (lf 3326211)) (node (node (lf 11208532131) (lf 138550143057966) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 124809334849548) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 1153018271696814102) (lf 132506789404873) (lf 132506789404873)) (lf 3227961))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 91277957880799342247591950) (lf 8264952088618760306734) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901350691461164236816) (lf 124809335013408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347153) (lf 972881985465204792) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1140973581) (lf 95666437783598) (lf 1140973581) (lf 1140973581)) (node (lf 828761849185206420) (lf 9372080998813587701818) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008925627905540248) (lf 138003608223804) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1693419988264583272)) (node (node (lf 10805780629) (lf 1008926172358901850) (lf 10805780629) (lf 10805780629)) (node (lf 17114325167) (lf 119854821310554) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 1153002877996924942) (lf 123709622460577) (lf 123709622460577)) (lf 3162383)) (node (node (lf 10847144907794660253702) (lf 117660227125306) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 1044959917650018318) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 140751985131546) (lf 811083) (lf 811083)) (lf 3178821))) (node (node (node (lf 1384583) (lf 3506557) (lf 1384583) (lf 1384583)) (node (lf 8781505959233624260750) (lf 1080959575597547566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609772716176) (lf 124809335046180) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 17181671484) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1008905281637974068) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287270054) (lf 1080976068271964236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029609626) (lf 1022431477776384068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1711436586065690684)) (node (node (lf 981886983751221386) (lf 9060679780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140749837828256) (lf 126451891093604) (lf 140749837828256) (lf 140749837828256)) (node (lf 107598678076773038304280612) (lf 1153030365788028942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293463)) (node (node (lf 7046832169) (lf 13691191372) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1130525562193559572) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 120960775880736) (lf 2056395) (lf 2056395)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1400971) (lf 123159932829786) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 1022405086678351898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 1153022670817132582) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 1106004) (lf 9597722763) (lf 9597722763)) (node (lf 3959840803) (lf 9371954894725486215220) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 1022431476434206768) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 120960776274000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801155093) (lf 1080976068271767557) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 1144037459110920276) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101321431) (lf 138003609223262) (lf 15101321431) (lf 15101321431)) (lf 141304359002337)) (node (node (lf 158336117121040) (lf 1144052852877934716) (lf 158336117121040) (lf 158336117121040)) (node (lf 97926681115941660810297348) (lf 1022407284762116108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 1153022669609173012) (lf 62129454243913) (lf 62129454243913)) (lf 3309863))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 129754184630412) (lf 16912449636) (lf 129754184630412) (lf 129754184630412)) (node (lf 1071978771065159822) (lf 1130504672277626912) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129722499121) (lf 1153030368069730352) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13758472331) (lf 1089656) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 1008908577555513402) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 124807723647036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147495)) (node (node (lf 963853893275631750) (lf 139646433132549) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 173731159187514) (lf 8486511197877514797142) (lf 173731159187514) (lf 173731159187514)) (node (lf 123710025179345) (lf 1153003977374351372) (lf 123710025179345) (lf 123710025179345)) (lf 3178761)) (node (node (lf 55528894275619) (lf 12080283700) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 140754333827084) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110232232) (lf 1153030366324899862) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359035))) (node (node (node (lf 204807) (lf 3408249) (lf 204807) (lf 204807)) (node (lf 105015240155303) (lf 8855355985369596788782) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1044959918857977888) (lf 14027432081) (lf 14027432081)) (node (lf 141303419117745) (lf 1153035866164822072) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214731789) (lf 1080959577006932014) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 1035940071327039564) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 17181728828) (lf 52232909840411) (lf 52232909840411)) (lf 1024123)) (node (node (lf 14563942553) (lf 1080983766262743130) (lf 14563942553) (lf 14563942553)) (node (lf 12819243169) (lf 9372026973210245202010) (lf 12819243169) (lf 12819243169)) (node (lf 9445746397716005126304) (lf 7674566188674247294990) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293455)) (node (node (lf 15503515811) (lf 126456320278586) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1022407285298987028) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 7674593220167616217120) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342661))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 11216124826914795094032) (lf 1035923579860729902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933443) (lf 1022413883576811558) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 1153030369009254462) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 1035940072535146572) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101305051) (lf 1044959921273897028) (lf 15101305051) (lf 15101305051)) (lf 1153060609606975708)) (node (node (lf 10403094669) (lf 139647037456484) (lf 10403094669) (lf 10403094669)) (node (lf 97322144410151951708749891) (lf 138546787582052) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029942616103) (lf 140751985033230) (lf 61029942616103) (lf 61029942616103)) (lf 3277083)) (node (node (lf 12416524455) (lf 14630469716) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 1022405086409916438) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 6789194542823244169252) (lf 1941613) (lf 1941613)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 14630715482) (lf 12550758563) (lf 12550758563)) (node (lf 14966989003) (lf 1022424877887946778) (lf 14966989003) (lf 14966989003)) (node (lf 16175194343) (lf 972891879862042662) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403045515) (lf 14630838362) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1144013269855141940) (lf 12148170915) (lf 12148170915)) (node (lf 12617996332616565440534) (lf 140754334122032) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121131093) (lf 122060556402782) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876947) (lf 112159246712908) (lf 10268876947) (lf 10268876947)) (node (lf 34638576050203) (lf 139646433263700) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587351) (lf 17181638779) (lf 17114587351) (lf 17114587351)) (lf 17249050865)) (node (node (lf 15100813465) (lf 11677630510) (lf 15100813465) (lf 15100813465)) (node (lf 112163609419908) (lf 76972458213388) (lf 112163609419908) (lf 112163609419908)) (node (lf 66528037642341) (lf 1153025968144105492) (lf 66528037642341) (lf 66528037642341)) (lf 3211569))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 138553901154406) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395977) (lf 1022421579755667488) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 999917876343980080) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 16912449543) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 8855419042361449857082) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 138002668585020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 3825410071) (lf 3825410071)) (node (lf 1564859) (lf 9372026971011221946454) (lf 1564859) (lf 1564859)) (node (lf 123710025113761) (lf 828739301277106188) (lf 123710025113761) (lf 123710025113761)) (lf 3293449)) (node (node (lf 10773348927599102173188) (lf 12080414772) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4899528773) (lf 1022408384407977998) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 999920073622405142) (lf 909421) (lf 909421)) (lf 3522875))) (node (node (node (lf 335889) (lf 3506553) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 1080959575597416494) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206673) (lf 1022408385884373028) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107209818288) (lf 1153043562746331192) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5436088337) (lf 1135002772669693998) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 981896875664425036) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844702937114) (lf 118760007295038) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2072827)) (node (node (lf 50031738707979) (lf 1144034161180262490) (lf 50031738707979) (lf 50031738707979)) (node (lf 17248493745) (lf 1080987063388242016) (lf 17248493745) (lf 17248493745)) (node (lf 811075) (lf 1153012773601722382) (lf 811075) (lf 811075)) (lf 3227925)) (node (node (lf 2751782949) (lf 139650460008506) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 81370504724500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941707) (lf 828750296393383968) (lf 1941707) (lf 1941707)) (lf 3260743))) (node (node (node (lf 1646737) (lf 11677319173) (lf 1646737) (lf 1646737)) (node (lf 16174686383) (lf 8043699249423435006004) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 1022424878693253158) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 140752253861950) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 963872583764852794) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262892568) (lf 1144026463994839116) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 15101305037) (lf 1022439174492110918) (lf 15101305037) (lf 15101305037)) (lf 69826438225983)) (node (node (lf 14832378005) (lf 1144040757645852677) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 1135033558257041510) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 6789122476433113088020) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)) (node (node (lf 15637749925) (lf 16107044948) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 82470016352278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 8560118002699601379364) (lf 8389501029) (lf 8389501029)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1022431474689376278) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974509) (lf 8560172045895129923620) (lf 1974509) (lf 1974509))) (node (node (lf 1138699) (lf 12080685108) (lf 1138699) (lf 1138699)) (node (lf 1450129) (lf 8265105214304626065460) (lf 1450129) (lf 1450129)) (node (lf 14698569875) (lf 1022439172344627238) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 8560226106682844512324) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 981896878013235276) (lf 14161191059) (lf 14161191059)) (node (lf 1515689) (lf 1008926169741606996) (lf 1515689) (lf 1515689)) (node (lf 53332690034775) (lf 138003474939984) (lf 53332690034775) (lf 53332690034775)) (lf 115457101795695841518534718)) (node (node (lf 120957017735308) (lf 1144046255673950320) (lf 120957017735308) (lf 120957017735308)) (node (lf 55530505150531) (lf 16845135932) (lf 55530505150531) (lf 55530505150531)) (node (lf 8781695141208057757862) (lf 8560027921910960783380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 11879620749) (lf 131956428636256) (lf 11879620749) (lf 11879620749)) (node (lf 14966988943) (lf 138003474497562) (lf 14966988943) (lf 14966988943)) (node (lf 1958119) (lf 8560118009296671146032) (lf 1958119) (lf 1958119))) (node (node (lf 7453250302387237781643) (lf 15436128358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1144013269855305780) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 124809066774584) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 140753059381352) (lf 7852564565) (lf 7852564565))) (node (node (lf 1252013892092182534) (lf 8926298196) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 94905178124557991190806554) (lf 1144046255204073556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556818464) (lf 17181728988) (lf 193520556818464) (lf 193520556818464)) (lf 3195139)) (node (node (lf 1335331) (lf 126455514972206) (lf 1335331) (lf 1335331)) (node (lf 12027736550504451858438) (lf 1022431474018287628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642313) (lf 1153009475603660822) (lf 66528037642313) (lf 66528037642313)) (lf 3522869))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 61027123585063) (lf 16912449656) (lf 61027123585063) (lf 61027123585063)) (node (lf 12396644407632368042000) (lf 118757994029088) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419363537) (lf 936849882932019256) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11745222795) (lf 17046757502) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 1144016568390025274) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 15235514428) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2023655)) (node (node (lf 10805780631) (lf 117656804851798) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 9298167939321234718810) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 1153035863212032012) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 10846892702916925472774) (lf 139650057355316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 1022431474152505358) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 1153022670011826202) (lf 1007727) (lf 1007727)) (lf 3350935))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 981880384332185646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 1022425978070679588) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 140751447654460) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 98964972666932) (lf 14026940559) (lf 14026940559)) (node (lf 16577454231) (lf 8486511192379956658252) (lf 16577454231) (lf 16577454231)) (node (lf 122610245001371) (lf 1044959920871243838) (lf 122610245001371) (lf 122610245001371)) (lf 1711436586065756268)) (node (node (lf 12550627467) (lf 131950321729636) (lf 12550627467) (lf 12550627467)) (node (lf 140750240546976) (lf 9298240000213807661152) (lf 140750240546976) (lf 140750240546976)) (node (lf 59930430971941) (lf 140747018305550) (lf 59930430971941) (lf 59930430971941)) (lf 3211543)) (node (node (lf 3825541157) (lf 13691027532) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 1130517865612050452) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 8560181050895361425440) (lf 1958059) (lf 1958059)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 1433771) (lf 14362280022) (lf 1433771) (lf 1433771)) (node (lf 130305886822541) (lf 1130525562327777302) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8560081975002093977638) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 13691297868) (lf 5033287691) (lf 5033287691)) (node (lf 16174686353) (lf 9371927873127721943092) (lf 16174686353) (lf 16174686353)) (node (lf 1531287650685304852) (lf 96763667513392) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1859795) (lf 8560226107782356140102) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 112159246549068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 123152013983828) (lf 1531963) (lf 1531963)) (node (lf 1576312652513886294) (lf 140754334384208) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 9445881521099734106302)) (node (node (lf 158331889188880) (lf 139647037456504) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042086981) (lf 1022401787203895308) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1153018271562596372) (lf 62129454243941) (lf 62129454243941)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768433094796) (lf 15435874404) (lf 96768433094796) (lf 96768433094796)) (node (lf 1071978771065159878) (lf 1022413883174158368) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958063) (lf 7674728336952530599984) (lf 1958063) (lf 1958063))) (node (node (lf 1207006482449645572) (lf 16107217008) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339638579221) (lf 918836585276473402) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631447) (lf 140752723574840) (lf 122609976631447) (lf 122609976631447)) (lf 16913440948)) (node (node (lf 118207768879251) (lf 131950455947348) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 981902373222563926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212113) (lf 140754334498910) (lf 123710025212113) (lf 123710025212113)) (lf 3416479)) (node (node (lf 11476967587) (lf 139649654702126) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1022439170599796748) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1153022669743390742) (lf 132506789404841) (lf 132506789404841)) (lf 3277113))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 9371783754641110941742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 138003474546720) (lf 14027432137) (lf 14027432137)) (node (lf 141303419314385) (lf 1153025970560024632) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214731791) (lf 95666572001326) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319140) (lf 981896874993287244) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159866572952) (lf 127550328954940) (lf 123159866572952) (lf 123159866572952)) (lf 13872496543863466164280)) (node (node (lf 12416393365) (lf 119855693725786) (lf 12416393365) (lf 12416393365)) (node (lf 12819308721) (lf 1144034160576069722) (lf 12819308721) (lf 12819308721)) (node (lf 141302345441441) (lf 1153003977508569102) (lf 141302345441441) (lf 141302345441441)) (lf 3211535)) (node (node (lf 11745435815) (lf 119859250413626) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1022399588717477908) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 6789140497428692369440) (lf 811051) (lf 811051)) (lf 3195205))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 95665565499438) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1022439172210409508) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 140752387293244) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1035926877187244039) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270038) (lf 112158239916108) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224362949183415074970) (lf 124809066872900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14020088513050675347516)) (node (node (lf 10805797013) (lf 139646433263621) (lf 10805797013) (lf 10805797013)) (node (lf 1597507) (lf 1135033558256894052) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1153035863346249742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326231)) (node (node (lf 7046897705) (lf 138552156323916) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 1044959918052671508) (lf 1663171) (lf 1663171)) (node (lf 2056363) (lf 140751985180704) (lf 2056363) (lf 2056363)) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 14630551642) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1130491477735243802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 140748628918310) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 14362386518) (lf 10403029131) (lf 10403029131)) (node (lf 3959840787) (lf 1035926877187637300) (lf 3959840787) (lf 3959840787)) (node (lf 65427317907527) (lf 124809066709040) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007157) (lf 1044953874765250640) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1080976068271767559) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064487963) (lf 126450683117652) (lf 33539064487963) (lf 33539064487963)) (node (lf 17114603743) (lf 127558584303720) (lf 17114603743) (lf 17114603743)) (lf 17249067261)) (node (node (lf 1297089471455625232) (lf 98967723868206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 1022408384273760268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243881) (lf 936830091722719252) (lf 62129454243881) (lf 62129454243881)) (lf 3326247))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 129753781928076) (lf 17046683748) (lf 129753781928076) (lf 129753781928076)) (node (lf 1071978771065127054) (lf 87967574491168) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129454063665) (lf 8560226095687728234544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187981) (lf 1106040) (lf 1187981) (lf 1187981)) (node (lf 33538661720085) (lf 1144016568389894202) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 108858295500860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147479)) (node (node (lf 1253401) (lf 139646433132551) (lf 1253401) (lf 1253401)) (node (lf 173731159187508) (lf 8855446079352376918102) (lf 173731159187508) (lf 173731159187508)) (node (lf 141302345490649) (lf 1153006176397639692) (lf 141302345490649) (lf 141302345490649)) (lf 3211529)) (node (node (lf 10773132748219717271556) (lf 117659824472116) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503909063) (lf 1022405085873045518) (lf 15503909063) (lf 15503909063)) (node (lf 128108541313192) (lf 1153035863883120662) (lf 128108541313192) (lf 128108541313192)) (lf 3391803))) (node (node (node (lf 204805) (lf 3424633) (lf 204805) (lf 204805)) (node (lf 97318524477583) (lf 918829989548884014) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 1130531060557086752) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107210014928) (lf 999917876880851000) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3288473613) (lf 95666438078510) (lf 3288473613) (lf 3288473613)) (node (lf 12416606359) (lf 1080976068271833164) (lf 12416606359) (lf 12416606359)) (node (lf 50033349713947) (lf 17181925436) (lf 50033349713947) (lf 50033349713947)) (lf 1040507)) (node (node (lf 14564139161) (lf 1080983766396960858) (lf 14564139161) (lf 14564139161)) (node (lf 17248542897) (lf 1144034160576233562) (lf 17248542897) (lf 17248542897)) (node (lf 9445746397715736690848) (lf 1153009475066789902) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3326223)) (node (node (lf 15503581351) (lf 131953878499386) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1022408384810631188) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 1153012774809681952) (lf 1958125) (lf 1958125)) (lf 3162439))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 1369155862660448272) (lf 1135002771931463726) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5704933395) (lf 1022418281623388198) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 1153035866567475262) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1144013269854748679) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9371981929517390020684) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 140752723673156) (lf 139103053766861) (lf 139103053766861)) (lf 1153060609606910172)) (node (node (lf 14832328853) (lf 1080990363466727526) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 139646433427556) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127239) (lf 1153049057485979662) (lf 65427989127239) (lf 65427989127239)) (lf 3178785)) (node (node (lf 15637749927) (lf 15033172052) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 1130491477466808342) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 8560081973902582349860) (lf 7584194661) (lf 7584194661)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 138553095848026) (lf 12550758539) (lf 12550758539)) (node (lf 14027415695) (lf 1022431474957811738) (lf 14027415695) (lf 14027415695)) (node (lf 17114734831) (lf 1153035864956862502) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 15033171973) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 8855473082258443518004) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 101161714024504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131061) (lf 127558114541672) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147925139) (lf 1144026464464650316) (lf 12147925139) (lf 12147925139)) (node (lf 32439015923739) (lf 1080990361923141716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621479638) (lf 17181925592) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17249050849)) (node (node (lf 1319057) (lf 117659421818926) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 124803965485068) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 7674728321559367811092) (lf 62129454227529) (lf 62129454227529)) (lf 3244337))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 139653412798566) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1022424878290599968) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 140751985311792) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1215980696489771014) (lf 16912539772) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740197) (lf 9298140900131284402234) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 14496325692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783975)) (node (node (lf 2214797333) (lf 117656804687958) (lf 2214797333) (lf 2214797333)) (node (lf 12819325103) (lf 1135024762164019286) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 1153022669072302092) (lf 123709890961617) (lf 123709890961617)) (lf 3326217)) (node (node (lf 12148056227) (lf 126455917625396) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 1022413881966198798) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 140752253534230) (lf 893027) (lf 893027)) (lf 3195197))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 95665565368366) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948497) (lf 1022418281489170468) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 1153049060304551992) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5436219409) (lf 1144009971790233646) (lf 5436219409) (lf 5436219409)) (node (lf 16577405079) (lf 8486484170782192386124) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388194831515674) (lf 124809066823742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2089211)) (node (node (lf 1270046982567772170) (lf 123154362826848) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17248493729) (lf 1135030259721994336) (lf 17248493729) (lf 17248493729)) (node (lf 811043) (lf 7674638246268285353998) (lf 811043) (lf 811043)) (lf 3277077)) (node (node (lf 3288670247) (lf 13690896460) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 124804502355988) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 1153022670414479392) (lf 1941675) (lf 1941675)) (lf 3293511))) (node (node (node (lf 1384601) (lf 11678031918) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 8265060178308352278580) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1022425978204897318) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 1153043563148984382) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 102263507681338) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058262794264) (lf 9372081008709192351820) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980386013) (lf 1044959921408114758) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902529118)) (node (node (lf 14832377997) (lf 1144040758115811430) (lf 14832377997) (lf 14832377997)) (node (lf 14161633475) (lf 1144040757646000230) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 720657308266528788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326241)) (node (node (lf 12416589993) (lf 983124) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 124804636573718) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 1153022670682914852) (lf 7315693645) (lf 7315693645)) (lf 3408215))))) (node (node (node (node (node (lf 286727) (lf 3391835) (lf 286727) (lf 286727)) (node (lf 3154468875) (lf 14362116182) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 1130517865746268182) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 120960775913508) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 12080701492) (lf 1006739467) (lf 1006739467)) (node (lf 1974449) (lf 9371909858729212428340) (lf 1974449) (lf 1974449)) (node (lf 981902380672499858) (lf 1044959919260631078) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 140751985475652) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 1008918475643289676) (lf 10403111059) (lf 10403111059)) (node (lf 1515673) (lf 1080983764853276756) (lf 1515673) (lf 1515673)) (node (lf 69825498701915) (lf 1130525566220091472) (lf 69825498701915) (lf 69825498701915)) (lf 141304358887647)) (node (node (lf 120956615032972) (lf 1144046255808168048) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042021443) (lf 1022395190134030348) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 1153011674492731412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 15906250917) (lf 15033368672) (lf 15906250917) (lf 15906250917)) (node (lf 16040730767) (lf 1044959918455324698) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1153022671488221232) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9372080995515052818484) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 124809335210040) (lf 122610110881991) (lf 122610110881991)) (lf 7852564533)) (node (node (lf 10256777027746147745798) (lf 9060515924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998078634) (lf 139646433427540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457250336) (lf 17181925596) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227907)) (node (node (lf 2617548835) (lf 131953073193006) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504384708614) (lf 1130517865075179532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 1153011674626949142) (lf 66528037642281) (lf 66528037642281)) (lf 3178809))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 61026049777679) (lf 17046683768) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716465226405969936) (lf 124809066577952) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 1044936275599523896) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783705509597364358) (lf 810743599364210734) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 9372026955618059157562) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687640) (lf 16846127164) (lf 123159866687640) (lf 123159866687640)) (lf 2023639)) (node (node (lf 12416393367) (lf 1135024762902249558) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 1035947767908565082) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474209) (lf 140751985016844) (lf 141302345474209) (lf 141302345474209)) (lf 3293453)) (node (node (lf 88859811084653856798556166) (lf 112162668904506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 124809066430478) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 140747823611930) (lf 909387) (lf 909387)) (lf 3547567))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 8855446057362144362542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353737) (lf 1022431475628900388) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 14765719612) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 981883683739484212) (lf 10805715085) (lf 10805715085)) (node (lf 16577257623) (lf 8855446073854818779212) (lf 16577257623) (lf 16577257623)) (node (lf 9224371956933029675210) (lf 140750239850558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14020088513050675347516)) (node (node (lf 14698111115) (lf 131948912345095) (lf 14698111115) (lf 14698111115)) (node (lf 140750240481440) (lf 9372026976508780085344) (lf 140750240481440) (lf 140750240481440)) (node (lf 57731139018789) (lf 1153025967741452302) (lf 57731139018789) (lf 57731139018789)) (lf 3227927)) (node (node (lf 7046766629) (lf 126457528238156) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 124809066479636) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1153030366995988512) (lf 1859787) (lf 1859787)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 138552827412566) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 1044959918186889238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 1153018272770555942) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 13691314252) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 124806381404208) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 999917877820375110) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1035940071326973959) (lf 1220629) (lf 1220629)) (node (lf 34638710399027) (lf 1035951066443415636) (lf 34638710399027) (lf 34638710399027)) (node (lf 123710025195735) (lf 15235514584) (lf 123710025195735) (lf 123710025195735)) (lf 9445881521099197104318)) (node (node (lf 1297089471455625232) (lf 1144052852743716988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926090784102505085681668) (lf 1022405085738827788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 7674674278363839266836) (lf 66527500755045) (lf 66527500755045)) (lf 3227943))) (node (node (node (lf 106501) (lf 3457383) (lf 106501) (lf 106501)) (node (lf 129754184630436) (lf 16107044964) (lf 129754184630436) (lf 129754184630436)) (node (lf 999913480043151502) (lf 1130500274231050272) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974385) (lf 8560172052492199690288) (lf 1974385) (lf 1974385))) (node (node (lf 1207006482650996740) (lf 16107044871) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538930286629) (lf 9371864826031473524794) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 140754334187576) (lf 118211661586583) (lf 118211661586583)) (lf 2023543)) (node (node (lf 14429659287) (lf 9060679764) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 981902374564741206) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 140753059471464) (lf 141302345490653) (lf 141302345490653)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 102266661453876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 1044959917515800588) (lf 14430036163) (lf 14430036163)) (node (lf 131957033582792) (lf 140747555176470) (lf 131957033582792) (lf 131957033582792)) (lf 3309881))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 105015240155307) (lf 918829987132964910) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101206733) (lf 1022439171941974048) (lf 15101206733) (lf 15101206733)) (node (lf 141303419314353) (lf 1153030368606601272) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288473615) (lf 981880385338818606) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319124) (lf 1008918473160163404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 127558583386172) (lf 1794139) (lf 1794139)) (lf 1693419988264583224)) (node (node (lf 14563877013) (lf 119855827943514) (lf 14563877013) (lf 14563877013)) (node (lf 12819308705) (lf 1035947769116541018) (lf 12819308705) (lf 12819308705)) (node (lf 8302034753247350751392) (lf 1153006176531857422) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244303)) (node (node (lf 15503532199) (lf 123157785346106) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 1022405086275698708) (lf 14027399365) (lf 14027399365)) (node (lf 1007659) (lf 738678303845810208) (lf 1007659) (lf 1007659)) (lf 3227973))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 1369121227842846736) (lf 1144009971320258606) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5839167571) (lf 1044959919126413348) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 140753058463804) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 1080962875541815348) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675349635222) (lf 1144026463994675276) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956382669815962) (lf 124809335308356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719069)) (node (node (lf 10805797005) (lf 139646903238756) (lf 10805797005) (lf 10805797005)) (node (lf 4765294659) (lf 1144040757645852772) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 999917874062278670) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 11342766245) (lf 139651667968076) (lf 11342766245) (lf 11342766245)) (node (lf 1794251) (lf 140752723279892) (lf 1794251) (lf 1794251)) (node (lf 1663147) (lf 140752253616160) (lf 1663147) (lf 1663147)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 126458467762266) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 84669039607834) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1153025969352065062) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 14362402902) (lf 11476770955) (lf 11476770955)) (node (lf 1482931) (lf 1080962874132430900) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 124809335144496) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 140751985573968) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981044251920580612) (lf 1080976069815566412) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576115755) (lf 131948912345172) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070935) (lf 17181638755) (lf 14967070935) (lf 14967070935)) (lf 17249067249)) (node (node (lf 1297089471455625232) (lf 102266258800686) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 109964384813188) (lf 1022413881831981068) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500755017) (lf 1044916484390223892) (lf 66527500755017) (lf 66527500755017)) (lf 3359023))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 129754184581260) (lf 131956831289446) (lf 129754184581260) (lf 129754184581260)) (node (lf 1071978770662473870) (lf 124805307662368) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992464) (lf 1153035865627951152) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758505101) (lf 16912449541) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 8265123232001670463546) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 114355853721660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800679)) (node (node (lf 1677910037) (lf 139647037456468) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 9298167937122211463254) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1153009474932572172) (lf 123710025179297) (lf 123710025179297)) (lf 3227913)) (node (node (lf 10773348921001831055364) (lf 119858847760436) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 1130491476929937422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110232232) (lf 120960775798806) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440955))) (node (node (node (lf 335877) (lf 3449251) (lf 335877) (lf 335877)) (node (lf 105015240155279) (lf 963865983540953134) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 140752723378208) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 140751985377336) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5435957261) (lf 95666572296238) (lf 5435957261) (lf 5435957261)) (node (lf 12819308711) (lf 112158239785036) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844703002698) (lf 1022424880303865918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1007707)) (node (node (lf 1269787) (lf 119855828107354) (lf 1269787) (lf 1269787)) (node (lf 17248542881) (lf 9372081016405773746266) (lf 17248542881) (lf 17248542881)) (node (lf 827491) (lf 1153011674090078222) (lf 827491) (lf 827491)) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 12483231802) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1022413882368851988) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 7674638256163890004000) (lf 1941731) (lf 1941731)) (lf 3211591))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 9372080992216517935150) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 91266109374502) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 120960776126526) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 1080976068808933452) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 124809066889286) (lf 14832853197) (lf 14832853197)) (lf 1139548161054703836)) (node (node (lf 14832328845) (lf 126452897874022) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 1144052852273938532) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1153003977911222292) (lf 57731273252903) (lf 57731273252903)) (lf 3211553)) (node (node (lf 11879653541) (lf 819284) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1022413882503069718) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1153018272636338212) (lf 8389533805) (lf 8389533805)) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 11879669925) (lf 139652607492186) (lf 11879669925) (lf 11879669925)) (node (lf 14966988999) (lf 1130517866014703642) (lf 14966988999) (lf 14966988999)) (node (lf 1974511) (lf 120960775929894) (lf 1974511) (lf 1974511))) (node (node (lf 13624270987) (lf 15033171975) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1035926878395613236) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 124806918275128) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 17181671640) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 1144026464598868044) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 126451891093588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 124809469722718) (lf 1843297) (lf 1843297)) (lf 17248952545)) (node (node (lf 15100813457) (lf 119858445107246) (lf 15100813457) (lf 15100813457)) (node (lf 12027664485213765386246) (lf 1022421578413490188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 120960775782420) (lf 62129454227497) (lf 62129454227497)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 16107110512) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 1022425977802244128) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312604388730732592) (lf 140752253747248) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 17046683653) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 9298167921729048674362) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 15235481660) (lf 123709622509769) (lf 123709622509769)) (lf 17114783959)) (node (node (lf 3825410069) (lf 1035945570965700694) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 1008926170010091610) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474265) (lf 118756651532300) (lf 141302345474265) (lf 141302345474265)) (lf 3178765)) (node (node (lf 12148088997) (lf 131953475846196) (lf 12148088997) (lf 12148088997)) (node (lf 7047028807) (lf 78071969841166) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1153009475872096282) (lf 893003) (lf 893003)) (lf 3244349))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 131404458745999) (lf 1144009971320127534) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556937) (lf 90166597746724) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818463007429755056) (lf 140750642249788) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9731956877) (lf 1144009971924451374) (lf 9731956877) (lf 9731956877)) (node (lf 12819259543) (lf 8855419052257054507084) (lf 12819259543) (lf 12819259543)) (node (lf 122610379350227) (lf 138003206357054) (lf 122610379350227) (lf 122610379350227)) (lf 2056411)) (node (node (lf 1270064574753816586) (lf 126452763508836) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17248428193) (lf 8855473106447699329120) (lf 17248428193) (lf 17248428193)) (node (lf 1892579) (lf 1153018271159943182) (lf 1892579) (lf 1892579)) (lf 3293461)) (node (node (lf 3825541159) (lf 117661435084876) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1130507970007253012) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 140748226265120) (lf 1958115) (lf 1958115)) (lf 3342663))) (node (node (node (lf 1646745) (lf 11677319175) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 9371864822732938641460) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1153049060707205182) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1080966174076698682) (lf 10134659219) (lf 10134659219)) (node (lf 1515701) (lf 117654455763028) (lf 1515701) (lf 1515701)) (node (lf 16980353229) (lf 124809066971216) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529086)) (node (node (lf 14832279693) (lf 1144040757645852679) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 9372081023002843512934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 1153009475469443092) (lf 128108608413863) (lf 128108608413863)) (lf 3359011)) (node (node (lf 15637815465) (lf 16912449620) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 1130507970141470742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 936838887815741476) (lf 8389501005) (lf 8389501005)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p26963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16122c1c55f0b0516062af8580838300ec0e04395807a0e521ccc03d07310e5e01e8396873700f41cd43278dc20c9a195c6e106551bde36d86f68deb1b6c37a46f18db61bc255ec6d315792d5e3698b56803b00ec00e4fb38c0a3eca7b5c6df1ed53d060268f408e471c8c008409f818e027404f85f09f97019408a87590e690dee1db856106f61a4a7e4c5e9043a086c349847f88fe120401640a58bd2179c0528f2c9f8f18542bd4fc5809201341324abd8dae1b6455e4fc39452141c50e4b578dae1b545ab4f89809e12d2144c2891f113f0630f83e508650076035801d03813efe30f84510cb53e2630f8f888e631b4c3984fbd9d5e207a7ddc287046d21be369886e85fb04fc17e4f538d3e17ec3698f529f731a7c2fd86e78da61b9a7dbce011b320acc72446e98da61ba275bc2051d6d3ed630f84590cb53c3623b850b09b121be3738f0d10dd1ece28586fc8e631cc43d94fb3806e00ec13d820d04613ec628985549f5f076c6434f9f9f3e01927d6c0651f3e02ba7d5c61f08a2195230ec61d0e193ea630d85828fc31f841fd4fa78c420a0432b4825908620923a5c04110ba1d2c05e47ef8c2a15e239bc84f0e6e01923bec7ef031e1f143be4fa588923e167c280649f47208c42b886684a7094c0eb476390ba1d8a423c865108e19ca39cc73900c93e860c78f959f2a1d9a3acc85f0eb13e7e7c787349f3b1de40cb4f9b81ea049a781c18d0e833c0c3a0446988d2020a7ccc04b009a0bca424c857109219ca7cbc85d0e953e5642787789f271adc30a84330862140c1ce87051e6215e27c8c7e91f1f217c3a04f8d81de020a7c5c74110be1d927c4c45d0cb53e1e4a7894d01051ce639c811710721d727c2c737109e1faa7c1c28901053e0607280829eff05540414f7d851a0a2c0414f7b84f618841334f799d621a842df86e49eb70bcc1758107028e04ca792cf6b09da17c424284830426083c0164ecf8dba1af4311870c900b3b3c40248339eb61c323ffc8570ffd174e2e986371e4a20ca7bbc0f101051eee3e387ba905f210c417486f90de1ecc37fc6d50dfe19ac18f4f75902a14927b9ced510c13dc631c826d04c53dbe23b850509ad3db635b86150df93dae2f3868d09d93da61f785f09e5f1e5c7974f678c021c6c3784f3988a210c2756c3e5081d3aae3708eab06563ab415282a71e711dbe42e876e9ecb1dec784cf0900c93aae37085ef043608747554f638ef21eae42787aa9e2b0a7c78a47af901e1eba7b0c47709393d7e2bf85b49ebb180c32a4f5b8d0a0c9a7acc6110df93d5e310865a906f20dc2e94f558c0a3cde1f78f4890c71b8434882a5054e3cdc277472d8e5a218a791c6d707be17fc79147318e623d4e43086e686531b8410b833d06513d46227854e9e9f182c05c82329e9b21c44024f2f8dae136c26c85c71e5d1c0e36a87029e970ed4753481b8c3a1c3a403c6a115011e5e369886f10e61cc43968861100e1e5a397c72f10351e5e26d84d90b7e198c37244c785ea09b41b044c3898601fc26344bb9e1a1e5a25ac4bb0d0612d27a4c61f0be10fb61f883ed00593d1e36a86e51e3a3d1636a86b70c2a1bfa2bec5590af93d0e2af8625076a1b0c2c44f418abe158c0eb41a383460c1c1b24f3f8e6220cc2e94f3d8ba621844388832901b1cbc4064f3b90ca201a79cc3f51e6f0fcc0164f3587d60f9c0164f338dfa3b3676688069e6320b443a4f2f8cd21bf2796c5610ac600b23f1c8430fc53cae31c8f2990c6219441e4f279d5e20ea792c87110753bd63058ef49e4721cc396880710de1cc443086e50cc6135a790c6111e3f1b5437f4f1d9e1a21ba416c85710593c6e10282489e3317942f08326906b20d42e94f178ba6202c42188369e2b17942f0833b064d3c4e143822e9e2302e411a46fd8daa1bf23f0c80510e21f82787c8051e1b21c4430479990861e62785c0ff02410bf617e80650f5a3c2641c87389e0f0a8c349810b05d90b4e01d81ef03560702165c2cb0cfa0b4a782c7591e07217c3bb4f0181a60632081c10502061a4a02bc05b00ae02240544eff85320c9a77ec6c702653bee14b82ec9d4f1b147534ef9807205340414ef7809a083410781d69bcb3bd42f886df02d5378e0f881ef045d37866f08de50776378a6f0c3bf0786378277ac6e1042217c2779c62507ca17c2778c04d03e6020a777c1e905f13bb6106860b1dd70fa42f84ee9809e0f340414ee786a20d346ec4ee587ae19342db4ee3869e0d641ae8e2a8f0b217c3c24ee1801600040da47d590ba1f5276fc45f01053b7631583450e193b6e1eb80828ddb1a8436a86b908de3b6c37688610e621ecc422831f0b9a19ca76dc5bd0b8219cc18f884910ae1eda75fc6df0a223afa76cc46f09313b5e31684369dab21c43d94ed3860e1332768cec50a453b3e43888129d9b1cb44394ea99d5213ba765c60904653b263b3884f0e9d3b1e36386929d8b3abc4094ec3833206fc0414ec18dbe11f428b8ebf87de139a75ec6df08fa145c1f784ee9d771b5438087030cc216ec3734eb990e61ed643287b49d6f0a4418f4eb58daa201440387310e5a218443986e50b761bf2759c5d310e620d643288349d631b5c23884d69d5f21c44374ead89da1a441954eab89da3aa6241848500593a9e2af862703aa16222d8c6c10e2116be2d780810b61) (q (ReplayFast.packedGroup 6 0x1a8437448338e2a0cfc78c88330de1428e3608edca1431acc424509f8d561bc284ec2a103ad426e1068232a13308341335097841a17c284ac0d3015d424e360834320e542460d58820a11f1b04839508d88e21362845c38d0ad91c3e314870ea1130fb42f850878dca3c74380503d8c4a40f2842c5cb09ad417e049802c9dff18ac82f4a718c3229c219ec33d1dfd420e13c83669d6b3ad479750818f2e1c0277fc2171dfd41fe35186e8a0fb02e4305907b841a09e411950798f7e1d6c08a50778e7a21827b2cf65031941d6040807d099941ce314870ca0e311bc24e506f8d2e3f72836c5ef046520ce2ea85dd10653c6633a867d1e321c32835c5c30df941a6397885aa0cf18a4388506580ee11aa831c3ef09cd41861aa8710a0bf0d14388505d8eb21cca82dc077099941662df86e4a0af0fa481b50558c121bda829c46f091541461088326a09f0fa427b84eca09b1fd44078849091a0ab4367504b878a07b47c2cf85088d412635886972069411e39686e4a08b17ec34f86e4a08713fc37b504184223bfa81fc1bd045d40ae238902a9f770fa47dd503d876a10b281dd02f0a4940e635e86230e153fc619e8ff0a06f182c05c8414a06b3ad426b85bf0b8e1b9478e86fca0671aa4424502b8d423fb475a84d710e640aa818c7c70fd540be40a88130e5a3abc37285bb0df940b675784d72057171c37e50298b160e742c05027901a1362812cf1d0dcd3aae0b48eaaa0471fe44354fd39fa621aa810c5fd0d4a11bc803c38d09160fec3f187f69feb1a5c35a8ff51d620e7440490070b01407e2c48581203b07d42dc501b8f7a0e4280cc86b0dc9405e0838efca02b3cec26b5013873a10b2808c1a10aa9403e3e98064a01b1a642b4500b813e10c2804c6cb0ff62142803c80f200b162c3655003908e21ca800c2f505993d6e1c68f5a9fff026c0634ffd8e5a214a7fdc2010b653fe634c858f0d993fde108832a9eeb3fb47ba4ff588ee3ac424c87ff10113fc610b832689b73fc426d42738e6a1e841394ff38b1e3aa62fe8ea89eb73d6c42e4ff19e1e1b9a7f7c4f7081d3fb679d872d10953fae392874c9fd3049c3b1872a84ff113c1f2842c84fb09fc13e80829fcf0f7c4144fe585220c927f1c5691fc3122c7efc7f9104d3f762ff86e49fb70fbc7c94fd98d2e3f462ff8fd11e1e1b927ebc4ff0c0e1bd27eac4a709953f4e39785229fa311dc7e7c3df09ad3f1e1ce85789f7713c42734f9b8c5214543854f9389e6139a7bcc6bf0a3621927b7c2850506020a7adc48b1e4b1fd44044f118d361b2a786c7350f4209d2773c5ff1e8d3ade287847d09cd3aa61c685689d2308141924e2383fe16da217c5e3085d21c671185771d212196314870a84830904411485f8b1e1b2a42ec3df1d61215e36a8f9290ab00bc7d6484f8dbe3c9204fc049013d21367cc8f5a90971b4c7bc48458dbe3aa2419c6dd1065210e2ac8fc690831b6475b483980863e6a3f7c5590fdd20de3028fba84a7013412948318daa3c32414c6d71edd20863058f10869f0d3c77343218db20c822b4c5570ad1045601881148af315642bc41b7806606da0dcc033037106d601981b4872300d41c8438f806a0e3a1c9c035072502b601780ac815300bc05440ab805e02aa057c02f015d049e02181268257010c0954129808604a2092c043024902fe02080be817b010405e40c1808203020e3c045038d072602281c8838b01140e24119806204620ddc0330375072e02281ca822f00c408b43a1808e0e821d1c04707450e7e023839e874f011c1d343a5808e0e92380c6d50e0115ee2ac857a8fe721943f9481d90ca208239ec8710e790dce43883728e7721c439d47fb90e220a23f6c8710ff51ca641c87288f2320e43c8478790721e1a3a2c8390e891e7e41c879e8ea320e43a847db90721fb23ecc8390fb51c9e42787268f9f213c3e7478f909e1e3a3b3c84f0ecd1d6e427875a8f8f213c3ec47a58f8e1e92401c81d10051fe640e87f88fcb20743f24823908620da0d4c843035120464218840901f215c42a47a390ae1e8a3fac8570fe91f7e42b88228f8b1f1440847d38f8a1f4a3e6c7c510611f263e287de8f87203c3e147a1901e1e823c9c80f0f251e2640787888e4b217c39247bd90be1f323c5c85f0f791dc642f87708e472174391478190ba1e2a339c84d0ce51dfe42586728e7b211433943738f920dca0d4c78103511cee3bf81a880cb1cf403247358e760192399c73500c91cae399806480231cac00847298e520042393c72700211c9639280109f9b0e342fe86a507fe029c11a81b10ad90c7e36c831e864b1b6419243238db20c8a372c6d30dc91bae36986ea8e0b1b5438244db8dae136a26bc6d709ad136636b84d889bb1b5c26e456b8aae15aa2b6c5570ad90a2630282888c3b1b7430e4fa98abe3ea27e0c4511f813efe3018fbe9ef708347bd481b8dba206a7b3c6db1ecd3bf60258efc9e1700e47854eff8dc23bfa772c2011dc93b7636e8edc83af01340eb43b7809e0eda386c6dd0e191c3e36e870e8e171b7438547118dba1c422d8c6dd0b6113ae36f84ea89d31b7c274432d8dc20cb2277c6df09dd139e36f84e689db1b7c27646f38db61bca0d7c563035d0dfe2b0837e8b13157c2c44133809604ca063c049018d048601c81208b0f157c2c345858abe) (ReplayFast.packedGroup 6 0x2a642c88a9698f31a3c2af86810ac60d6c13c828306aa45aa630d1dd19e60f046844bf1a3be3ebc6374bdd856a434a5ebc64f0b5d2f3630486790dee13fc2b0839909fa17a48f586f10abe1b8c119822f02ee02c40bf8bfd179a1c6c2d74bd5827a2f9a5e6cc6117ba473c5e68bd519562fb40fc8bf0979b04d409c813d17ce2f3426684c323260f5425491d497ab475c63c8bd917c22f545eb91a10786011406c82a90e6e1efc19a4c7997e2020403e81f9099a32925f8c56303820aa463c907901ee03d45f84c7980963cb4079907897fb17a48f5868d0d1e19e402682d31e5a0b3c16d810c97bb475c6678c8f193e30645ee8cb303d603648d0813d01ee0f0c15481150eba3c24022804318f20b6c5fe4c618d1e158c33c82f5059e070400e808100fa3cb426680f318c232fa8f8c75d022d31860a082f518c20cd43df875b022a2f9a8f7c0df23db024c06351eb807600dc11a5079a0f20cd28f1c5e90d1e158c33c8233045e467c8f151e981a6479e04480a8a1e3158c87851e5829e13328f1c2cf038131866528cbf05622f9a551caa3153d2f4e6308bdd055e2f4a630c2b1056631828f0c543223d477e0f381e118b547761e283c319d5476e06980db174944263ac9108a3b3102c1cc51d7806200d45f051d58bbe179c21651d3858646828e8c04500822eea8d5c6352355473e8e78c9903ba321a8e7c1eb03c231ca8d6c3cb235947360aa91cb879613328e4c769024d471e11f8bcaa38b157c59191c39632163458f4aa38b1a2a8a8e0c0d3011202a48dfc741031d46f68958774a343158c8d04b59a37a2d642cd8b5ea37b163c2c88b5aa377159c61e51b98272049a601c0470086300a8dbc0d91e1946d61ec85b4a367158c8d8c1fb03813f8e2fe838d1fc51366282847709b146be2b08396a35b157c2b084a7076d46ae11f82728807100c1e78394a33f00e48cf51a998de2fb41598caaa34f0f3c1cb51a5879e03ac203846aa23f03ac88f51a385a6098a8d0c1f90381467e08080951e5946760b381630059466e30886b11e3d3d7e1e68f5ea32b010c8ca8d4ca33340c422242678baa17741334f5f83ea3d7a8cbc375072d46560238d6b1ae6464e0a484ab09630f2c26444af895e12c43494195832a1ddc3ac8114a323050c78550e588ee43928c7c29f0d8a0bb2152c2a504360c9a8c6c60b0469451e34c91469d8b1ac47628524a31703847ff48638d22218a8c4c5ef043608744225187850e195a8c2c3e508a240f28c1c3e909cd460642886cea2ff1ae423b90348cbf409437e465d8cbe175432e517d8c06118432a517b828a04ca7e3cfc7085945e635a91778dca3ff4365515da2ba18da8bac39d087210b23fdc7fb10c145ce43488110c6d218e27783f510c545c61da86c309651ece35c87b29f3b1cdc7ce516f8b361b2a779c55f1de545b643a880f0d9545ae0eb82eaa2d345142b551678a1e3eea8b2c2970d8e0bb23cdc0d504de02a47c7879aa2c7451436551619e3e172418f515f8d9a4576407883ea2b70a7c19345cd8b9a0c74423515990461dfa8abd0d51e3d4556412880aa2a715a41fd87e58fca209a156c2ad0e7945461e9839aa29f0a5c349514d8c2217e421e8636a2971b143494ead889e3ab289fc381082d400643b8875104a203c2b586cd0362400241ed13f10ed207640e883ca293166c2b591450d99451e2cd8568a28b2074429429d9d5e3c7a08ec29d023a0b3a8a1c237046606f4109802ca28316342b4513f902218e289ec6a322770cbc3734ec59d8a1bf289cc47d209d44de35086e4a26b090c0e2410982160424349511987ca18b488c47558f921d52899c62704c544c6895872a883305242558132882310642ed84108efb036c3be8444a25f045417c912d8f5e1d7a895c763024944a611c80c6a24f00bc06b872aa24b0b0c09044358f921db2217c42f0869448e3118710a24303c4235487190e23a9288fc40908d54476092800f0389415e27b9056a23717542f18414a233182c84b511782a6132a795c5f71e55445672085211c6d444e1df8736a2231b1431381d50b05443e2ed85ef045d1a1630482f18d561bda174c2f10d0a0ba2886c3e50829442e29e84c4a213045400480a8a20f07243c08782a20b1e243af5103834e0722880cf8f0e99431608a90c5024d43fe151802ca1fb021c05f50fb8ede1cfa87bc68f0d020bba37fc6d921ee208c3dc88770dfd43e63358f1ea1ef199c33790f59e3e43ce75c831ea1e307dc0e04f2b9e561b92877c3ed218542062839080976f036c0688bb6a1db0f94875c4fb206d43a6401885aa1cf142c8244a818d4a1a9c34c8a80a1cb1ad42828498a1c716ec78f50e18e7a214286fc66b063d437607e8124a1b7033c0668dd6a1b3022c05e4d5181b603446a850d78ece04926c0c031006a00cc6c050d5901e21d2869c1a7036943465f682b518dd1bbe3778397081d433e38190cd9d8a149a865c46f0919432631281d30b11431e08a90c58eb21d92861c6250be1430630c870485731e8c15c50bf83ce3c2285ec29f1fed42ee2fe908aa1730f7c1ff50b78d621c027f8c29f1fe142d635c87009f230754179444b81ae112c7c880aaa167041c09950b18cd2171c26b50af8d62421a856c6090de142ae14f833b064d42a631286c3076a1602853c32f1081429617f83649e33))) (q (q (ReplayFast.packedGroup 6 0x21d4407859b0d621b2a94fc61f0a2210ca41ec6110bea466c2cd883c9ee3189c88881d50b163dc294ec621041a09ec302826305a608ba948c8610b924a428adc21122b54a6e10686050be143b622790eca2cf11f48b344db87be136a930c6d50c32081419c88230f72202c192867109b9457e8af8638a04b409478f446988ce11a23b9d13d1ee6429a0afc7290ee6057a58ac59b162943be2af90ee90af156442b4eb38daa3aca901c3d501310e2609e8388857f0784901414d829a0afa8f1c5d723c52ff62eb8bfc9e0b04f4782512f827e44ba377c6070ddd3f263708fc886f7013c1bd50538d42414a7d0c0fd1f41090e0f08242a2973d048a545cf8d6249822e6c5cf0b994a662828f749eb71a947ad4f8d80963e32936c2ff24d9489e06890d8a42b0f0c90a521381a2484a5eec1db17b93fe63598ff886e7156c1b941a98aba06a239dc55d0e7548861e884c8a437050c91345338a66486a8cbc3d12441434e0ed90d2a28f17d48a34bcd8bae2f32892c14d2249432636290c8a1fb032c87e50db81a2436a6a8c0dd1aa1210e35b8842907304dc41c47ef8d6e1fba129c1f104a5096e06f825aa32b01048ca43c7878e465a94bc3d1235d448e35e91229d6715647598f44a52b070c175529384f6426a3ddc7bb10da1ba2948ced5063d4a3e1f484f709d54a362dd85c121e94a2e3628588a5130f642664f7f83fa3dfa943c3d70ca207fc2dc528587aa1322941c62d08614a063028658a4ff038c7ff527d8bca17bc21b47418e823c0293dc5d50bca08ba8fac79f0ef5028e0ff91f48143028c05085f08e971d2c0c752798c3e0f9430185f0a4ef17fc1ef83fa9f1b05147c646bf8d7e187293ac4ff05e149ce0b281611e5949c630183e51f82094612880e3013d49be367866909153ca6794863aa4db0a5c1664ec9a1b203f476442699f2e1d8c05e80090249098613485e504c149ae2ac860f1e7d099e106827904ce08ca828c29f067641428fec14523fa04cc24284e6a28317d48a050cda19a3d628fec14523fa42cc27652698d060bb2933c2ff1df5499633e82eca4c717dc89e52618d2e197a92fc61b0b01497638b861ca4b70e5491b83770859496690f83b6a49b021c92c42438486493292cc0cb0155495e11185f0a4ab0dbc9175253806a0f0478451bfa37e02aa928c3cb0105488e01780db0272488a927c7c900c949362bb81caa4970f2c0a984a70a6e1312896c3d52259192632485b8a493150411bc153099908b611685dd046d0e26043805d1f1e1d640558389022d44b60a980ef2259491e21a83a2a48b1b142da52438ed21f641cf4ec99d920492906c1532419452e01381d70546452a920c36f073d48fe0bf8232a47b055491dc3d9099146f68de818ca45748ac08a523980520db40998493073d48de1ba83c7072948d61e884c4a423035c9085233811202aa918c6bf0a36419a917c3bd073d3e8609c8fa1024d48b604380cb017904260848132a4571d643bb818ca453125c1cf522781fe04ca912c1fb1dd11d2e3a58774918323144608082a227011c889512d802a006c04142c58026006404142bd858a0af434951099f1e442208cc13f05623bbc8968118a447010c7b2522188160e52163c2010b690afe09082bf058e1a4a90fc6250b050266203839a812f025c04c85f0a43b12a4907521b87aa052425484c4a4330f4c1cb52178ef2063239cc0310e7148561b785770741484e043921187f202aa907c1492165483601b80e70105482e20e84270be147b61ea854908d50e3e1dd836f073e0e3c3de87d684b718b48f6425184a2096c2f85209829212a409952078e6a48163d782f8a40701141df85770e6a48063c981c8a3ff04e407e8fa1024947f6256810b026547ee1f784eca3f3075c01180c6a3ef076c0d381b89e0b063c7828116a3eb03c476d51f38d5607028eecde304a60bb217dc14105f5471604d8f2c993f0e346794bcd8bd22f3262ec04b009a43da5e9cbd318ba327c15a8bd8978b03345e24bcd846a43c4119475b8c6a31023a3c6090cf21bc437b85e90ac213fc27e8399179a1d1c8e28c3d0eb605fc8ee475b979a471461b87470c1219e437b84fd09fe1bc45e791f30eb60aa415a82b11852468461851f38ac20e6461e85e902ee47761198b8f015e3104329912107aa311a58ac591162902be1fc80d7015d1d6e5e691c50c1219e437885e90abe1d6c6298bd7045e07ec2da83d9188d1d6e8e2818101622f345e78c1301ee182433c86f709fe15841cc8c3d186e1bc434786e30e360cd457b87bf0f823ebc3ad879f05a20b3c08a822517fa0d4402f8059185a30ac61d823d04dd471630486790dee17a4378916b82fa0d7c1194747979a182433c86f70bd21bc437187470f8647148ee8235046643c41af82a922d547760bb817d182547163a1875b179a182433c86f10dee1b8c8e2817d02fe30dc5e780f723ba30c48efc2b1027e04528eecc370e8e1f0c1a88333062230ea8e2d1dd0e8e1f0c5e686090cf21bc45c7835d238947763a387c30c1219e42f486f1014e08cc1ad91c4a3af04dc07a8124a38b18242f48233046a43c415486790d1e2f3437b86e3059e05ec8b5c335186d31e61ea84cc95ef157c63c91c5071a2bdc83cc58d15e531e62cd858f15e20e3458e4bcd8c1219e43788c7917993ebe2af8c8f952a) (ReplayFast.packedGroup 6 0xd8255fc9cf0186284c2388a2b0d622884822886710c21fd47578abf16672684595c33926c52afe83e934913c5030e82880c2957b3fc415281d6956f05a485e4a91860a0bb2415c291040a0c8a061c34301861b049b844c78d6a11bc3ff880f093240a4983445f8b22117c26386388ffb13dc95440c38686030a3ddc32f0f75030e55e80c32462497441591231452140c34d8a9108e23fb43fe8853144a17dc372886710c21fd47a68eb1211a172c50286b525ae2cfc9814a9189861a6c55b8b4316562a242fb846f0d6a0cbc148913d197a41da415c0c3246249744158b45157e2a445b28b3716c20a442c892a710a64c1a415c6c12462030c92e8abd0d36419c281882b08e23fb43fe8853144a17dc59986e510ce21843fa8f4d1d6242342e58a050d6a4b5c59fd307091a413407e85a7225d20ae34d8ab716862cac5a08a890bee11bc35a85590c570a4483b913c890b083413c913281871b04918925d0186448c281926702461214238862b0d362d9459b8b5d0d6a4b5c2cd91888c5711c47f687fd25ae2812242cb4316562cfc23786b50b3612748749306818748c492e80c30c561214514462b852e1b042d882ff24ce17542f282eb1bc6075c01381bd0266047c1654485852e1b0428182ff24ce0bac09181c314263fb43fe882b0909030e26186c1052e3e64106862b25b616bc13c82ff24ce41f496f909904c60d8421580c3084a07340cc808307b604cc0148398a70717d4411538181ee44ba59ac50320cd2cce34d930308be2cca242cb35263612145994b3596be2cd43598f60a6ff05ac0c0537d868648c292ec6c10686497287fc2a121fd45468a8839b079e19629b7c5fd26dd4dee27c8684a6f30f3c21653778bde13b29bac03b00720b429b9c4f91d814dc628c9066a6df0bd41c6869b0fbe1fd484581b10596043c2484eb38c2a3aca9b6c86b1fb94bbe0ab92c8a4c31f8c41285570bfa4bbc7e64f339e66217237fc6d5040a186493086ff062a456297cc38d0bfa4be4845536b901a21729b4c4f50ded42164248f3b21094d9e30f84510cb14d96285902aa6c7186478f53618d8a3ea29afc1ef03ad4d7630885f720490a7614e8860a6b74644176535985a608b29abcf45254e21ca3ddc7bb10814a6e310929aa6ab0f442665353817206129a8d2711f7d4d3e0979288a69b180c01e8037268d0286050816aa61f1b743158eec90cb146443244858d6a3d82241c3e909ee413c7b58483090a4c3c2f8534b82ea0b2a9a4c69b10d94d1e22883e508254d1613d820d1e9d4d0e0e1931aa18f03d409b90c6a0d341a42945341a5c6105a99fc26d036208b2181c297023e0c0c16750e18d6a438498350978c121d1c84b533d87a20e6a99cc69b2602166c99c88250cd22164365533b8316060299cc69b071a3f849804805900a217299bc58b21514cd6116817f05953d6e2388f5aa66711bc96b50eb87d210523e2c3e921d500463e28010a1431564850486d871a122a3d2c7a510d93f263638fc8a663179c349531389e64c4a997c6250b014cb635086d325e711bc979532b8e461cfa994c1b121150a6614c832a888b0f142225327a61a060a992c58b22214c8e026804f0b111e460e287910ed14b3e30792cea643464c216531f87be0ff298ec1ab03ad4c6e30785910d6615ea98cc089237f034c8df50c7a18e049298bc0f70229065607b813d03294c560188035091d117e2c886b30d990fce29c845f07e60e5a979c55925e54c4e1f7851109d54c4618d92c8a61f086410a802c9fbf3f7c2b64631871a1a942ab83df0bf220943f188231d5218c41fd530d821e1232985c48b0ff219ca984c47d0d254c1e34d92fca60b1b142c343219e761ed426e85d106414c0e34d92c6a54f1a6c9534f698c5a3da2980c38d228d44fe1ee913ea5ff075417552b9a2224ae475352758c0e49d297ec6b50d954bee03f807d0b714be67ef848ea5ef451c97ac81d0c6d4bce35d8848a5e3070c17a82eaa5cf13ec05c92e925cd4a9e2ac86b310c50a6e14d92a6a5df080c41152ed82020482975c3d107294ba60cd811f25a13c5e1ef8f16a5cf182c2f2911b231a47ac0df8462a5cb145483352a7841e4a9a971c5db0bde08d2970c3810821121e243816aa5bf00ec01b822ca5bb05ac0808188a5b718ac1a585b0a5b302dc05980c6a5af1ad424e510d889e443296ac02902d53bae3018eea9e2f3c5c96452d3837a08d2968c4fb01720622967c5910c7110362cd8b7a8803100420685f0a59311c496452cd8ace18e2965c8250fc63f328a4c5f522914b261ef84dc86ef0ddc1cc52c78d6a1b3a962c14f02414b0e0f981d6a58316345bf500b8bca17a42f7900a9f8f16447e352bf829204ca899c1d522653e463628f90a57b16445b752bb88e213728c4d0e90d953cd62088415007a3cd2243c025090d218e36b8471108d0cb68c48863065940563d984770a16405443952b984020f342dc52b7850e181432d503f841e40fa958c297037a4ac295ac14702654ace0ea86c522220bac2c582f50d994ac610a81d1035d4abe2fd869f0ad54ab627992ab87e6467427484eb090a0fd401643f389060fcc27352a987d202e43058416a54f06f40d74edf85323fda231c4631dbd4a8e951869109cd4a96165910f045a05cc27652a389d6139c33d8483059a06f48ce52a1a336)) (q (ReplayFast.packedGroup 6 0x4e5681785229447214c428872d1d5e288a9c9d1f50319422630f9088a7230fbc2774f698dbe3da237fc71f0dfd4e3e0d591b0a71b118495b532983424ca29c5c6d90c32081441146f38d561bca56ed0a915b945be34c916ea10b1b6c842538988b215541b58fb50cba176c81e9387840246d2994c45926514e1634c85fd0ad54da6304909ea6a7083411750998c5a42629a4c20d0c4209ec13146ff88c21bfa132c5ef04c94ca62799328a66b0ed425e4fa78c021c6c7d353298a22154a989d30102aa1542985c1a106c91bfe30186fea60315449428552a5f3055c98952f78342144c95052d783420daa954c1fb08d14a9e14392a68b0b186c2c252a78c0a3ed2952c3ad0b014a8627d928f88c2154a930c26d06d546262ab838d2615460e85489a4a2c742a44e9516181660fac20a5159873a127a87ac1692625117e307845ea1d313cc7604b3f8e5a2cfc18a86e8a04b4a3481250e188e20a7284bc10f0595421631690969d873c748224e798d3645ba573c01b15cd11961438f4f0bca1192547c603050e119473c865693c71cc418f44658c0a0a1c32b92b707ae02e42328a8f106e3b0c1b545bd824201f40e0429d93c616f42e1829d0dc9411e34d838d1451410e27c8ff38e2a3d5e30486f49db74cd49524ecd8b364bda73cc28701723d3c41b8e4b841e46c2622c4f726a52d7e27c8eaa96b71a6c8654b338bee1b92573c06902412b963039042951f0c2c1848f7d0106119432d4a7d8aae41dc82242b98572219a25cc4cd097113d61f484f50f6e19ec2734a6789f2336a0c9c55b0aba3114394877b0323064402c819294a3411c4294a4b8a064a3a514c59b22c6451a510c69b1fe5278e3698847109221cc4338a22939f16442bc49b98d623d62418c8311d9a1eca483c6d70dfa21d4842887291d71a6c23790e0904f157c2d78d2e8ff31b1499747b78c0e4da23bfc61b0d8a131a37fc2811ead1bee14886b10a1b0ce430c820521e900460089051139d004659986b10d3643a4509850d1442155c2cd801105221bea008cb3321d2284c2868a210b36155c358869b00221bee431831790a61b2a008cb3321d2284c2868a210df617d430886d500220c5c4dc927513c51bee845919a8a1b43a4509847100222ccc35886d50d361fe427f88271442155c2868ae7151e0f7c148873d0efe1824930881f0c322d7c533450d8d36004459986b121d2284c3fc84ff1442155c2388f670e36180433a867d0dfe0a44431885310e61edc36a84710aae2124404830d066e3e6428683df0bfa4b2442e831b0df64562286c50d120e28a23dbc5570d621a6c36a82910e7a1fc440f88490f6e3d148b08f1f0c3223ac1c68e79217523ae528834115c91bfe008860121d21c6c34d8b330d62284c3fc84ff104e28842ab847111d223ac53e83df0bfa28a437f8a4a94530d0414086211f4e0d8c32d8367145208040778eda904f00443fc84ff21d2284c238869b052e1aac17f8f67059e0b34573810f03624be45ad47f9a1d2284c238801116661ac436a869b19b62d6c2ab87f9151e0a44431873d10e6207c3048b5f14ce0ce44134b5fa0fa09e41068ae7045e17f4994482785223c7c5af86191c962b9a3fcccdb16b611c414b92750d560bfc8c18ae7059e209c1c6810f0ff2123a8c1ccdb16b60a5c93a86ab05e20bfc57385f326520b32874c01109f22ccc35890e90c224dec4dc82912306288484586fd0a0646242369062a313155c35886d50d361cf440f930113c5460e27c86110d62181c37b867b113e140c37e908b144143a6874801096bf155c36a88490e7a21d440f8f1f1e8a3aa430c8b5f0b16444453350e989f2336c5124e4ba0fa299a18bc66f062e392a871c8491012135a792c48d1e4a135a845c59b20e71ac482cc69b22d93c5e2fe908b1d5206c42c5927b0cad39e615a848e8dff0ce437f4e4b86323c5a599cb331455336e300871b0de92d0614b82ff05d52cce0088abf8d820d0c38a90728907188436f8603090528a6183819906d100460088a2884c30a0413041299f2a04a2555c0db03da3d92502cec102e23af24d0c4f71d81030e2f282328023004419b8abf01861a6c51586b10682268430c8f1f10ee21cc412872d1fba278c27b80b9255228841c085fb254215b451281b1106d227e27b918280232afc55b80108b9f18642e7489d83a20baa286caab06722942008c0c3157e2d0400884c3113a1a6c50289cf0672268428684f713c63f7443387f520a60e34510450d9d3e343c2868720913b00442618b410d622afc44e8a0508de336c73b84f7113d288e87186e4913f1b4c34d89e313723f748268866913b030c00884c316821ac455f86d30d360aa417f8a0508de39e466d8cdd1c961c8428689a10c323c7c43a87f5101e212498381ed091a03e4897450d8dbe0fbc94d4011957e2adc55f86c709262d0435884cf0da61a6c4e7889d113e2ccc4dc832f05221ba443388611d5e3b548b0833913423af47a5815714460c8c7b690a10412082c286847308ea00421fac16707ea13ba599c6b1052e0bfc1758a2103864114434886710c220bc4078eaf2052288c9598b32a053163c4215005a00a42a2572cae5256629425b2c1ed225d2d863028232957f2afc19d915b157d2d7630a857c968b142c5024b41818628aa59fcf3b0e5a416495d4b3784f2) (ReplayFast.packedGroup 6 0x2d345a3861906723d145a082ff10ee070c1b1879904da3c6a208c24b279a1a5419b8aad002210444a7896716d22d345a38ee708ca2b6a4b3cf93145d253e5628ab9129b1ac49de446592ce1ac49de894f129a11924b3c96f12e61192208caad00224f34125869512ce2dbc4b7897327a20bfc5b884110d2a4f349e88b710d6625b44b882a90cf62bbc83783ef10ce21ac407872f1e221b3c0f685970af6140c27384ef02e20a1c1b54967955a00449e68337061e1a5433d86b10c323c7c511887310f23c44367872d0e5e162c83791370be617dc4b18aeb0c3e461a4b1c58b05523eac0f68a3712ce258c2cb889f0a0615ea556caad1f8f19ec18c4aad866e092c9e686950cf219dc5568b69169a2d1c4a78f4510e61cb49c28adb25ce02825b4c337145a28d459fc6b321c23d1459acb3f10e52ab656289d31e8e17dc2ff8ac3155a187c9c6424b8cea092c537c673002115ee29285230282036c903424b9f8e4f3418782390cea092c1a18b4124ba15ec435872f166915ee9c2913715d617cc05c8fdb207e08b40df81d68497062c1878a6f1f8e2da430b86b3040a4f3411c82a90d2a19d41a18b4105fe49740e1896712c63ff489b886910ce1e64417880f0afa15ec36783bf0b32050417c87ad1e12033406c824a9ffb17fc57583611fb70a0c0eb8ef721212da692e8b689f8f4f3434a8f93a7a228b259acb350a4929be4e88a69867e4102294c67d0cf605a419585ef09dd0d2e7fe9384861f0d2c008830f0a5229bc485c6750ce71c647cd4529869600442948719214514a61a0830f069600449e686950cea2dbc5a081c30a1e1fec5b8450f8e3e4f2a187c9a30682268c1a58011061e14a433993cd10e61cb49c2850f20fa2b6a287d3cd10e61cb49c2867d0cea3e6453491670a1e242c95892ac94d313cc8e146738d6219ec7a28701168e140c7ed45298d624f3434a90e10a522cfc4398f45145914a682089d0861f0c3c51643198a223f6a187c34b0022268c18783190a22285218cc9a30696004418783190cf63e4c50a431987de2852187c33d13a21ac49e6902b0a0611c430a85590da61a54187886910ce2184294882f21423d3418c92c925760f744f2862d089e3f1c517430f88e21b4c37286e90b7e0c3c1888673101a4aea294c4710da6219c43090a11e9a0c6496486ff13c90d2e4d1834b145a28d434a93cd27a228bc34a93cd0cea0d045a081c32012162c17f833d0c2a1acc15486210502406c2788a690a0614a49c2501b85024f3a534c6212012162c30a86b309e2140c4e88a691e3214a6434886b105e1cbc2be8529073a10e432c85db085929a627885092012162c35986d30c0a1964534843920d21b3a804c6b32012210a534c6150d6615642c585970b32196421c85291032205c409882f0fea3abc2be8f45061e1cf42398475073e44bc3eb901b09210d2e9e686950cea4c3c53492db0a060d2c92e926716d2048c2fb86e510ce1ffc999851b16714f4e25484c2a7a31acc2fb859122ed4c3e9e686950cfa19d417f834324ba0bac0e187fb14d6497434a93cd0cfa0d0c33a82ff05d6070c3fd896312ce1acc1548eff0a064c3c40a88530a4a148c78886cf0282036c2cb8599240d4c3e33c872d1fda4e145a4930f15d51fee2fb931b0ff61b929e7c18b06c14f363558a32a0c7140c83153cb834242929e4c6ab1489470e0d0867505fe499c9e3921b031208941654b238cf614447dd4b1d84da0bfc9e34b17962e2c8c2c78b1c962b2c548e153c783420d825b9c5910b1a2dca845d08b137140ee4dc843d1da113c635086b120750fce27887c507e61ff299fc3cb076d42062fb859b255e4cfc31f5019850e2d823cbc7971e5e4204381880d0cc216ec80c53c5820e026c0b553c38a26486a387c3430e1d4f0628486b91eb14efe38a8fd6a77b141c81553bb8a0e3cca88ec5070e063fb44394a518d3617dc52893068f1f1d9c3c7911ca7730fdc91b53b7831e3e567ca91d6a76b11c424553b387ca11442074f5d88a2187c7ae536d901a4db29d8d2af1f4641127cfcf9f23d14eb630193ac8e7303d439c53af87be208a775c6df1dd54a7e22c929ea2ff141c8bf44858682121285dc6a521752d7635b8b5ca70b1a847ee53478c064d1a754c6a51d51400634c9000a09b1a74826535384f24d4a996c58b0b1e16045bc47e587fa1f949c24a8f94064cb450b441585020d8a050c1a109f602e430592d1030a04040504411850e2a3a1f3c461082a104488d83e7243245f29d6c4610cb54c4e9898364a75714648314a978b22163c54b46f389fa1bca9d4cf3b10514e9e4098522893f011c021849ea73f4e7c82250479482411c5194a8f9e9e179454751458b1e28848a28f10a73f163c9cf53a58a1e11f41f78ec122e214f481e505b80f6416a9d1c39b06fd3ece38e8fb29f8b183c2c88fc49f4f162c7d353a18c1e18da9cfcffd1e214aa605c822c868b0d14918515d94761644520510f8e2a3de27e2d15d1e213ece27e86f49ea310e42aa47618fa61d8408a4de58a263d4213dc605253608347d9827b1f8a195c32d92a9221d0fd6302861f07de11f428b8ebd07ea055c0b183251e5a080c6f250c581ea4312993c157264d4cd63619334a73b09ec32c539b8c3e10c29ccc43d0bf218ea776d0a9140d189e36f855f0c4e3bb29cbc3e5082d)))) (q (q (q (ReplayFast.packedGroup 6 0x3db476d87009f2327f41b493c9049617ec89b88690fc6209433c86770c0a4d1494d820d07ba3f344f5452993fa4f2412585fb226e21847a68f911dfe119c28185070a52286a7c8cab7217a286c0ab908c9e3717ec89b4eff9dfe291a596c67b209d119e77f8467148d11a638f932888cf119c2348a268dff0ce4381446986d20a3637f871f08c2180c33c867724f23efc146900b09f60f1c7564467944e119c4fe430b83420c2a233c24b27923c6c4349044861719ec33c86770cea181414392df06d60af4184830b165a49ec23484670cae4c8c2da4f1b93d63c6c1b4871f104a092c754858b279219ec18c8f911e8a286c51c8b69215228327c8c33727953c5e30282871e2d3c6e439872d279241141254b4fa66a0ed481e90c902620fb2597cb2f21522d3a787c7030e02172486f4effa4ba0da2775c45107ca187c7e0842d25b20f1c9a34b2d8c0a49ec32d47ad8f0e1eb2436c2ff06824c2a1b4c9fd06d2286c43685030cf6227c51f93c9049617ec775913710d22094596886d0a12092c50689eb0c623aa4779c58d14713bae7e38a2690db4f241259045165a28fc30888611d5e1c0c4368f6d1db62adc4eb4edb867228e43fd89a890db0da450d46318c4a0fbc33d86750a2e0ed481e917107aa407a1b4ca3f165a21b41b48507144d0da659693c904961b544fe904510d221841b48f4d1d62174431889ea86d321b4513881106d24f24596886d0c223fb44398703066e1be435587210872092c82288670fea11c433a82ff16820d8c85286950a4e043c0bd817925c2123a293c1f10cee0b2c11381ab20fa087c77981d686d32cb443693c90c223fb44398703066e205412585fb0df21aac390863b0a4e09b40c583688fc317d41c683df10ba10f43f04b698d724d92436c86d27912d9635c84770a1640d259fc6250cf619d42899171076a12fc80f486d93fa092c34a904521da21b44f54b358c221c0a596d3c9148e19d451f8673144e2cb42788a1a965b0d0c12585fb13fa44dc435872f10c23d3443387f508e20aa434a867520ce48c42818a0d211a4a64291848d08861f32560c67b0cea4dc49d5851906a22b02561c6751f352b069a584ee90db219c3fa847110d92af62c693a08f9b03dc3d8c13d2455092e1258a308ce3146c77f45a99ef22bfa278c34326e1092e12589f6864b1884775424b84962af214ec1ed0a460f142bd424b864a186414e8011279a1ac4125856f05521a5433884f10dfa40bc43a88730a46203c3968f110d9e44dc0f683c5028217dc2d482f90f9a1ec2338c325279a0a74008824b0a06142456088530e5a4e1489b85f70ce12b0614e8011064a14243588ac104950a7619286b104960a744338861101e3abc55e86190dfa3c7c19c8ac3142a2adc4e84ac38d62142c560cac1140d2af655e89a295831a54802429da79a4e1414e4abd8ff6092a556c71f261525c60ab85988ff70bfc1a08410864b092c51a832500221fec38c903892cf1a5433a8ff5098e16fc43386e48ff70c94008851514690c961258a350c464f3433a83250ff6140c28c851b165a131c433925d226e17dc5a4484b8bee44da3fdca350ec2092a192ca3504960c943b0c343224519c650389e5230a28ba192d3cd05521a542818f750ce221847a683248ce34f3451a91370bee4974517432588e23fb4425908d10ba135c40a886707c2148c3fa848b091a0f0407b813d0ec20e42164c86710c21fd44078ed5064a19c43358295091a3c445b286ce8143068433d86790cee4b9c97492d101420b243e28edb0506118a2ccd2c90b2f3c3c9c244118cfa19d497f430f9f22464c753429da1da2792125c24b061e4f3433d841120a20a742cb8b6f15821ac430c83391e3e21cc43c872d0e5e4e14574889f20ae0fcc28184390a4600422cbc30f04964144208829d0ff61c7c0088a350c2e1acc2cb8f1f067227422cbd3cd0d660aa434a887710ea21cc43c882f0fea203c396872f1e221b3c9c285990b2e25b423289670af525b6023804516b9259e33d8503113e27924b1c503113d1fee208824b0d561c8414e9051061e4f3434a867512ce25b44b187fb16e1258e9e686950cea258c19c8ac30ff72d040e187fa92db092c18786170d6641449e686950cea21644298851105e1cb4757896d1e3e0ce437285f7158525b65b893431681259e208824b0d561c8418786170d660a749e6867b066e259c42988510e5a3abc9c28f1f15de3eec29c87c492cf104419b824b0d561c84359829d061e1a544b1894d16e1258e30b86b3279a1a5478f88730e5a4e144a783f315d5253e359894d8b221b2a14eca150d2a4f34187824b0822414414e93d1129a1c7c4b38010929b2dc44a68ac288cb00c401a84908823119419d841088cb104433a8b4105fe2af40f883628823092c1878675082211945b78ac10d62186419c82051e3e21dc5a082ff0f32070c124826d06c5119623289d086d30bfc1b44465a79a119412584110d2a19d45a082ff03861fec5b8828706c5119618786b308ca10449e686950cf60ce47a2887510e621e4407872d0e5e4e149e580111e2244dc9e886cf0be60bd41b18963050e2baa232c465002210449e5494d86722cfa14ec47116de2b04358861906720a7459a8f1e88cb104412593cd129e11944b3894d16dd259e35993bd14691196125830f0cea) (ReplayFast.packedGroup 6 0x203c3fa882d0b362de4301897b12fe0fa42d185a105521a5428185230872036c59684e1081e0e04937848b0922050423a8fca905b0da412580a10b1e18c459087610bf619ec5918b63226e21ac39789630a4918c633a858b265e0da4125859b014218c452147fb8d6a3b62318c3c70c611d8605086ab149118c61f7860308a23fba2bdc4f31d6d11a6369846f06d21ad412582a90d2a411453e88670fea203c5ad9307260603e42d1912e88cf0fd405089ee87eb27741fa846706d21d84311850312ce146c4ef44678686448c28c89e088cb3c6c43387f508ca21ac397880f10d220942fd8f110ad24abc368866907160794246857b000a44ba1fac6ab13d90b261a18ece8143092c43680a108d20b242b7882d07ea0da43558ab70ff6229419c8631138e4e1443488251d52162c8b18467139518c641683f50142140c1b4867b1f76004428489cb1dd618c2452c86d01420b2441683f50a060da412586ab0cf622944cc8fbb002214247758631133922962b7938510d22094754858b08ce14a2436c469059220b43558ab70ff617264ec8339135511a623482c9105a0284281867b274a42a499a934f22e111a641680a10a0619ec23485c9113e277a2e4c6ab08d2283c164856f07ea0da4358824b270a21a443088251d5e3aa478f858b0c321fec2944469905a0fd4050850306d21ac412586ab0d2a19ec28480111f76119c4f6904514462184983916f1d5e162c4f48f1f0e3e116430c865d05022662233c50900221ac478b8469208d0b2641683f501420da412586ab0cf60b2423386b10b92163c82c8f448b93140c2e48a3a88cf0cdc233867b04960da4050850307ea20b416483370cea2d040e18eff0b9328242848f1700223eec4f342c9905a0fd41b486b1049619e433b83ef05920cdc2339045273e219c407905122de274c51b833925362692233c36904961aac34a867514763d8c5a042c986d220b475e815704961aac233836907ea1ac412582a90d2a17ec8228f4710c23abc8288f1f13a6172416444679476163c358869508cd20b6452836907ea02847c985070022142c28186b104961aac34a882d117222f44d58a0f1f82414451d89d90b1e0ce4233482d914a0da41fa80a11f26141c008850b0a06092c82288611d5e20b419b886d1e8a186443e8881133a3f044d2482d84960fd47c9904510ce20b41b480a10a0e203c76d82ff0022142c5568a37167e282a452c36907ea02847c985070022142c281824b0d5619f433a83410ff62d047cc926703a23f3451d88a5141204c482283ed10ce3f1c4078edb146d3f3633a83411682070c77fc24b06d21a5477f4f9386d2092c34a86751f26267c1a087fb16823d8c50b4fc18cf63f0459f4fc78c5a1c7c22c932120213f0622c8b4e9f271aac50e8f931f5741444e64f93849618641fa83690d620ce478f88730e5a3c6a7c8c6ab14393d8e0e18efe9e2f0e349c2902320a53bfe2c790089db71ac48b74ead82464562436c6b11db50fd6050886d0a0e27cc756824b0d563bfc4cd83f506821fec433882d13f13bfe1b486b104961aac30c83391e3e21cc39683f49db73b0c78f4ead956e2722436c86d13360da435886191d5a3c7c19c905113913ab65328ec3049521b619e83410ff627e44e48eff10da3d12233d16d1e8910564f9850b13e10c2e30f842c853b049414cd2050ed5085e7a6902c81430c2c1b4829d0142004435582991d5a3b6c20a88731e7621744f684fb042d1056185841506d21ac435586fd0c32119a756c30b06d2092c43f86ab1481085e23086030cf219dc93c910d07ca3ab410b92d9078e4e6a76dc30b082a1aac4ec42998616105435589d906161aac50e8369053a0284008867b05312c4630d871f22f92c1e1d7842c90db20b443a429989e605a49bb8298905b203c4168369049619f433a902925e23fe2335c141032e3d8c17c450f87de4a7a20ac6ab04960da4185841510fe290220ac30b0d560da412580a1053a004420a850f135619ac14689ec8cd70da435886190e0a21dc412829d0142004438f824b0d2a3c5a287c71f10d9105619b83391356422c52082ff0e3e1052185c369053a028400886b1049640ac8458fc706162862050c24b06d21ac45328edb0a1e19ac14e867b1dfe1c0417f887f162224b449580a115aa3c8c18c8b069dff0cdc19c89f513360bfc13c93c68a1f299434a824b06d20a742fd86b1210e0cdc28789f49db719ac4e44eb185fe4b5a185c71f061519ae3358a658d5627fa335c3690d62092c82288611d5e1bf430c866a90ff1ac44dc90d522dd21ee43391368cd70cf44cd4529a3062672233c9d9067a26aa1fad04513fd0a761b486b1053a21d443988790e5a1cbc1259045101e0da412586ab05521a544ff88b711763c4436785a10b4615ea14ec3690d621aac7b686fd0c320a7451d87fb13550a761b486b10dfa16ec30c89b9053a41bc89b89dd13f64d144cd429d86d21ac437e861905521a54433886b101e1cbc1fa87fb10f6266c43f829c87eb21ac3978867101e3db435889f91146229c14ecf11053a1b3a1b4cf9108ce4f2412585fb1dfe27f489b88611daa3abc7a6852906d21a544eb8f93141a3eac7b68edb0e06421c2e386190cd63ac446b88d507ea29927d5c507116622d44d48a1b0c320ce487c83f49f27119c77f86b90a12)) (q (ReplayFast.packedGroup 6 0x175c3a3822f046a264c565834d233e33941888c2680f3290c03c82ff167646842f485d7104e0d6c117407980f22b145888b6f19562fb408c91a9138904662f485630ac243c40e08c990102333c7a7811905620e5453f8c9f15352dbe59d8a4296c70acc8974ac58d1e19e416740798abe16bc03c408586aa0baa03cc0791486157c5b7860f0072317437185e90ac219e459d8b7d16ea32ac28f81a1195a314c0a090ab158a0cbc54d811d1e5a0214058839915de2ebc67983f914b1021604283f7016646fc5d740799d6e1b8c52186810d1e157c2b1919105da43dc5b1834104a6075c03c807d0242008408080c716762df46078c99184e2f2c28f81a1019e47fc6294eb794861a3c33c82cd03622cec9d84b3f8ac6158459f4de385fe1a042f4868f0bae157c2b182ed21ee0d046f181d6995b157c2d78cce96c71a0434782ed21ee0d045b14b7d8e42209a420c2b110812de6148832f056d2d9e6388cad05662fba5b1c1f51e812d7603d80790b652d4607f802c9677157c59d4b3fa33a3daa59dcb3b0b3616345be4b3b8abe4af45ba4b318d0217a434785d70abe158c598475b98a61d6c6164b31a3ba43da596cc6b0ace33ba591cc3d1742306c069813d1f3d2c4e08391c49623157c2d74b0ba38e321a552c3d70ad12a865528a9b0b1e2a82582c5dd0bca195a57ac59114792b4e0698ac3827a0632560c3d51f012ace7b68f3116b92ab60088a2694df1ac4283869b042e4602534d0ff1d8d299623b90e694b317fc34b859122e63f72527c69727a1289603680690989288e30f804f00920f9479c485f80d201b426646bd8d66217a311c6230d7a4c8a4f1c06900da13224bfc61f0bb6106c32a497b87960f5421647a58f4a0aea4b3c03b2449258e35991449217012c02784bc914b282c2848a2490df3fac05e474b810e1d2a436c04f24a1101e1f2840706ea10c2432ca1b0a0e291a416c14721651fce0ab90bc88cb186423247c587920eda3b0c2910d46278a398c6df266213ba382c6b70e091b460e9928a8d5711c481946718aae4e0a30bc7150de1168e39883228b4342cc0c145698abe16d2293c5ff263d12669c28fa3217512461438491068205e41b0446590de119433290f288cb3c7c330886e871f1c549b4438b8bee1b9a123c72106d509061238240870f025401643698dbe4c22125c34104c609f4097830705d103e6946902525221b9a050c6750d2a092c050836908ca0e3c35a846f0b421b5c29385fb208a29f44348867104a1fd43ff880f0716122c24686cf0d960e1c07c813f0b1e12642828a6e893312647b083a1086a0492293c36908ca1ad434a838f0a4e1b2c2d080a10552168c2b4452786d2028412586ab0b36149a2d1c50508de1ad442988510fe61fb424690c71ec116862d080a10cea13c22d0c5a106d20e3c23280a10c4619d42d18867098e140c1a187108b47092c7c885fb226e0e3a2b4c0110e3215a22d0ca1706d20e3c12586ab08ce28722c0c34324cd15a656180a0800f001c0da446581420d0c33a80a106d20e3c23292e5002111962c08465014219d49b8923114050e2e1c585a10ad11196050867508ca140c833858186860282232c0a106861192293d25d148111962c0838f06d2092c15486950a4e11c43fa848b071612347ad90451eea3fb4430813d102a3d34291908d01b603dc08a875d0fb6111c2cd84648a4f028435585268b030e3c050824b0d56219c78d8527a462283a1c7c38f13f64974050438f871e29941b4824b0b3617ec05086950cea45e433889f0871f29941b485a3049617ec36985810aae1a5430b838f160a2acc52c82050c26149c567904507be3cf2293c6130b364114795886904da209495783f583624aa21c7c69504960da4532859b0bf60284368904510d2219c412882f1022203c8a392fd0ec218dc21e8a4f07ea2b4c1c785268da3092c1b486d114c91d86309899a8da3166c30580b9208a21a44128811228e4abc8408381036210e497184128c6302e430593408c2f29941b4824b0b36028433a886507de2b0482281b110d2209495745a3921602822c0ca69014115e620f837e851b1c7c2aa40a181420a3450045278d66185c2bc44918c0a4a4a233c6b3273d0a36146836904961a543b085fb226e21a443388250fea203c9578f110da206c433482f5212e1232230c86727090a36146824b0ec217ec1b4858f01421a542338af516420e3489b88670fea203c230446788ce028450044698c0a461a233c761051a119c1b4824b0bf644dc4338695101e0e343fa8461a6de49ba146c46104961d841b4858f0b36162c0508675051a11a451b8b2516a62d9c78d88670ffe189499690a9073a439459d44698c06118412587610bf60da42c7858b01421a5433c867708d22d445908471226e219c3fa848b0702187c2289279268e088432c4469851a11843b0858b01421244585846921522cc2248c6750b16186c2c0839d1f52180c12587610bf602841b48695092211c489b88670fea123408784510cb20bfc29344919626411443387ff21ca42a4581428d8b160a34588828d01420da4125859b0b162c943b0846921522cea146c24b06d2163c050859b051a2de2230c3690496163c2cd80a10c622de424884610f89124633d889f04961d842fd83690b1e02843188b2116c644dc435872f10ce) (ReplayFast.packedGroup 6 0x32440f4813f006246cc1698cf318f6444c1378ce9047e10845e041518026328408780c118c63cf464881e90ef21eac09f82f881831de43d58095827e079415982f88027157c06080131922025461e813d1dd61de40a88cf31dca33d20e2c5fd22a505460098c9103d6025461e80d9027a3e4401887670e6e327c162409596160542009c15100261d640e28ba1006e02541128c6319660ad40b78c3d027a045407980f51e5a012c60041c5847a07140098359187a04f4884423d81a62a920f9c2571ffd05460f98c3d00263e3c60d8151174208f41ac8c90847b03548f341f3983604f40f94151983608f40a881f3996603dc0098759022a0aa415a91a118c505460a880c101d600dc0098785026e33b460083d51de23e3463d81f903e508f660d80f700261d6461e813d022a071615491a118c60ad465940c180261e1401880c118f6011413887a11922077466b8c3d027a09cc11c823f178247bc0e28cd7018231ec3d08c9103ba011411e8031164507163d08c91018231ec018804500261e1413881dd19ae30f409e8ceb047a09cc11f8bc10472071439b87eb1ffe01ec03b844919da147c266427399d6071411e827299af004c3c280c118f609c47c78cd7174205f46774cd7a3ce306c585c17119dd1e860098785018231ec1388f8f16162f043d08ba1010e02a23d0c2250f41318607b8f3097070ad408a4b0b818231ec009878504e207cc02480131f1e00ec8d0822505522e8488491e7026e306c5898c008f43004c3c280c103e631ea138cceb01ba035c6488ba1044a07ce6598bdd18c5030611e8ceb03e63d0406080dd01a2324412a8bc0847b0ee411e40c181820b6c60081371f2200c4784876923ad03060f98f4104723e7c3b587690f421d441388c9104aa03045e0427183e63d0411c855f03d633cc2d7862f04e1004e3b28f9f00252a961ac8c3c858b30042af8561077208f45c18cf3077e33a41db8243892620e211ec55f058e31820e2c55f0c5e18d42d78cf2802731ec3c68f9905b2004c1218cf303c208f40e281a718c60bfc8d0423d99ae33d411e835b1921090e2ef8cf50bce157c77282c7028f0f34216401385b2335c3c6855f0026017c09e8c3d19da492c9048ce90042051c9c38cf2828f090c2bb8bc103960384894401385b2335c3c680311f06004c6798c9f1f260b140d38c63007646848208cb3028e2f0406780cb1f75051e025855f1626306c188814713a50b1689a81c91782051e2bb842b19d1004e58582d919ae051c02580450f1a08045528c63034e44d40e28bc1047208f40638c910026024c1628ba107723dac3994aa5840200ec0418aa5077233ac39980d701ba3eee5d0822519213e0e0ee81e119223e0c6794b0b828e012c2af807b1f76076c0ee81e118c632446798b0b1ff53eee064807b008a157c3998c9f058e33ca7ccc7651f313ea6249855f0ac2125c676933f19d13e7e16d8f99a3ae30027c9c04503c21cca7c8c045008631ec16d8c009f07157c5eb8cf49f030d7c67a4f6b81ae032c6758bc10092028a64fc3b9193e0efc7b1ca7719d13cf63478679059e43c279cc3b916ee3182798c13d02293c4e0a080d9272609ba588c0cd01b22ef232bc5df0bae2c4432b4eff8b1e163451f4eeb81b2063276dc55f0e3e16ba763c0390ac6158404d810100593ade7cb8de38eea0632656ccad187d339668a83c519fd100e2b08402995b30ac2bb8c52993f0f0c6764c6599d2159c6324c999a5e33d42b38c70954f263c62940858bd21a3c553407980f2021433c8f6698b70f645bb4b8384022a925bbc1ff0ad10216042807916ee46845bfc5e90bae3c4a5bec5e90bae08d25bbc2ff01092dbe5ce8cb307f232e25a8c3d90ad12cee0f88f4094ff175c2f4822e8caf157c32d865707ae29fa588c55f0ac60a2c14081d694ff07d42da408580f20a1c2f480850bae08ba042cc5d010a01e431786810bbe1a3c2eb85630ac200ec53f90f103820b4c8d981d905d60bbc655865719320d5c5e68ccf18a62cec0a0879d0f560be415880b116a22fb253fc079050e1a3c33c82cf0076317458880ff1e5a17a42eb8a7e967707a406c8274961700ec0fb8f8294ef157c2b084ab076d25f662d856718f5021651a8b0b0b1601e42af897d14ee1a04347828b05022cec7a080851a312cee598814918ba1a042ef868f0bae0a2c1408f7d1e820f5417583550ca929de2af897d1616317453b858b00f21a042ef868d0d1e175c2b185610cf2196432b84390e3e4114435872f1676163c51385230a0621948ce87309677157c51e497d92fa163c4c54b11a1ee378c1694b0b9616175c2f48563060a0bfc0e0822e96170a1c03c4aa7a4e60caa53bcb770abe2dfc2c78b82931f46ec614407994862cec03c4119a5822dda03cc74700f2263c08c8b11195629dc1548c5d0d021a3c2b18561199e0ac41578bed18de0b4c5e682ef01622d4253bc55f0b5e29da53fc0b1046529de08c8c5d00f21a04347855f0ac619e43a3898f154e0b3c16681bf14ee09e4598828503ae050c04182eb06aa486c5be84bf1a3129de03c85e921562b2c4c78ccf02323174340868f0bae157c2b18c990466478c613831119ca0d040eb8a7705de2c2c07f80931e59046603c82ff02321d1c55341198abe16bc5218b3b05fe468403c85e92156333c8688ccf0bd2))) (q (q (ReplayFast.packedGroup 6 0x36c0288273000a089463381a70ace34240ff8b0f009200dc0498f2d01921a34347810d023605fc04183d91a1d06de06d805104e608946338b0f009200dc0498f2d01e601643c187870eba06dc8958c04836f32e401b8398834f036c139822500a2319c58785b318fe012401b80931e5a03cc65c8059034e1e0c3c3875d036e30141ccc3b717062f8a0dbc0592255069e0d3805b036d08f60d3805b240101460668051047a09cc1128bb9006e177c2f38437073214cc02880cd178d0e660668bc307320f545e34399819a09cc3288bcb178e0334002827300b6032413b8bbb242a15dc3ee8793220509de0268276870f016402e8790847b0324066827300a208f41e4841f009e0e1c53b8bc6870f00dc340868d096e09de7bf8b3080a301440bb8049070e00dc0498f2d01e60e64605412d856a4312028cb11009200dc0498f2d01e609cc2d98651044a014402c805b000a00d4210812d19fa303c6438c6f06de0edc0d38bed04ee04543ab875d0e461e1c770427797da089463782b5199d04b613982250ca2024c02480371e5a2c44212842117ee1a3c33c86810d1a1cc42d9805b019200141c085df180230243888079018e08e4096897d18ca48542bb87dd0f26072a096c421084a012401b80931e5a1a043468a150a16281c259812d04ee2b02604c257018d3006346868f021a05fc6054bf784e616cc002855f190a31b467d8d290ace15dc516465187ae1942588c093009200dc796868d0d1e048c08680f302fe0e623c8d243024d100e3c881248733048c02c805d000a10942108c0119f2049c1b7924284e7036406d868d0d1e2c446768c930092024c01b8f2d04e6048c64b817702fe0432139cbf7070e1a3c33c86810d1a10943988c95192e102429e87470a01099e2af827284630efc7844005800a4a5c0028c3d0abe158c1cc823103b2345420181eb03c2325464082250b660b5c13381d68817473c1128bf083e7038c0f944039a2a079c6344231800a0f1c1cc82f5081633c45d48231000a343c2018cff01b633946798c1b07ee33d46109223246630243a1873717aa0bfc8c84cf5800a343c2018ce508162ea41cc82f519e233cc60d83f7046233fc06d817517aa3eb2678c031006600bc6788b8899e731f416d8c0288170014687856123b10e660028d0f19e615841cc840b175133ce1188cb3000a343c2018ce51a2a329467983c719ed33ce0f6823101a60014023856107320fdc42a4cf19726474c5cc49618abe166c2c88960876f012c1db4cef832e47d41374ced81b2034c5cb4ceb8272302263ec047008a31f260dcc1b000933a655689f4996705046524bc583b23d045f84b0f81b62f12586cb0f0b1e2c32118c00504624a5c6874aa3953a3452118cce9196600142018ceb0bbe175c2b1817d02f646bc040835f06ba2b1432c81c117a62a741188c6e953b157c7d78aa31dfe166c54e4ceb987a0012674cce9000908c62f485d7036208c2674d297188d335e1008ef89967001494b8d189547157c5518fae9943177c2eb855f0b5e2ddc32d4c9f8bea3b32648c6810bbe0d4c1af870c98f704dc8624739826e1ce23a9c7930ea5318e1af8bb08ca3157c3288e22987b158490c4c1b8ac20e62600cd1f19f2125c6054be19a2233dc24b8c089783051485943878096041c1c34ba1810e48b488080a8800b00146774b0b879629da002c00519da14fc67a4005800a33b2009c06b00da15a2002cb0b002612a4600800519dd1e863d08a269617130c6764005800a2f840ba817b18362c2c61e4b598092417a591c13901fa46f2585c139000a2f840bf8ba101a63c0c8f44aa58ca644823f5c14f0f8b0f5426547a18abe2d621dbc0ff1e590b1607f920884e719342d7401399de004c676427180923b1a11ec55f0ac21f12009c013000a2f840a8c14f18f1004e0098ceb19e200145f0852102a1004e0028be1002605460bd8c3c802733ac0028be101b6004c60d817f03222e843bb80c19f1e479a009c00502ea2f82002c0050026328408781e903ca324479e8c62800b03046758013194204fc0028c0101ea09cc08a815101ba2cc4648415181ea010c6758013194204fc018855f0ac21d5c3ae87631e120ee41de8ce9076e124c0934005818233ac0098ca1027e00c416281510eba09c40028bc100821ccc3c2823d18c60acc08a800f03690e1e2b18561006e0e1a11ec0c119d609c41628013000a2f04087868f0cf20b3c009810f1e7a32440208ca1027e00c416991b318f646ac679400582a21d740258013194204fc0028c6300762c4c60d80f7047a0452002c1510eba03046758271058a004c650813f00620acc08a8005001e1ccc3c281b484e3037406d8c911f0230f20a8c0c119d61e1c0a880dd01a209c46488bc118f616ce0f882551e8105460608ceb058a004c650813f00623c240238ce902a20f2c67641518062030467582c50026328409f8f09008e0542162c3b9077a05467b18cec8183004c0608c1b01ee32841398151225d09ce0098ca1047b0ac465940c181822c2c61e40c18026328409f810f0182036406980cd19222e845e08f3d006e01242128b1317a633c46008fa9218903060098ca1027e03040c641518abe07640f681e919e6324432883d70b6503060098ca10ef21dec3cf80c118c608f41548150847b004c650810f1e7a) (ReplayFast.packedGroup 6 0x3f5c48e403b806e262c4b7803b11e2261201dc3f7109a01bc03980750c5e166c2dc846b0e2100de45982ad006e1824471403784e600dc5c3887c806f1ac415688f1007600e401b896511fe23bc2ab869906720a449b188730f6a3a44495815710c6061c27c895290fb01cc4788075055a16e4139803b0c3218248f582030bca21f447e8339233621dc43a8799101e092449281c30732257c362858290fb01cc47880750b721ac401d861900721a642fa859b107a18e48af8339107e23843ef80d50ad5122615782b11b0d0ab643e88b8807b0a44286403b84e621f419588d90076234c38d8cdb11960cac4688071007a01d47eb84fd119213341c68e8680770cac465832b118e0cac46885f50c2218bc3538039006e00ec0398075045a09b446a85b9055a1ac42cd915f01ab0abc06a42ad865623442fa862f0d4e155c36a8039007600f4039807511aa16e4358859b229215ac6c28e05103e1224156487d90fa222444686110c1617dc01b803b007a08b4971826d082610e47948b3288cb0cbc232488d8d421a7c4924889911a222444c889091130cac44488c911962e0c43e832b11964e144308eaf23362352444c91910fa17dc01c803711ee09cc44483390ee6239447481a1167206044b888e688cb0ce423248f790fa17dc47b491990fa17dc195891916b2232447bc8f706721dcc49f4b5990fa17dc308843d12322d649c28869102218ec5c3c26d25bd2d6643e85f70656232c47c83390ee609cc47249199122223444cd38510c23d3444c48ad8d7222b243ec87d11e300dc01d883690fb21f449548e3842247aa232c20508c922b628486fc90fb22b4139832b11c621f435888d511e24d3448c938510c23b545ac90511201238e01b803d10e61ed43969385268e09cc19588c911c62d6482888f690fb00dc01e887d268e223243ec32b17064d8c43e4b83865621f49c288611e9a0ce44448899956e42f4977889896b30ce48534b39807200dc0d084f30311165e2cb885c96273d64588cf1d16652c3e25584c494ef184431c473980861ce24c7c69f1fb925f6433880f0d2e1b2a32fc6110bee197a49fc27311c5213627e8039006e06840c4479187be40523c1c0431fd11c4601b803d1a923a241fc8e988d0f0ca414f8f4b03aa1b14426453b8cd23d6226dc5fb0bee259221ac5ff09b50ede6e682b51bb50e6635985911e210e1e34b917886f71a947f1434b86964c1a1b4c6c701420a5c1b4432b84f24b7a13bc5f71e8d09ce050829726e909c6026804b0d221a0c179426b809a01242f785e304d506de0f8835305d104b6151810c82371b047cd40d58566365a02ec7f91d5a0bb202cc05100ba01645f9817d1815016602e805900a205e40bf8c4a80b30174028805902de05dc62540598236017401b805100b2032400283810d1a1a3c08680d5025a2f3c5da80f501a2033c6208c2d07aa0894328827718522a9c6158c37056a045488291f6825b1a34347810d0236017402c815302fa06dc06880cf1a06152c1ea84c50926325c1128be9198a04b463541b782fa03545e4411b80ba046c0be8d0e8237014462340d5806e158c2b08b5880bb017406a811b192a2cc408d805106b2311a08dc05d01ae046c68580d700a2310406a835f1925046e139805d01aa032c5de8421036e054c1ea811b04e109ce0db8359166109c6340868d084a12f426241b780ba03540658051176a30b4212842100a219442d98cad18a630fc0248bf307aa032400283810d021a342af8c4f097a125c59c893f131e3dfc0fb8f3d029e2b0208dc05d00a2046c0db854b0a7a312a0dbc0d700a231042a68d0a8237014408d8c470a8a343a08dc05d01ae33fa02ec05d00a22e3c5d4854d1761017602e8ba302362eb48d68ba8823701745d18051171e1a043468503023612dc0a991ca834f1d8c093411b8d021a3c343855f0cf20dec1e58ba880bb2e2c02e8b8901ea046c24b800506de0e1a08dc05d1716046c5d280dd172e2e2407a8051171e016c1ac8f3d17322f4c897411b975a046c2128b86823701745c5811b019e2e5c5c48059173a431415482b521e22e4a08dc0d1174a2eb40288b8f0a76124c5d481530f8901765c58051171e052c02e8493092e2eb45d4853702362e1c06887c51749046e2498051171e179c3468271036e2e940bd80dd09da2e5c648851c80bb01745d280dd172e01446318b8e80bb01445c78039000a0dbc5c5805900ba046c5c380cf172e19445d7816d171a03f409387690fb20e8c2bb8b95009a07c4052912d1751046e002836f171609c45c680fd070d014602e800501a60334139805123b62e1c32885b3175e2e542108ba306de15dc08d8b8b034e2e3407e81b7074610d48dc41b788422e8c24b84251759069e002842117460dbc138842517122eb424b8143a48e20e208dc0d300a209cc8ed8651175e03345c385b3172a10845d1857702860124589811a828700142af803b036e257a08dc05101a609cc0668b870b662e548ed8651175e10845d1857700920014340868d0abe069c01c8143243610942598ac103ee046a0dbc5671725069e028933a82372e4c2b38a2c80a309cc06d80c90bd21a3c33c8037044a01445878c670092024c2d98cb918fe06dc0d38c1d0656046c1db8c0905a22f8c66c82b5062226ba0d3c22518ce467c5ee8be28237)) (q (ReplayFast.packedGroup 6 0x12400a4b87879e44825c1c3bd24512dee0f68031027e444a5bcc021018d2d8e0218269017a00043954b5f87760dbc90983a10e931f243a44b5981ea46e2315c6d30c552d3e9e085091da12d166a98dd3047e375a509cb1f142628aa59fc3e50c4a10c259ec33913352ce6025804d05d12ac64098524952701340fa8082951b48dc9bc839a95133de45584a858bb61754024804f086d2a0e54285070a122a0a542ca890a162a12543ca93151a14145434a9b8d4a1aa454d4a13968a284a58fcb1f143e14145084b1f8a12141c50148f58a423a5a476c8ed12da23d258cc25d083a17c2331c5bf0cc6135a3ddc3390f752c4634d86ce900b20142914b098c263cfa580c47115ef0e347f090ba95833bfc97a914091f7144447d4aa580fe419254cc5f9087a4e82540cb11278129f6991897694eb2a0454c86a9163129c630a861114e10de61e98379072d13b62768105024107f60fe81f9045929ce07b8b6284a71fe41294a6d8d62141c37e431f865e0c7a534c4f920a9247623e85171239212e06d86cf0d96212c8254a5d8b8e170c871432d82d20cb23c7c6010a0e409a201c6010a0e4daa166c5070c021c04381880d216102fe14b82cc801707743c7874f017e002400584028e0b0ce486046f5843223fa300c50710f22cd430090b7147d1806300850710f242dc4358a728c031c6c30086f514da29a42838879216e1c145808b1f0e0618647a58a5c94e71c0435c87050e021c0c33085bb0c321b945394a6d8a0e21e485a4a698a0e21e438186190e021ae453e886b14ea42dc3828a730e3629a428388790e0a42dc4358a750e021ae4381861914e613fc2428a6c94e729cc5bd4a7d90f2141c85b8b35147d29d688e85bb226d29b630c8a551eb629b2539cb3d1e9629d2382c6150e0929a630086f114e602841a0929c8ce71b04339498b8d82140c1a190668b5b140c4c585ac9453043c17a82ce93170d0c4c245ad8a0e16b451e464983de4c722d6c98b0472141c03c85050a060fc450841cf839e16b49b043f18d8a18949918f43076a42a40e981f5123a1a2423f83f1207a10dc1eb80e50c92027a48ed0a91e8607d40e983b50d8a1894991891d09664cd4098814907da005421b498b8a0e141451e89ad1e9628424c2c6290b6125c636b93ae92bf17ec4af8fb884cb0994941496f8d4209da230c7f508c1257e7d1895e92cb1a8423893150fee1f8c01780350bfe42e24afc033006a1a7c2b6495381fa057249fcbdd056a1e1c3ae8888802b00545604085802a0212495c015167d21b600a886c924b0054534432d802a0cb2125c0150495247600a8b4e923300548444901802a2d7a47fc01521fd23f600a8fc88907005424148fb802a4ab2231c01508c523e600a92aa91ef005495148f3802a3dfa478c0151d5523be00a919c8147005405148e9802a450a473c01521dd11fe00a847e84fb005413e40a5802a0292472c0151edd213e00a884e91c700547be43ed802a0fb2470c0151e59211600a884491bb005477848d9802a3ba2016c0150059020e00a808291ab00541ea8f76813304ec092408181020262463c513118d1aae36b86aa8ec30cbc3b048b38d3e22ca44cc5ed113101ce023807291a71a8c5bc4889826e2222468c0f723bd1a1e1dd9240868f0d1c34345818d821602181c0a10605232e050926c823b028408e42cd81420b32168c0a105a10b3e05082ce8d5b02843564677814246c20a6c6770cf219ec33a814c9193028480048c78e3e4e22462c6a5231122e63598fc487cf180c1f348b38da629f2450c6a121c122662ee900a912b187c93848918d3228a23ddc6a30f75223657b8004911303d408a488581420b4a006c13701ea125c00691c8863f1cb43da8291227a170418f487b85e60bac08592b48d870124027842f118a1b0c28e88a1112e013c02483ef0862187c458862511524f0443a880f11260e6445a46c3918a0124027884d085e140c760887b116a226c44786b10d8622f425c86f68d873c8c7b686fd11521834361932290fb26e47de914690f7013c02483e5109a103c00f806d072d12e6034804f009601b433a867b097121362ea85db0861212e0a086ce84ff113c13f842f04b6446a403c85d22aa3aa23efc84b1e3a4f023a8cf5d1f7e07fc228861f07ca10b49a883cd0ad10b7e16f8692873f125c7d04073877e01ca006c7510fb202f4006839e8e230dbc1dd8392857b07e415e91b10b720b1c30d86d08e1b0f0401a80db02821cca26dc0d301b63512263d08f0a390fae174909d05d90cae34b86a116110ab634b86a3100d09ce1ea8aa48383034c91941ad87820f1474140d58d6a45ba03ac43d1fce14147a693a680e700cc85f407182e2041c5e0918b01363fc4760816a80df18241168233007706b40e04039804a0fac8b091a7082d00561398014806f17542f28234802f1a8c5994015806e00ec1a19231007218a4360870d002a0d6c96f40158d8216c4281801500e204cc44288f10656005c03982ed05d20a7c0eb84db00de44f443388b3112a131c448406f920223e447d84c710f500e601c88b8807701c4037807300ea230201cc03b212600e201dc715007300dc4b7803b13161a6438d89850b3617d419588dd0c2601cc03a85b9007209cc47992df04da0d6c31c883f0fbe15ac06a8e47056a364201dc0370076) (ReplayFast.packedGroup 6 0x2e522d0c9c913a20e344e34407a4361682192c2150649097630f83ef0dbe1144301840f21d609742034c93863a2122648cdeb1d3614847494c85841e00b2470c6df1ea9192e06688e08c8b1914325465b8c0a3d222edc5db0bc6196a640c5df0bae328432a4b958a0e11c45ca464b8c9617c263fc3d907aa1962636cd4d047e36a2633c00507860eec67e4c65837e020a631c049009e10ba0e9c1d3005931562388f2498a3275419c89a68cc71bac33186e8989f1b5435b90031ed931267918f6c9887180c9b34c3f842e204a61ec9c9136627744cd8c398bfe1dca619c507143109660668b22849f093c12c85f082870ef40a14c23944e00445674bcb81ca2f2a60fc521031d306e3ea83a28eab457452240bd8eaa02f260ac77715a5303e07e91b8914f230c4b688a6981b00849624c0991fe0bb2603c6971e5500e6059803890f71a4443d474b827a1d2a0dbc305036d30160ed910296db0f145b642738a9209ca13dc62104f5300634d93d08e97034c3a54a598c1e29625ffc89b112622a435b902a95db1a2c17648f587a2496a386c8f50e192ba600191b888034bd42b5425f95d22bb212ec381000a097c12e840094ef3c847938a7697ef17542ee826285fb00c417e4bf581de47b258cc0e51ffd2bb683c8aec813f2c6404f4beb9cbe0fe46a04be583ca077c6f84be3827a05046c94bdf819a034c698448789c6121a216c42d1c852f7609c81411b5910b670785771c65067e0cf842c97a307a47b24baf975e424a5e5c3d508d52f261f783e50a01002e09d800a978f13842804bbd977605fc5d44bbb8bae179c207410d8d1e1a340864bb5841e21125d7c71909851d9e03d807709911c3638687671be6079c7124ba7844208a42f84ba58bae17a411948478bb641b2061c5d501850c5e34e8847062d2ba62cd859115d12d7e0028cad176a310461f8b5f171d2dce2fa869922d245ba54bc22b24ad2a563178a970b362a525b6c3c3077e3a021dbc3b71af235ec1578d7c96d72db45b58d95056637fa5b6cb6b05620abc6c1440d96e610345b64b918d460e2a5b5cdf91b1e0ad47224593808e01140208d58835b164c0d68e8d07763a12386c7670e191d6e317855f0b5e1d6a587c5950b261cda548c02525a928b65488a310b2228b22d2c3e5086106b61de81ac8b2716742d2859316d52a462cd8ef2950f00c401a8d9c91c3022c1d4410d821a23820cfc0d9033d10b6216819e950703646774129827204a40c6442d81ba10b23b3c1eb03c607a447a8dfa8bd71d9c2f5470d8e1a23d61698ba28ecf0f041e28e2e8e1b07940f68df48d1301340f88082876f0edc15882b31b9d193e47a8ea28c7f035c06d8d368c7b09ac94144cb81b6132a2cfc3c1072516562d3859f0b2a2daa2f5ce35078638b2184c1ed0e190b2e0df83090595178602480df0105132e0668d6c833f436c6a88d5c8337066c0cf8082898b0f6426544b78c7e16ec31e4433a72e11aa216c0cf1aa50ea675b80bc8463011c118424381d611aa0d3c603276501c636f86db0a3e2e9403881a7048614842168d0117ca05fc0ba83cb029e14042628ba7183e0fdc24984ab0382301c3a180fd0ece46e2121c1a7174a147c5f58d13079647920d3c071174a147c0d38243239a344a121c51f0a42473468041a780e2069c65485211945069e038851f034e090c290810f0dbe1b743458cbb059e0ac41d44243834e147c2618d12834f01c409e8ba5034e341c06d8d130956303407a8ccb056248aa0d3c4930a4234042558c0718f60ac465d4071974a01c45d786df0dba1a2c28f8c4318a231246268243034e035c06e8b91185e05dc0bf835b182a2f4461c82cf1866234415887570ec60ea424984ab10722fd21d4ca83150d090e1e5813504862c3c5fa4243826e47945e841a78796069c2198bf4834f0ea41e58c43096e069c1e2928918a9069e021824317a205fc0ba84c517223054249912701fa069a121c04300621cac3b18243098912de0aa814f18662f4486382b118710ea61e586dd0db613340aa8c3303d207b461783a918a910ce2558149099510b62908d048753193c390407180e21b7c36e851f142601c428f842d0752344a216cd210dbe17ac2ec86db0a0205f420943a982a648d2038c07106ae0d4c2f685d91a4e092e0be823280e317ac2f0843301c210b41d486890cfe242c345824b177601c425b81531522020a5ddc6dd0dc2276a125c5eb0bc210cc216839d075240f4344867f1216092c6718bbb06720384345867f1a5a0d745de81c31566269417681cd028a020a5dec68b0cfe0baa5ddc68b0cfe1b844e98d2d15660d7494a424b81c21a2433f890b09261b7c37086db0a3e141c7e18a17139a01c425b815310da092c5ff8f4519c221cc0bd831f18f62f7a125c6df0dc227342f685e10672267c0e6824a80e312ac66f807118460c446604bb986ae0bb25d7cd0d18b214846964bad8dba1b7c28e4ba98bae179c2094ba58bc217ac21642dfa322028416f42c181420b043494ba397462e940f581dd1c212e965d18e0b03c238925d1c1df03da07a47064b999c2607747134b97829221b23e1d31706221d7c3e1833091fb0a7c47e4a6f88e229ba3c7c4710f1d002e11f800a85bf129416f4b09840a2c225caca5d120d2e4e050855f0d8a453a5c5c6a31dcd2e2638a8edc802b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ede3db8c3102762fca3dbc13902822fe2256c6c702ce12b477d4487827605046d24453975a114a206c40d1731114e79b851c85db121c176426f88a609ba3cfc2e9231e075a3cec3bd074240c4224474f80460064010821312311d0638483608e6f0eec67b43cd8b6a01ec1e688988e07157c36f83ef218519fe1168e4b0465193e35891570d9d19160f082308c57209c5b38a9c8bd72f7c2038d3687d71b1c1f545dd8c5e37847868c2f185a19122dec0430eea1de43b18ae90e6d16ae1ea924887e3157c1f845a3842e2ac21c3d2fd070e214c2df93a88b271ac434b8b128af30ef47c244018bea10020e9c6c50ff2487c1d881d289db1a5c59944eb8b362dca272c559189d0dde1bb8a8c89c71ac49b1431785220c5a25bd02316b510d63518434890f4b0c17943c98c361b142d592810792497a1c5c6970716219c407894c89071a8c315444d876223fa067c7051d7201f2005c0cf001510a64bf939a881f00c482e88d0881b077c0f48e0e880f2f7c0658d54880b28744e6832f136d0fa6002838117510eae10691a28753193c6f6439b8112022c698437f91ba496219ac297059d0cce2ee85e50cb10c9636f83ef176a196a015c02b064a284c28e8d10864b24ac01542d78b36232215fc2ff037a02fa13ac6a30522168a015c02b19d1000e1348b630e561d3c00190d6800300047b2426f889a32a212ec2b10f99093e01a8f64848f036c59141fd8cfe2bb20eac2691bc506b609c818c833f1d0484a40b78e420d9a015c02b0a3a2c7c74d407d86723a4201dc2870c0a20dc11981fd007501be3508324805700ac0cf82d723f500ae05b802b1d3e01f4390806f19221394842406f905a3a7c1a8835b1922139418382ff060a4154304806f0cea19f48f780b505e6020c169927b045e10c41d58ef6833f02dc10a407d8056415c0158e9f00fa0d5447880b70e4209e40cf41ab83aa0ba20cfcc9109ca1b7c73b819f24360a6c82a419f834a062411482210be218940cf41a598a2290a0b3c0a1229d01f603e80b71d3e1c840b9816302cd067e2d78a2d1d39059e765822d0d0a083c2de407d9d3e02dc390868500563a7c05b872103120d8419b8c9109ca055c73386df20aa421405a86750cfa3ffc0cf8167152e0b4c312842905de16bc203807f00fa04d41cd91f3034a06ac127837f150e3a2c70d82bf1d2906ae2d78ba30b26067c74f87210dc63244281848310e61ed40d581ad06fe2a1c39b879d0f7e0cd41998e39040a09ba0d5cc910a063a7c24188730f6a21dc41785af0b26067c39086e3146e28fc123825d03560cd4102833283571f040d5879f24a600c413a8d8a84bb164c5438b451d3a38e45b691b6848f294c52d896314d506ae3df87c10f3e06aa0b3c36111e232442728e9f0e4242140c480b51ffe067c82a867d0cea1824371833702ae140c733927b045e10c4101820f073a48dc47783b10b5e059c20382e3026a2e8c123824f04ba0dfe21e825f1d3909765b58aa11d29093e51b8a3f15f22dc44b18b24848f16bc6c0848310ee21cc41787b5066a1efc3e0878b0f3e06ac123843d0882097c3998857121d091e3d58b6b11da0be45878e50835728dc13a896d0bd61cda0b3c5af05de070c0b3840f1d39059e2d78c910a06120c5598873146e274c3da8fe51d3a2a5454f402b82ce31140d5802b06b63a7a015c1ab02ce091c0c4921b00563a7c44f83550d2249a2015c167049e113401583970ff9093e0b38247035602dc12e840507d2108c36f841f0a0609b421c928706fe3f5c1b28337049e094c94583a9081a103c752440d94e2120c43b8811096e18ec2fb840c875321c451b437f8312486c1aa87210f6e0a6e33a9264848f02e40b342438c1e2b0210ac7211d3d06ae0b381631e9e1ff405c820f079e062411684530b7a047c6324167816e0fbc5528167030613ac2768423035506be06683a88357061436f8a971195059e74f8247016e2a940b1813307de059c212842701ca23e42738fff0d221a0c0d5835b05d906ae10a81d104c5059e12380b7154a058c099816704862e1c1ad825d00560fbc36f820f035e06ac05f8121031208a42f8842309ce1a0c60441af841e0fbc36f829b024206241128229035e17c4348842309cd09761f788f911de138c2bc4243848e0d8405b816307de0974121837f079223e427384370d06175493d903f05a621ea1bfc0b702c6091c1b0825d234a0fbc36f84e30846107c1bf88ef041e17c4304872084bb0624892822c848f0974123448394e21c0a12ec3ef05fe02fc47b81bd09c6107c477825d2745091e05b8aa502c604840c4824307de091c74f84e70e420b5e33d9054848f059c1f786df09c6108c12e8a9711de23fc10781af0be20b5c3048229048d103e5168a42816f23c405b43258d624e5212ec3cf07920dfa05bc84f090e180c87580b704ba120c1f486df19710976243884f0c0643ac05b83e9081e1b7c65c8281064a310c47783d304ba32a41b04cb9a4f2180c20783c71131213e2288487890e187c1f78605109d32a618383050105121e0b186df19523244733848709ca196c10788ef050e181430f865922a20dfc1d883cd1ebe16d403e81fb216620dc0b98d9f1b6e387c49f8e069953058c1f788e108ae083c47c88ef090e107c9d14ca38d2e42ba19ac3331fca0cd2650c2910d62) (q (ReplayFast.packedGroup 6 0x340c1e080510a3e00d42af85af07b218bc1638569194e07640fa8141190601147d24085800e343a020cd25000f001c0368041249201042f485d722d63462020c747000e0214034806d099a001c009804f18ce012c02c804d007e001401a88ed1a3201041ad8a5b045d01062f485d7247e001c0428d19014a01042f4868f015e1c2438b832700360064036882d23c213dc9bf40af810a34640038041009623b43908007009a004c8e7804f18ce012c02c803f000a00d41c085e70bd23d942ee40418bae177c00380130082196468c835b18b9010600380851a320294009804f18ce013401f8049009617a4347872100821c2419380af06b6296c086817f049d02be02588ed0026013c6338059009a00fc0028035239e3d943ad40a58026013c02586810d1a157c4858a2517c2251449e89410b1e3452042c007009e012c340868d09f6021448589e30f6d021627d8007002601b4297852b0a5a32040208d1512c222344b540418026157c4b489751dfe3452003c747000e1a040428041015e177c0528151022a3462052c08502fe029208ac6530229029634786790d1a001c340808502ea1cc405783e90a0102160a38085023e02920a3c5e90bae08cc08fc17d010b047c0208085015e001c020811f0ac615840c088ef06b602142ef86810e16051c00280351a56315c5f78d2f1762284c028813d0786124c5be90f1055244243b28f9316b2322c16d8c10828f177c2f38651028e2dda08fc0af0d1e19e434680070d0205dc39887470bd2010411288210a010456830872080832e9400380af0d021a342f4868f0cf205dc39887471e9e1402003c007008205ec0be80a586b2021679e8b7c8083001c04280a5008205fc0ba8b7d21e204741334041814a001c0428651083e319c0208ac51e7a04543298bd3153a314c6558c6f00a207943c34115814a001c5628085179a194479e8bd3158a107c63380410bbe05dc207846915390296529800706b6021405280f10ca2107c6338041015e045413787cc822b194411282d10cae2fc40cb8c56814b175c33c8330810b001c2ef868f0bae02140bd83591e7a0b3c5e9835f06a6029432a8a9d1a5d029634786810abe16bc32b82ea810b1d1c0428007015e00141c0862b081604340bf8175177a0454878811f023a239428080a5000a0e0428b842b09860f6a08ac0af000e0214315897f021b102c0868f3d158a2f4c2258355000a0e0479c8177022a46b4020840f153a0a0459d8bc527a601643c38734881f333c6298cab18de2fb461380510b66079420741159e7a2f4c0028381184232fc66e8311022a2a9c53c462b800e102c529835b0bbe175c32a82d105fe43c2168cd2f000a0e04347855f19320b4448c8c8e8897177c2eb862a8817157c62d8bd71a310cc61ad86f081e303c41ea88f2800f001c2f485d7247d099e21280a484970d745dc410d921e0602003c007015e2e94058817727a60432059c3d920ea15a2003c5e90bae092c3a380af1a3202cc13385d70bbe001c32c841f0e6e18bc34782cf0e1a22645bf82d318fa311c0028035236e3252133c7410e4102ce2f485d7016605dc11940b3800e226468c818106a202cc20f873719e629fc8d080b105522ff48e78197186e2f3c3e18c12832f2264002803500a23d92059cd19015e175c2ef80070cb21c8447c889f03020d4444c8005006a17a40cb80b305b6473c13191ef23a208be7b28c46832f1a049b88500800f226468c80af0d1e099c4878197059e46cc5e98007188d065e17f85e90bae46cc11740af815e14f42a18d18815f065c1f485df015e14fc00285d70abe0cc462d86551a5e342c5d8888d07f229aa198cba5032f05fc057852b02ee02c40868b0b23a902be0d084fb113e147c002855f08162a0c0ba8a8714e22a540578c41171e304c62983f90112097c22540af9192147c0288197151a1ddc1aa8f8f0f1623c45e680af05522e345cf831106612a568e98b7c951b15549e18b30950f102c5d24a8388161a3c5d28a83059e2f32541c35b1a3129c62ef855f17ae4adc2d7462b8caa18aa47bc55f162a23da205c68f0abe05fc68c840b17ae0894168871f06b62f4c551440b9a32147c76d88f902fe22640bb889f000a00d42f485d7016208bc5fe840b14e247bc11c8c471f3a2a0c0228c728f871f0c61d4a7191f2226444f8005006a311c8e88f9c94d7097c57548f78abe2c5a3dbcbe111ed093e1278b5e8e6b319c52d87b70e6a30a252dca5b03da078463a4a5b9956077c64340b3816605dc0864a53a3a625fe0bf8b7c92db0f5429e91209233334c5f782b518e11e1e00280350f0d1f362b185610a0223bc0c0424f80a21edc12747879eca16ce09e814117b1093e1278004808301042d98c7c822b01443e64007913e001401a805117ce308463480f7022a1d743ac8787000e07946524007800e1cca3e6cbe70f9a3082487cbc702ee0fa2057c00523ce02bc60e48f980a2310406e8c2c91ef00144818921071a24f239bc737000923c60028381186e2dbc5ce9319183123b66758c46919332cc6234041808e01045e1489f800a0f0467f489997aa311a42bcd1f1a061484625484f8bbe175c9ce42658c5a0992416c06d00ce11aa413ca2700222c323e0c4c300551efe77d80bf05d21b149af473598560164002803518061cd43c98cad1809) (ReplayFast.packedGroup 6 0xe2a0d1c2131909051e22c812d028e3ec425f84c111c5051e463812d825a4974387852b032504b682883130326094c29e84f309f61b8c096815702ee2a4497583db028e10140d1832b06361844418859913bd068e4f785991401051e7328beb028d04b6189819304a614f429584fb07b61d9c19382ad050210bc258814f060e068c0c0836b066e02c4136831d187a17dc137822f10ce21842c587f51d5e28b40e9812d08da122c2d0826703ce3c821edc34121050c9e8f780c7181a0602140c76723264afc5bc842e84a713cc27d829705fe42947588303023a232c0a884b109924afc08781bd07b209b419b82530ff20bbc3578281065617dc5168a7686270c4c29e8287064d0ed68f781808657101c50c43278cba48f41b543218d2e162c8bb431d937e269c4ea8c3913d10c6e20a89dd00f227ca189d2a70325099e4d68773138907a61f68b070059071625b841d1ef5064e0c987190236064e27e84f3032628740c984f3143207140c985f70c2213cc27d832b166621a443388611022203c75789f313c2286c358919b066e41444e68339133e07a45018a4f0816285a0f4c99f0696293c2c59111142d07160c984f3143d064e27984fd16ae13ec0e2852f0a8607a4828819313da27fc1ef8a410c22405450785f913b211c452283b51476099c8cd8eb326ae21cc18e83130641099e2fc83df04ce3d34988926a84cf0cdc34d85f91076214422f419387b62da40c989e913be0ed44f38a4f13d5064e1ed8b57270a21a42cc85ff0d42147c0c989d5080e0ed451b85590c2a3d1c18d897083274e144308eaf10ce203c43488110bfe2da43508193076a184450681e71396466c19c8337064e26720c9c611270a21847578869105e16644b285ff07be1a84453826707d2274c0ac815b0636064c79f43e9a70a21842ff8a4f24d60c6c4eb43db93ba27ec4fe8079082a293c1da89f883d313f452484ad038a150c29784fd09f6147c50089ef08e20fa42ff8fdd12ca1664433880f13b6290c523815902b6293c51e83b5148e230c1ed8a1103d24c0c35a81930b4e120c89743b58c4a40f48b883b50da212041f644ad89fa292427d89ef14021fcc2cc41c589f613f482881c50959116e2c58eed1459071622d89ed08b627fc5208a45038a28ca22dc52713d218442fb89dd0d422da437288691022277c28990110872115422d863b19524982293c5af0b2e140c28590110872149c9c288690fc649dc1c68a2e8a4f17fc3088599270a21a43f188110a4e18dc31d80890b1609b40f585b31d6216f4232879a8b7b27044da8a59215226f22d9c9cb22c629644eb45af8bfe27ec30880790a06404421c845508b632a44fe869706d63f741368f28895b13ec4f78a011486291c51a81c58d360f7c1c6859b100e07142818f50800b00142564595800a1d3a229c00508a5163e0028ba6864b001419242c1800a0b022b4c00511c1158e002865a82cf00140b3409f800a027a16fc00505bd0af600282bc86d300141b44251800a09422b0c005124909ee002827a8abf001488c452d800a3da225bc005253512be0028894812f001404b444d800a482a225c005095d040e002810288930014783443f800a3bd2214c0050be1105e0028692881f08147f2440b9d4e3dc495983b30de9101e51f8a6514150fa634b86a1164d0f6e1408a488213001480b810886b71eb404a4331941e142c50e414793de26644d889c713ba277c19c8146864f3dc475392b304321132168c9a50672274a163c60f139d0a064f78a471422280425b938484eb2bd4523426f855a2cca133c277233628e2127c59b276108be43488671022203c31c86131352266c983899c83d3291c4f78a4914220d2c50041e78d621ae450641978d621b320a8c2ff0669051e14886ec823f0cbc13a41158a123a8a086c429085d02ce0538406815f032c5d040a58d0621ea042c53d02a101e67918f590cc20f7c334936d09ad016648385c514b901463528b00808307a478940138d4a2bda003c1e514e50016002806d00d201442668084800b01040288085000e24ac002801302a6177c2eb84cd06be31fa002c0070166348c00980050702179c2eb804100b205e420b8bab17ea02bc1fc8d0280b3001c69187a10026054c00283810bbe179c5f4905b20ea133426188f710da0f542498cf91776340c057888d087a10fc08f8b49147e04fc537897b0a3601e2028c1a10027001c6258051014a021400984931449004e009804f18ce012c02c804d007e001c00280351816320c67c8d23027207841b7857718361caa028c0071896014404280a5000a0e042af84c320b641d42498b511a46209c086808310da0f5467c8d0310ae011c1b793d3181604e408f8bbb0229047e0238005000e348c1e1803507f21a1c5d587d50e5607ac0f38c97044a31aa08ac005000e348c1e18c4b00a2177c2eb80af0cb2047c1128115109e2eac8e98b3b14b6215208fc0050786001c01a8381165a31ac1c881e7201d0456003822503110436002800716a2348c1e18035026a053c0aa814917d2329c60580f503da1e0a052c085014a152402040af8abe097c5758eff15e1029600380850a3e157c2b08c4b1a0601440528d23015e475499f8b0b0926302c09c818f027200141e080510abe1dec2de87db0b2a1122057c0070a6a3492052c005000e))) (q (q (ReplayFast.packedGroup 6 0x16dc28e85031eda21dc408882f0c2a14d498d859104ca4b3c2df85f5127a405444d4265809e0134024826d04ca14b411f871d11b514b60248d708a3b318c25884e70a063db443a880f0d6e1474288852d0a771a5c4a6452d9eda21cc4ab8fed125d147663184b109ce140c7b6851d0a06144428989431272288c79189028a3b318c25884e70c2a14743c885110e3e255228ec8b10a1f288c44744e798c6139c28a850e89cf1c6463184e70a262522273c4b1131a1c7c4c389370b222942258cc6309ce12c2287c71d1325139e027804d0c4a4a2a258c50312ee1454288898112a21ac438e8979205624a2256c6970d3624c222fc71d131110b60f6866a882f3d0c28e440d87de139c0b8939088173f4c37543f18d6245b48cd43ab902a214c4258522873f1aa497943258c0a1b7c2ca83248737221420b437988e20f7c8034305841a14b2128c3ef0a1e187c1288fb485bf141c40588770a76135a160c1930a9d0a6617282df243509767a583f08007010c068800283f30f2c2958fd482f30ad4630414d86f20b02059cd650166053400e8d56829b05346a580b315cd05360268d5b009624fc6a640b381660bfc6b040b3809635340a6825d016631ec6a540b384ba0534026804b1ab6077c6a6813b016605e40b98d551a9e0a6460740b39a6200bc0278d6b003e07e40598305077e0eec6ba92191ad10c1612e804d0096356c0ef8d4d0276465490341f984ba05340258d4d027605b46b28d4f073603f4093876b0eca1ebc3b88eef03f1097612e8d4b0562359212ec2a915cd07e622f807b06a6359a0a6cd730926278a092c2b5111101ee71e8e3f024a37640bd8d8d1c5201ec71381f9095a36aa03dce3f024a37640a981f91b5601ec0b8817d1b8638a469c808926aa133471883d51c6e3b8c90890fb08bd049609283ab1b5504960928dc31c7e05d46c6814d1a72034c0aacf951585053671f85a3024b38f40a6807b024a05541d58dab01fa130c2669355239a124c1ea8e311c66049c71b836f0ed21f649174125824a38fc0bf8d8d1c4e0e7c12e8e28824b326c71e840b070636ac07e8d39029a0c14092440b9b1a05341cf83ab1b56485c07b90d6875738f40a4807b19d213349e983d522290e7e71e807b1936036c06980cd1c6e34e46af83d5069e38fa1c1c14f243603fc8c88efd094a059a182c76306090d3e258911e860b1dd478042d58272437213dc047006a0eec7ce41f9860a07e46c6818b069e389c71482d51b8623443af87af04f50c1616a8dc31c5238ac1888363028a42f416d8305033a0e0c03d8e3d172e4a242169162870701ec2618e3c85ab05c471f427b827e0bd4158836305f20b8c206425b845a030c1d541f9993603fc0a281f922f63bf416f8e3c83f30d8c07f814505b20b6c77e8b41232101ee03d8e3e82bb0f5c549407b80f60b52055c1ed046101ee28f815d1b8605dc0ba8d391b1a01ec3a58d5e80f7053428f815d1b8605dc69c80d3031e1dd43ea818b09e613ec0558dab01364f140fc90b309263fc458c8fff0a2638dc03d8555232638cc1de840b24720e7a0fcc0771fe2031a0aec14d031602ac6d5804b0a3e326c8e08d39016a02c40ae8d5f018e08340fc8149032611642ed856283f3053428f91c11a7205746af825b09f605fc6c680b50162031c07b8e29031602ac6d5804b193609ec0c9852b0a7a38dc47a80db1c6206540c78f0507820ac415a87750efa389c6fb87d5070607e42f08b9707b238cc16d842d074105760a6851f238234e40bf8d8d01ee38a40558dab019a022c0ca818f05621dd4713876f02ba0c4416c8e2a873f0e5471840ab9c7e02ac71b853d1c7902ae2d38e3f02fe34e42d381a11bb2036c09c8e3f0a3e063c3bb8f8f0b6648440558e3107ee48dc71985bd1c820e7c2d745bd9c7e14ac71e45b39c7e02242d7c1751b85169e0d08dd901b604e428f93b71b19168e0bb8dc285ab06846ec414d9936050409c813d1c7a389c6d58d8d01fe486c16e82d5029a129420b4527819a4362258d1ef083a12da100c20111b112b615890c6854f0a9c0b08ff6855b17fc15686e68903247c49b895b100e25ca22fc31112a510561ea85490999102e1de83f923321a1a203c0a111fa42aa1f6c04b1f110fa67b687ef0a06404a1edc6850c1248fa1c7d21b02a10cae4ef832b09fa308c27c8acd0a0a2b5c35a8ad122de0ae442d432b93d613f461184f913be0cac28289e08657277c35a846f09fa308c26184f900220cac15c885b01aa2afc577432b95c61c54419838f0686345c68d8aa914f63b3c12f83168023277c35c832b002213f427c8aad0a120fa41ed8f5910ea21e440782b915c2035456d43e98656277c00884fd155a142427c86f90e36130c28e8ea287b7142423786b9147e24544898adf0d360f6a008ccdb13d20cac4ef89eb0d72004443a880f22de27921edc2b9063a085c42d884b274d0cae1958acf071713f438e8f568657277c195851f0df22b54261871b14ce147408a432b95ae142443f8ad08023466c4dc93c1066e140c00884fd0e3a068498941d38ff2013c0e943278d2e1ac49ae431d88e20c6e28385a286270bfc2488150860f155c2cd85d285732034397880309b2149429182471ec10a0617f87be84df0a44351832f0572498a133c6a3065e498c14887a484a71d4c87e422f8d66) (ReplayFast.packedGroup 6 0x44804083800223fa03cc00111f901be000846280db0004051406b800223a2034c00111cd019e000847e809f000413e404d80022392025c001108900b6000802c80930004041401b8d463f4400d925d13d1006e00b86a31fa221ac4f586b5057100663078591058e45d431b40038c3e0fbc21b40018032013c00d8001089e11640248003116201e444740199136006c0d0801900d2013402584f30a220c64348868304e20bbc1a89300809f22f41c5801a8093006400180490a16225a024c89b0a06006c0018001009e012422c90f507de2a1493e88b11116224c76b8fb30e06220445e88a9067225ba00fc5f51579006e0018001087233a400d801f0d721424033892308ee0072033c00319d2006400d801f0a121ae4000843900ce255c9de8989169e28fc66d84ff00223d6c4b540678d36000421c80030a1201bc23786b90a4600fc5a78817102618644078217119e1b2c4ac8fa712a9007e00c8003000210e44908945127211c43588507003b30fc291401b803233a400180010872006c281801d12422514037894714ce250c43f893c803b000c35c801b0a0633a40008439003a007c4168523007e204c30c8eaf0e020cdc13088db11ae01bc466401f80061be400e801900d200043e284f708a2085200ec00100ce007c0368a6709f211ac1cb8607017210ca00dcce90002000c033806d003a142400d8a6709ea11aa00ec019112d006e00d80030df20064674806900021f1421c804f009a3a8c7108e8f0e42193400e8ea10aee24a4037897680370064674806900021f1400186f9009e01344a38509022a388474787210c9a0074750857712f100660248001003601ac05981a10096006402784b50a7a124c6f78dbd019a04a200dc04f0096006442f84b480330004211841b011a043400c89a1003610fc0b5408d8a260004416808d017a22f2046c71b01190436000806700da144c08684b91ece2b94235410d8a06000c37c804d117a02f489c841717fd02f62818003009a223c28b8f4311363124454408d80023f5c25c8f67105901ae2a4853907d900fe76886fc803b013c026864d0b09000e22f80030c461c5438b88a9116222f452788b48007000c08d845e801b17f41bc400388be188c035806d1ef216d4512804f009a21c44544001801a22c400e800106822202000c01d04ca04346318503009202cc0348067009e0134035806d0002000c70c8e1d118203441de8c890c260cdc36a8b3510ee21cc3cc882f007e01ec11d86350c66210c41a8371011a02f41d0403f866e09b41a982491baa081c0ee40038002099402480b3009e08fc03d8353069a00fc6f38de91bba0ef40ef813b000500fe13280490166132c09c81d48003099402480b3009e013401f804b1b6a36a46d98c6d01a20ef403d8353069a36946d68bdd03be00040d7401d803a043422f401d8c22007459c82f505fe414445a888711161a7419c864e803b007444041dd827206ba086c00d04ca013c024842f1162043428d8baf19d218a4218888f087a3a5a086c51518c5007602780490c790036132810d05e6003428783f7003a1afc40d85030a320f9444b401d809e01249cd85ef2156222c024804f273609ac034806700d601b4460833911010036132810d001a1b0430e400d85e61b4c0868265009e0134024800d14464e6c48f83dd04d617fc46f898d0d2e3f740598ce71c2e0904434400d821a18bc132804f003e012403680b31cea39cc1de800d1b3612041fb84e7072a39c2006c01d055204341328e75009e39cc1de8049016603440268e17009636c4179862f007e00c40068137111239f43ab875d1f2e1f6c3228f0921b2111c73f81dd1b920fdc2ff807b1cf6328c32184e10959007608682651cea0bcc317801c8903034422387e70fd23e5c7c790d9249a37240b98d42803b007c036801d1c0612041cb8e708903013470b81db0066013c73980490166012c6d8803f06de12045738d9a89cf0fe473d817f1a8512061de80d1026e1ce403285790d421f2477383a085e7043445e804d00963d9c33a867d05e504360278049021a140c217410d821a0d0c22fc06900ce01ac03688c0821b099419b8a230092013c086858b27360fbc22f8480895b255c48d8f231eda1c043578a7c890312044c4892f12ae165c48d4481a16e1ac4256916c88bf0124027810d0c3e2134026806b00da16d42c486750de110c602780490b490f9645a888f1fb2226a132c8b508be099463184810dc61c8438386970a06013c02485190a3610c41f284e7166621ac397852d1212252c7ec893a8a5b188c28e8a4f1221147621e852289cf245c4aa8fd912850986026804904c1120622f82650e2e1b8c02780490d862f249cd445f88be22f438d8715090112c683989b8890309942588c6309ce140c28e852d090225cc4ae890d124e184435893ba8903166c43f84808a5b01a4033806b00da3e1c49193391209139e28184b1122e139c27c8955125a3d6c4b444e7809e0124273884d0ded139e4b4806b00da16e4027804d0cea161c496896312e912c600f806d0961117e22f8989147e09945138c6304ca1c54281851d09ce255c49787e112d5147627c86c289cf007c036891b09632b941f286ee88bf1c6c4c442658a3a099438e871f1305099628e845f18c6144c288806b096215bc273806d0c5e)) (q (ReplayFast.packedGroup 6 0x42ec2b682bb056e24d45908385027e045c2c18757038606a4391408d85221a9c0028afd0bf60cbc37388670f460232053c6c903da0bf2046c2b70d922bea035c9ef140211c41bd406780a230cc5a140518a0e33a2012c6c109e10076281825d1425004650984c31d450016008927500a20234304909f05e20074058817f035e1b6c17f832b0d8e0394033802504f20d545a0800504ba02d2028c08d002218241788abf016205d476f937b00a208d446580d5087a06c4053933900d5014604686110daa17e4304801105e202c40bf81af09fa4dec36d805113e627d41ef843d202a0b7c408863b04da0f6c01282030ce2066c57f405180a2004430482f1016205d476f817f09fa4dec0468ce9087a2d3c83d820f087a141c402420f96962ae4530869b0672116c1f84051811a18442fc80110c120bc427e937b0c5e1a941c68ce9087a2d3c13288cb048606c4200858b00a22cba0d7c20f25a502c60a88010814f27cc55a8b270dae0f7c053406b80a22d52012c025004202c403540d58c12004417884fd157e4dec5a68b1b05122dd2051c6a51fbe122a00ec0110596004430482f1037e05fc141822c802341441638011003a0a04051808d01aa06bc5a6933904662b8a0d7c08d0022007414080a3058e182406a90550cfa19d47ab8fb31d820fbc0d791fd0495035627f84f9169a4ce457140a3811a18244f98ab509f208d45938b1b01460c1452f40a38b3617d436c8613040a028c4ee843d0c6e20fc760880f01aa2c0a051c5f50172415c21c80a28503007400882951401029e2fc859b0502297c13c9353213606c405387e4852b0a54163c01d0022291a14ac609052a3ecc144c08d0bf20a2214ac01d00220a5427f89ee852b133c00e801113de08ce30480390172415433e86751eae061c1ae835706be4d641754187a5ba061200ecff3030e27f4046801d19d2061c27c89f309fe2774119860919d213fc4ee84f913e601d438a85a90c2e19d45c48ce909fe277427c89f300ea10f42fc83df0dae443c52b82818c260814183423380ea1c545444187811a00740c382330bf233a421e88b9267213e4140808d0bf20074144cce9087a22e42d6880485031c541648b46846713fc119418789fe02340c38233a21e0caa0c3c4f914361c54046801d19d23de41ef843d141a408451841638cd2135a00ec4fd0e263d5a008c01d13ae00744e08011011a18443048291071633a450d850702c60f7c2fc843d05be1f8c40883fd273229d4053826d0466080c4b8866d0cce01620b1cce90a0e0a444fe86a908e2139467481630672061c83e89a8830f2bcc2428a5482c711c428386010f1e20340ab84d707ba27ac046861109fe02e481b81850872062c867401189f23d5c534867d0cf619d437c86091f66058c304808d003a13e411a8011087a2d3c7608a0c803b0074534867b09f202343048235030e418c81d41878d6200743048fb3046a0a0427c86f9011a13d482b89a10a0610e40d7818b219900467608010803b182400e89f3030e08d434c808d0b3617d43088a6d0a0e21dc43e882510220e042b5914d0362277427f8630830f27dc00ec289003a1ac40468609046a0a544dc908b207612c443a858b0b22203c58882f5058e13fc05c8ae51fae41f455c8a610cea19f414880cf02ae061a163cadd00210a564e68609046a1424281869b011a280c12e8a170732164442c83f110220ce48a6899f20fa2782144c9b7003b02343048289058e11c434d86b10c221b5411a8a6d172a141c18e801d10ea0a5422187f50f621232163c08d0c1208d4283887f14f10a26238869b0d62023430886d50c1208d45368b9510ea19bc826408d8c12023411acfb319d1066e03380e4816b3bdc3248234811b023438d82871ece336c05a85e5041e2c1417986770512066c1638836816b0a1c80c80b502fa0dac0cd861f05e711a41eb92b6858f05f41b542c1860206fc05f40e58d8e059a046c51f01ca023493a84ff01722b947eb90510cea19ec33e8695147e0b0483e82c702c7413c0b18ec1035e45ec12542c7834a2d4c5458abb14c630cc35882910c32033c327815705ea061e0c2818706ae4d6a160d3bf01190a069b98010811b03944fd89e91432023427c937b13aa26fc36c8a3f145e0a448218a430d6223142378ec1141503964fd80e5050227a438a870f145e140c7ad4281a77e03964fd8a3f0d36414436b80e524ea27545218ca1137d03964fd8a3f20a211c44f480e5158e1ac4537840306360bd419b8c5103162cda072c3df0d3611c436b8a430d62141c5ca831b003a3154148829501b61ec204fc0e5013d09f61c7858084e30bfc5a082e90d8e486a135c3390d2e16441f842658d62232c0d884ea84371c7c10a410981421b8485590bd06760774181821b02120a02051cc9f227e0c1a027c04f1d4e0d04187913309460ecc33e868b0432028a130c51304b909060a4810c8477186437f40839d4e4acc1d88082842b14bc2a185470a7e07a2103c697070d047e102811e8003000419241e980020b020eec001080d051e0008146834700040d141d5800207a20c9c001032504b6000812c81e3000407841af80021f02015c0010055066e0008ca882d7000479a41298002066a08dc0010659045600088fa821b000446a40bd80024832059c00119ad028e0008560811b) (ReplayFast.packedGroup 6 0x5744b38c77180a317a045c421177d00a60148cbc80bf15742ab82b3037101561e980bf029a07ec9224045874232d2014c1490052011463b82db193a022c0f684a524763332022c029170a077c0ed81e1008a327462f8ccd0d8e129425583d9057901160ef81e1193a48f46664029814602542ae855900be31dc0e487810f1a011402a8bdb0062156c9078c1701ee1c940448029173502c606d8c1e8053483c61a8bdb0062052402992bf0052060c8cb8cb1014e32dc06d83c10e55029e1ea910a814715742ac805f18ee07243ca87c90ab6028a04ac55d0ab2017c63b81c90f2a1f242ad80950147124c25583a7196902562ae855900be31dc0e4878d008a01545ed80310ab62f0460b80f70e4a02245cd806182fa330a02fc0a3186a017c26185411985017e0518c3505b6327402a8bdb0062014c2ae855b0ab2124c2558cb5008e018465883bb07461f5c3ee87bd0f5e017c661817102fa0be460b8b9b02220224392406182920f440308ccd03ea4a2480e9249017a4cf42a683e680c300c40a48061014e1f7406487af009202540f78c5e814f12ac65a804700a601841df924e8147015416d8335193a2f6c0a480b1014e32c41e880b515861dd43bc87d50f56025462f8061014502d60a484c8814f052402a8bdb0062330c05380b5008e464c65a40b58162014c91d8f6507863332058c0db01b232dc64681f10219029e02a8bdb0062014c5c284ab196a011c1dd8f6501b6034c0668cb717362efc29e83d5069d028e9c78ccc81172e140ef81e518ee317c17082e7073501862ad8559092612ac65a83bf0745017e2ad85570726167c38883b9196e32d42a584ab222d01565c2838280a715742ac805f00a630d409e814102722f6c64e8bfb05b6464463b91070aba155c02a405380a632f202ac2a905860152029c05317f604dc5ed817b198501560dc8c5e80a70154029805f0aba156c2ac80a3177e0184079810701fe305c5ed808b027e1c9464e878d05b6072463b406180c2017c09a8b850aba156c2ac917b08323bf424984a5196a059c1d187dd0f26072405840a380c2017c09a8b850ab6156407080a722f6106477e8493094a32d40b383a30fba1e4c05180b198ee0b6c64e9191027e2f6a053c06100be04d42ae855b0ab200a40988b7901fe08e45ed813f193a0b6c16e8c77038e1e543e483a1196a0f2c100837e814715742ac81c8811b0cf408440838432020a009c5f505ad003600680130c06187c22880b9050e19fc32c403382261232009c0050066004c006808d20a22b2c5268ac90c26166c60393b104da0fd2046c01320a22b1a035d1110d8a4ae40d58f4b25f610442248132806741f40064013801a280405c800515360fdc2ab86d7138a22fc4618a43149217d419786e720fa219c43089ad0f463b543098b0910560f841f1815702b2134c8768a2b002609bc469810f036206cc0c0822d0e461cfc1ac80ad1a75004e2ab8291065e17d437388670d561fd4434881108e2004c13393b10b3a029c7ba80db0815004e2fa81b1056608b4247826d25990036500800d054e0844002801307be11c4035858b138a0a7c7fb815702ca4b244058033259618140e98119170100360028013001a2b2c2308013138a11c41c686a7091500ce1c686a71016202440688250fea21ac85d848f056a0ab2009c00d20a22aba006c06b138a1a9c0098565001a2184019800522762bf2019c00d10c21fc403580130ace271435380b1276a02d2006c06b0026159c4e281b30aca00cc7a6808d07be003449a80a3016a0cbc05884351f9e21a40ac815b08f203ea051c00d126a27140358013011a3b542b381b30aca00cc14886a70aae1b5c06a80a30e7a11e423d84d1016a0f7c148832f01620c8c434820b01f71f8c39383fb07fe1d0c06b80a8814724d41ef8f4d0cd202d405884dd10d205640ad87e307f60ffc1e280d70146479a06ac00d126a27140358013011a0f7c7a685670366159401982910d4e155c36b8477016a1cf4058849509ba21a41b9815902b61f8c39383fb07fe1d0c06b91e6801b27140358013011a0f7c7a685670366159401982910d4e155c36b847110ba4b2439e815902b6001406a849506e6003424587f70fea1f8c43390b90162035c8f389912655035600289c500d6004c0468f4d2592056c0ac82910d4e155c36b84710e7a0f7c2b381b30aca00cc006848b078a1fdc3fa87e310ce42e405880d723ce2644051c7430f8e1c9c1b985750749023600286a715b211c42b3856515fa0cbc37388670fea122a009c9ef011a3d340098209041617442e089c505221a9c0518935126602d419780b110d2219c41287a30ada0aec15b8385027e035407d80f709b9035639491f0814711c41c680a280272714009847113ba045c43080d4822f004c23889dd0bfa0f7c499893508f611e44e2829100d61a9c2ab86d71daa3cfc05a832f0ec21b9c191886702b61e8c46982bb03da04fc08b87570f021c8c39d8573048a072a009c9c505221a9c2ab86d7011a004c39e408d938a207c430808d2176035605a80b1865e0ab2046c08d000a2bf2046c32f1ea5004e4e2806b011a1abc03585570dae0f7c2fe8f3f0ae202c400980b5800a2ca2058c5fd0dae155c1ef8f3f0c1a27147a6829100d6162c353832f055a13744af886910ce05640ad88250f46)))) (q (q (q (ReplayFast.packedGroup 6 0xd46cc813700621da43b1877500be08c405581eb1c9238a41ac8ac31bbd017e06d80d700be377a02dc237008239946ef80db00b501060178daf006a366409b80611b8e018c032818b03021024020864b1ac901961ea82371bbd018e03080350306054c63c406180ca130c249802f1b5e00d46cc80f5026e049c3b187751bbe01845698d4080c305dc735405b805e36bc01a81551b31011e0d08ce8806b00d40bd8e6a806b39a401a80470a5639aa023ce6b0986377c0178daf02ea371c01a814f03f239842498c0f0eca1da40bf8f8f0fb235040e083f7267a01b201acddf1cda00d42908e651cd6021473440359bbe01140178daf23fe371c0ba8e6a805f018c02d8ddf005e39b401a85211cca39ac7348149014d00d66748e692326016c734802f00f639942a98e61077a011c02d8ddf008a052403184c924420f6472f8e6f006a0dbc0308f9d028204f47248d9905b6385498284fb02fe15dc6a0879d07f2097a030c1ed03c2018203dce690292018c942406180c23922022c0db008a3992031c0631cd101b63438e5e80c7018c0a4805b1bbe00bc736806d0a4231e4732406d99d2018e02d8ddf00c6366409e802f00da15542558e611cca147c24983bd00b6377c0178e6d01621df43ba83f70faa49549178e5f06da4baa031c06d005e016c031855480db016c017806d0aa211640c9406d892612ac25f8e6100b6377c66a83831b3204f40a4853d008a147c0c781890eea03ac3ea80490d0e020472f404581b2034c0668e291a8201146b2405b9cd2068402d405f82fa350202dc05b1cd6017c2d58e6480bf01946e38d410112017c2558e61092601b472f86870e924842036c14526a901960b88e6a80c733541c1405fa2f62f046e3802f1cda042c02f806301c22de4851840d1425018e6a08d65245a35046b280cb01821d3202fc10b005e39b45e0870f02fa13a4509402f805e017c03185371cd1018e2618e68805f39a4017851f27a500be0178e61232639a2017c0631c9239a490e8dc7058a36646ef813d00620524023802f032a063c7db87750ef23e5c5bd85331cde39941ec81fb077a489c0248bd11aca038c71440639cd20b146cc8ddf027a00c402f802f031e1dec91e8e6f0c8a018616d8e1480bf12a4734404381fa010c06d91308083024c06f8041018d014e0c985508083014c2ea842506ee397c0208ddf00b705f4735404180a6011403d822b1c02078c30280df0842398411c807b0082392402d8bcb1cd1016e03d80d90a3e115413d8135027223746d782d917ed014e1068cd50899011666a822104521132017c0db019a39942128d64801738846b78db91c76002c72a4029997a014c0178bbf00c232d40148bfb00be2f6c2ad8559084a332424b83a70f921db441c402f808a2e6c0148bfb00be2f6c07a802f0086016a030c045173600a45fd805f17b603d40178053008610845df805b8196021c02d404580a601149018cb080bf32f40a7805f00a500be0228cb100a600c45ed802f173632f407583cf029e02040244053996e018461a80db008a32c40148bfb00a6156c0318cc90a42063c3ba877b0faa1f6c5c1806c80c732f4031852b1985018e0318cbd198605d45ed84c3197a32dc0148bfb0926129c0328cb480db32d41ba923707ee111490c8ccc80c7305c0308c3500522fec1238cb680c301146588cbd07a232dc0148bfb0086014c2ae855b02a601b460b80fd00c22e6c01780d701121c94391873f00c62efc070804903b21ccc1de9233277232d2031c02917f603f4031406d808a32c465e83d100522fec0458493222e14dc664849700d9022e0148bfb008a32c40b68bdb196e0194036c3c7196901962ad85590285018e068802917f6010c02dc55d0ab621ba022ccbd00c632dc1ea8045186a054c051404580c632dc022853d198501160318cb707aa01147698c9c808b330c2ad8557008a01b45cd806507ee0e441dd8cb500c632dc02d8bdb00522fec07a808a80cb034c0318cb700522fec02d8bdb01ea00d403283bb196a022e2108bbf07123052036c063196e0f5401a805302ee447c2048c1700da01941dd8cb50842192c5df406d8c3e2e1406c80cd191a2efc20e858e80cb00a45fd804300a62f440328c8c80c7156c2ab804507820e441fc8b9b1986018c0be8c3480c7156c2ab804507820e441fc8b9b00b62f6c66180db00522fec0bb8c1715861dd43b182d480b701142ad8557029e016c66683c30722017c031406584e6334202dc05b196e0214661405f882a334202dc5570ab6011402d805f0721018e65b805f87f22e6c0bf8cc280b7018c1e083bb196e32d4045814f00da32341ec802917f6016c0598a93193a002c63b405b8aba15640758b9b00b631dc11f8253038d016e2bf845d16b901160228c350f961d8c0148bfb00b62f6c02f806505aa305a02fc045186a1ef43bb8029035a2fea02dc045186a32f43de87771586011461a87d10f12016c06c80d301b632345cd8cb701e2327402f822518bd019606981731735011665e87cf0e8602d465b804501c2039c5df92131735011605a8cb702a61f443c980950f961f5401a855b0ab201143e987d100522fec02180530ab20f2c43681d900ca0374646868903ee31dc11e8c5e816b054c1ea80a38a96133204ac55907820f0c1dd8cbd196e333465a815301de) (ReplayFast.packedGroup 6 0x4246638c25062a0c4445041098606068407881931d6212fc02640e78d621b2c4288eaf021a3d12027c0f50126029c34d86c70212030c027807b052e042c073809707e20436804833703862d02027c109018603d4053869b01461ac426084bf0522013c07380970d961564429886321d202f2085d111061e162c19b83f0821303d4053869b0126028c19c83f104c203aa083c9a713aa1bec4df41059416141450c40398c1602e401c818681c7038c12a81f104ba47e2081c9f704ca27f2037c2ff023a13ec037400b8016232a00cc6b3003103fe5ad8a29260503ee18f8873065e3c3c7b98eba812b144c04a40f79e761cb433140f5815a28fa03cc34922b5012e025807881e7141c58940f184360372044c1a1028d001600280888103001404040ef800a1012076c0050b9102de00280b681d700143aa40e7800a4572072c0051f85038600288ba81bf001445b40dd800a1c8206dc005141d030e00289aa817b001450e40a7800a27fa051c00513b1025e0028a3a81270014520407b800a270a038c00513d901560028a3280970014356402d800a01ea015cf0b0301002e0a881bf037a00ac310861b03ae181492e85e508a60a5c161921b05de1a0c143921b0bc6030c8f7817309de284c261800a805706f40df838f02a20bfc18987bf0056052c1ab92b7017a11a2015c313050e0bfc0a8925d005a2d8442385ed00e20ccc02a80930096028c262802a8097001410985ed037a06fc0ba850100962e4c1e64071837e117422b8303009100b6143815124ba06fc3028ce9005a1b1403880dd0cb101c68da80da805b181492e822308a60a1c17f836b02a206f405080dd250201c405381670206025c1be802c81bb1fac06dc17f0055028e0a580a281b3001452440d78b4222444e8401f8b1a3aa440e801e81a31b54757906b0e79032e1308a368177140c19b811a815b02ec4eb80ad156e286a056c0bb13ae001452280d10bee1b944308f4d015a291c0658a270a0e1fcc79740bb800a291406885f70dca218475780cb144e02b45238a81141a02ec4328f6d047628e406acf4b135102ee0568a470c5e001452280d10196289c5408a0d06d227041978080815b4df436080cb144e001452280d1141a17dc37288611e9a1b740128a1b1fce27ac2af8a0d01aa275c5d780d7004a286c31489a908ee001452280d10bee1b9443388611e9a032c51388290b8e17447f389eb07c2056c282886b0e5e1ffc43487990572148c29286bb087211042218b231472126c1ce83a1167e16243eb80bb23de070c7c7824d015a0c4469f40d78196289c0028a4501a2283431485f70dca21847a684d91436146402140d5800a291406885f70dca0cfc06a9231141903564308f4d0196289c85e815702d2136450d40cb8196035438e8a4481ab032c06a80d901ae270206cc9fd0ce6035452380d121ea275c8748a0d08de079c36a832f24c60a44014907681af27f446583f3036228c424c89ea81ab27f450d862f01a2032c0d085f7042a035204acff1215642f478a82a50bde08740b08095005a0ebc21b40d588e21b9443390ed0fea27ac993859881a31a844fe40cb8ce6291c06589c10de6291431789fd0342034450d8b69141a144c02984bf0982013475840d1819627040d0851f09e637bc0c887790f560bec17f8e5881970014522905113ae0cbc01740c9800a2912055c2ff015502fe17f82970d8a0d0497f40bd87ae03bc024406f85824ba430580b900de06bc0b540b587b20f5c0f440b3894a0392058c28d03d1007600e8a16802f1a6c3588507002e11c4537828f042e0bd416787f1261902ae1a0804480b319b43378058814f190432384288147053c015409f8ab2185435b8c931045026e150889c812b026c58c8b070059024e301841281172294521408986622922042cd6301a2398a040c721005d01b629e8545032501a690d90b303010196298852f0a2604b2030cec31429012e26f804a80ab015419a40338d5200ca02fc6d91611016e36f825080af1a6435e40478546009c08382ec808b0d8c0088364806f1b6418b40178dae2e52006c00d146900461af909304f201b40d08ce900ae004400b81b701da0664024835306b2011c14d835f005e09b4022828700be016c01b817d00c900de02381a5006e01ec03085c90c220cbc3518a811e56272c2c586c7254a0faa02fc2d305d1015e008819906a60d6400b81b705d207f414d8121020a09e48a5401186a6005c1ac81a106be054477d916502f605b434191fb098e0042023c2a51fe21e7a00bc14504f20d641a9835f002e04744658297066a0afc77e821f044e0bac0bd86491a4e01a200bc28704f2011c036835f005e001402f835906a609b402b81a5002e01ee4e289db065e292200bc05700c21724308832f0d46005c5408f2b10d221844e5858b10223abc9cc89c722c644e47b685071399015e7268e7b1b9205ec0be8d9b1a86234415893810eba1d1402b406d86be00bc02f835906a605b40b8815104f2019673d80631b420ac472c4063938a01864d783391329017e1a9915a80b7366c7268e03000e3722022c35f2159010e1a185b0808304e40214035884e027a017ce690082016c6ef80450a3e00bc6d780351b3204dc9db405b83420106020802f1b5e00d46cc805b07960f647308e6b23ae39bc732802f1b5e)) (q (ReplayFast.packedGroup 6 0xac0228093277a2cac50c89a700963db451b8ea7123a0e7476c8a0a809700d4015851f0a06022c1b4847d00224e42022d05113a900d61a186c1006a4dc450c4035899e0d0c45588af0056024c35092311416041451f8fd125323fb435a83aa806311c423a847302bd00be0d0800786d6001c022402b99d241444ea80930d421b4c51f8673148600ac4df832f052241fc0838867005e282c8748a1908e24284065402f901e024c369839f260e4c9451b402b947e024c00e81511416043c5ad87f500de219c9c289e880430cec04a4011868209e412d816f016d003e02590aa8013016c064400786860d5419b8011005e01cc003800906820cec007838f243600b41428287044a01a40c0818900fe05240ab819319d2008401580ef163e1e5a015c19309c213dc23583a8804301ec05180c301b60aac0f38509019d003e0038225001204bc172833b06820b8c1aa802f06860cdc008826d001e00b4143804d004203d4358802b137e26bc4ca85f704d629dc4de858b075a161a015c32f13aa20f44e8402180f6028c06480c301261ac41028f2110e61ed47f281570055003e00381b106860cdc136828701ea003c5218075049e28d2007c0f5003a015441e80928013003c003822500220d540398487004217ac0048d37015e3552004c225035a1dd400482691a6100860038227044a0d54010803101a6136c5d9803480630d5400382250022008431f821f044e31642268de8804307cc0078007044a01cc1aa8011004234dc6df80fd23ce3e2c04c402180422c8c69a4021835a00263bb8f8f0eea1d8c05480090131003e003822500220d5403984871b4a34cc069818d0eee3e3c05491e9010e368c0f98d4c800f0cec0398355005e004401080071b4a374409d82af03ca0be43d387a90ec61e140da800f0131001e00383550062040446592c502ea3a7a018c021000e07cc0398355005e050401882af03ca0be43d387a90ec61e140da800f225e02646bb40319b4e355c6c380cd02a900861aa800703e64654039802f069a004446582e323222f9401081410112355c6c380cd00620ac490383b9009a05247044089855e0be43d487590f0a02d2010cdd11baa35fc1db835b21a5001e4658287050a09e40398355005e0d0c19b801104da001c04491ef018e008404e918d076a0484962818500fe04d40c991211bda136c06c82af03ca0be43d48d470182372a06ccda716463702003d19105c6001c0a0848917ca0be43d487590f0a02d46c388d11b8102d60da90d3001e477c6c440079afe36fc0038dd0811300b404482af03ca01ec4d989bf132a26bc3088205016a36946df813b01fa0a7205ac1e502820be43d487850376434c78d84bb049102266e88da71aae09646e04073869a0d5406c8d3d0022377401780dd01c63584066818d0eea1ddc7cb875900e636b41128dfd024a364c0b9810880e70d341aa80111bba037406c8d3d01c63584066818d0eee1d64657802f01e601cc90e82991b8a03c46c9407381e60d341aa80111bba037406c8d3d01c63584066818d0ef601cc67480891ca639641208409051625b2039c34d06aa00446ee80e31ac2033406e8287029203a41aa834d00220a0c112804d172e37f405a8e4f00e63972084c5271b8903ce1a683551cad03c60bc82251bf9038e12b91ee81b30d341aa80111bba03740698f010eee3e3c06c40dd995e2f8c5ee82991cad03668f380a91b8a021c0f98d6080ef18bc06e403ba4fe47bc1b383611ffe01dc9768189007603c204fc62f01e1022672d85211bb901d601b80d880b71c7c523805b141a010c5b489fc80b71c7c22c80890342144c2a940438086019402d932913e6280c78b8a148087016c03280430d2e09849948fdd13e6285c434882514422852032d3290179016e032807100b602f2032d32913c219cc97b8a1f00ea0e0450180430d621a5c7ae858b07a6019404f928f0a061b2c4f9885910a2209475787ed1eda1bf43fd8a170b7618641ce900d1d4e268a04fcfbf1eba07fc094406580ca04b42a08d1d0ea101d627d81a680b7180c02d4043a652286a01bc05501920d0c3608043104a497404985570bea166c34c856b036248c49b890511196036c05e80a300f611dc35a80368087010c3398ce88087027c03c80a30c52216440087f70f7201d406186c100860d0c9b885030a3602f406d80c908ee1ad424e81230b02029c03d930310822d6a04fd25d0126027c31484431032202c40083372462036c06486c100861ad49b88503017a3d84053908d1646149204fc98b1032148a03ad25d0126027c03892db21461c64674834501b601d428c80bc81674c9404b409f8dba157a033d38b10ee1c1201cc1a10e3e4a8200ec3690df203d4358869700720bfc03380dd19d201140798b13066e09dc00e40678c221a5c3588b3310d2219c4308811101e3abc37e8f1f0a060cdc03384390a3e0aa436382ff0342499c5a093cb278e02c410d80e301661b2c5db86cf085a3132033c5f70c222c7431d403981ea1ac40ee89d506d228644fd86f92056019c1308a370a0611c434b86c70daa06840858167021200e4269810d13d24e142ff8869013e219a086c27f0946379201cca1913f6166401c89e8821703d435881dd13aa0da450c89fb2056019c0a885d90216055c0b981750b3244344f4410b8df2) (ReplayFast.packedGroup 6 0xe41d7803b000500fe00289c9180202b201cc337013203340d186c7008d00460189051000a008467486f9142e274c36f80390a1228241f78ebd0f762694008809880734144010800513a603ec1688031142e1a8c37c820d006e1ae401f8a0900223af201bc0051626033a018cce90042414400286a322fe014401886e510c23abc7b6803713ae283451c87bb01a900de01c858b19d20014028802120a200dc07586a300621b944308eaf059a0cdc7b68867101e065c17a83610332067404a82d101b20304024403999d20084828800500a200dc03980eb00721a8c01886e510c23abc16683371eda45fc04580410b9e14a403f80dd084a332a020c00513ae283451c87bb090a460a01bc037000900e600286a300621b944308eaf1eda219c407917f065e272c8b1858b13a24ec4157819713ad00de2c980ac806300142dd85bf0bf60114015c32f13a1008682880210df2018c4ca80051382138c439872d208a26ea010c021090a26f2010c005004221cc396907d1362263c4dd40218c2a33a437c8f6d115a01444da89b71d7a083400880ce803700144d8801b13bd007e00286d3147a28441cf8a0080272a3c002c013006200840024013806201d406486b10056004c78f86fd0a06001401b80ed0072013c020809f1e96025c05381a10162379421c8071003e0152020c00500ea00c401c804f01921ac401580130dfa140c0d08052807301d406486b10056004c78f80ed00620cdc37e850301d601a4037808900b6034c5fb8f5f01c500c603a80c90d6200ac0098f1f0dfa039436f83ef006203b404c807501921ac401580131e3e00c407680050dfa039475e8369006e0042018c0750056032435880130dfa039405d8f1e8027004c82880a2802721cc3da807501921ac418680310072010406180ed00fa103c147807b00260152020c03910ea203c0648485012e0e640534039807202f4018830d10e63cec03a804101da029c03a92c90f1e01c40328ce880830d0443b882f00ea032424280a9012e070c8148054807300c443987b5000a01d41b4807b052201f40618039007f0834067403990e61ed403a8031000a0da403d829100fa030c43b881121d233a483e848500e2025c0638a98806300140ab804b00e200fc0538471008221cc79d84d70062133c025807100ea140c01c80e480970324053815710ee2094015800500ea1ac475e80bd1e66140c12e809714420152018c0410192029c34d887300ea1ac407080df00ae023c2e682090061010606480a70d36055c43c872f10ea203c3fa8873000a124c03a86b101c2037c2e5809100b201c402080a106d20a5c05e886302b20f8426982930e4a1d94095806d19d22c440258f11063a0c24291406d8a2613ec13f8dbb1a42112a02cc00507be3af405e405790ee01d436a802b0ce20152020c0a7000a01d406486b100f60a44355803fa27202f2015c00500ea186430a80c31e96025a002c0a700ea001430a80970c32030c888858b0056055c19480a30b86036c06486d5260e23ac4288eaf00d9001601580db00ea032435880df00ae01c4053800500b233a428488ad007e3b1443a843b0ffe203c8389303260e07b40204059a5f200aa002c0a700ae01c403a80c90d6200dc05e80051e65015e02a80db019200dc03a80a700b202f400287b310fe21d440780e900ae025a02cc0a700aa00ac0ab80db00ea032435886df00b221d452586fc80b3032403a86b1101e4c1c02b916f0b16025c06580e90a06024a015c02b10ea203c3fa80db0192016403d829701fe029a02cc0db0056016405188730f6a21d403a829100fa02ca02ccab701b6016403a80970c2a20c405e405981b601d401b8059067600ac43a80db0192029c40787ff26064ccc17a8123231d00ae03a80c90d6200ac05180b51eda1bf404b8619068e030a05ac07501b600dc02cc059000900ae05a802b014d02d603a80c90d622cac0618f6d090a025a015c06d00ea03243588b2b0186036c2858485005501b6148807b00da01d406486b11656030c7b680bf012d01b603a80db006e142c002850919d201d41f780c9014e0a4403d86650d622cac061862d017e025c02180c7260e039c42c8683105e3afc03683e8808701a402140b38186029c40780c900ea1b5434d846f260e4284059402b88de032434d80750daa025c2ac84e511d614240638ce900d200aa032c0eb00e601a405a40118c5e004200ec62f003900ae032802a809f18bc02740eb850e00aa021c043005500e601c802a8017002c01540538c5e014a040c62f0101000e001802a80db18bc036406b8c5e01aa000c001005503a63bf802a81c70c2c01540dd838a00aa06cc3c90055034e2ed802a819f15a401540cd8ac600aa065cc430055031e31780ea8183073c01540b7892200aa05ad3ad005502be2c2802a81534d24015409da4ba00aa04cc4b70055025694e802a812712bc015408ba50200aa044cfb50055021e41b802a80ff3dec01540738c3e00aa037c459005501a638f802a80b7197401540598a1243d4674404d8cce0162025c69b2769002600480f4808b141c83f80f710c221cc7a681630df900d634b84770d6a081c87292c7093e149429183bf02822aaa003c1a105fe001a015c9fb012600ac8228a2e805700d4521802b0d6228fa015c8611d5e219c3ff80351486))) (q (q (ReplayFast.packedGroup 5 0x2adc4ed4017801600045088a470d6a27141488005140211bc4598a34802b00140058001138a15bc00d89db005a0a4483f8867003e002c00089c5003600b4002907f10c23b544ed8291002e005475e81570646080c06740158002002c00a8a4680372adc00bc5590016000450f8a470d662804002800b000227143698471209a219c78c905100590056002800b00023004500400b804a002c002809d068602b434b8ce91666219c43587ff101e1cbc4c292310a0609f444189b7006a26d2008c9b5133a02fc504400b8552001404e8343015a1a5c67485f700f2261491885190a062ebc599886710c221ac3fa87ff101e1cbc00a8011090a005c005899d1396280c014811f0a3a006c02f80b909aa27c47ba8d3f0066067a00bcce9000a02741a180ad0d2e01e44c285191666219c3ff880f10d61cbc9188503055200540088485175e17dc35a92c725fa0bdc2c587f9073a10ac20f90e50942267c4e680ef023e358c0428ec8802b001434b83990b224bf44f84011800a28244518035142d002e00289cb065e26d2000c01100020da467480050016005c3ef8015140d005e00581030001005613280ac801700040088369001500460008ce9011a00444e689d7002e2722008c0050022005450d899f0d6201845954015800233a40028051002a26a44fe86190672447200ac0050d2e1ac48248017009a3ad426a899b00ce17ec4fb401180020bfc00880b702a1004600086f900ee02aa000c005004241440188001002227343dd8485133d0046000891d0002001401080110f76079c00a8485133900566748005004200443dd82910d46005437488610a1200dc068820d08de266a008c00500421a8c674800120a200ac00889c68057414400280210d4633a400a86e910c23abc0008627132e1864456891d139500560009051000a00843518ce9065e00444e38015150226844e540158172182c3fe80eb010e19fc16983c7015d004636f80051fba218475783ef123a272c9e088ad013218644cb4003939600f44ce400180221adc30a85590062414400280210d4633a437c86d3000203bc4e682910a1a03e44cf833704f20834374886910ce218441788491d5e11b47b68503163e18b484c86c704c603140e181cd03a215f41ce84b3097a0524098801503a900060089051000a00840008f6d10e61cb483f90450055000600886b70ab241440108ce9000a140c28483ef0006000475e84ef0bee272c236848280070fbc36f800500421a8c37c815700060cbc14886e910c23b54191820301020332001c50319d20fbc28486df0022414400280210df2272c4d08a05138e2e2c19b803f0132) (ReplayFast.packedGroup 4 0xe55b83ef000a2e44433880f10d2204441786970d62197c2818327066e18442fb800313922cf4316801913f2020c7b84003800a1ac41938337003e0fbc0008115063215ec05281d10005007e0028b9110ce203c1938337000208bc98393030b160bd408a83190046009c34181d301360b4200ec001000a0cbc7d58ab721da035a00ac0050016000400486b1000e26cc4db86df07de2adc00a857b21da3c844da89b1066e018c1a5806b145900563588875101e39e44dd400b8002002400380050d2e00045b28015001626d413089bc8017001434b8b650d6213b4005847110ce203c3fa86d3209a1b3c2468017856200a200aca4f0009002e00284ed10ce203c34b800113e209844a789f8800f0004004800b000d00462f983208017023435882a9000a05440878015003a002c276886910ce218441787f51d5e2d6c79089cb066e0ce413893430021005617f800100d200ba005c8cb036227dc35884ea800f28040008009000e01a400284ed10ce293c51e8297101e1fd400080ff04c22842003c0070003002c0008a350002002c50080050002002c00a8a3d08ce291a00ac00b000200540028a350d3e411443387f502a2232c08781b11402432c9d89337142100560058001002a003450f40158002002c00a8a3d123a002c00080170037)) (q (ReplayFast.packedGroup 3 0x224008805a800f00040018043000e0032001c0030016155c51a400b8016001c00189c5140200142fb80010012004c1308a110d6a11bc0074013801600042678007000627140048005147a09d4359801d12fa2e42007c4830035002e0018a1f000200240028003140213b4433880f0fea11c400389c50d2e1b4c0058a11091a1ad498180172099002e0028697000209844a78a3c800700142fb800100121ac40058015003a2e4443387ff101e000c4f9800f139a1194148899f0026280c130853b142d004e4078493260e4c94009400f93e6001419383370d620a7c0078a03045e11bc9839303142e162c17a86c500b9) (ReplayFast.packedGroup 0 0x433980010012000c00386b1000201a4075800500de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26963 : (runProg 6 (evenMask 217) (s26963,get4 s26963 0) p26963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h46 h64 h78 h79 h86 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨(R u117 Z2781 117),(R (R Z7530 u64 64) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4056 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R (R Z5379 u106 106) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),(R Z6430 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z7797,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4410 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1422 91),(R (R Z5758 u106 106) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2395 u106 106),(R Z6656 u44 44),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4708,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,Z5871,Z1712,Z1712⟩,⟨Z2660,Z7087,Z2660,Z2660⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1105 86),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2010 103),(R Z6274 u44 44),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2836 117),(R Z7624 u44 44),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4096 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5411,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2214 u44 44),Z6502,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z2952 57),(R Z7846 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4556 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1471,(R Z5782 u106 106),Z1471,Z1471⟩,⟨Z2463,(R Z6692 u46 46),Z2463,Z2463⟩,(R Z3311 u124 124)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4930 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1788 u39 39),Z5998,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2680,(R (R Z7169 u46 46) u64 64),Z2680,Z2680⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1141,(R (R Z5052 u15 15) u79 79),Z1141,Z1141⟩,⟨Z2047,Z6326,Z2047,Z2047⟩,⟨Z2890,(R Z7686 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4118 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1322,(R Z5572 u114 114),Z1322,Z1322⟩,⟨Z2275,(R (R Z6552 u44 44) u94 94),Z2275,Z2275⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z563 4),Z4604,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5818,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2493,(R (R Z6847 u64 64) u94 94),Z2493,Z2493⟩,Z3373⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4949 u15 15) u79 79) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1831 4),Z6070,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z7319 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1176,(R Z5286 u114 114),Z1176,Z1176⟩,⟨Z2070,(R Z6362 u94 94),Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R (R Z7753 u64 64) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4258,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1381 91),(R Z5684 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R Z6588 u46 46),Z2325,Z2325⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z631 78),(R Z4676 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5845,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3420⟩,⟨⟨(R u4 Z980 4),(R (R Z4994 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),Z6138,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),Z7461,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R (R Z5024 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1965,(R Z6214 u44 44),Z1965,Z1965⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7560 u44 44) u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4066 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1224 86),Z5390,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2145,(R Z6445 u64 64),Z2145,Z2145⟩,⟨(R u121 Z2940 121),(R Z7817 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4488,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),(R (R Z5765 u106 106) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,Z6666,Z2407,Z2407⟩,Z3247⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4724 u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1723,Z5958,Z1723,Z1723⟩,⟨Z2665,(R Z7106 u64 64),Z2665,Z2665⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1118 86),(R (R Z5040 u15 15) u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2020 103),Z6294,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7651 u64 64) u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4104 u15 15) u79 79),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1288,Z5524,Z1288,Z1288⟩,⟨Z2222,Z6524,Z2222,Z2222⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4572 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1497 u94 94),(R Z5788 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6702,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3323⟩,⟨⟨Z833,(R (R (R Z4934 u15 15) u79 79) u124 124),Z833,Z833⟩,⟨(R u103 Z1796 103),(R Z6010 u44 44),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2689,(R Z7226 u64 64),Z2689,Z2689⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R (R Z5056 u15 15) u79 79),Z1151,Z1151⟩,⟨(R Z2055 u39 39),(R Z6332 u44 44),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2897,(R (R Z7696 u64 64) u94 94),Z2897,Z2897⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1334,(R Z5585 u124 124),Z1334,Z1334⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6557 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3061⟩,⟨⟨(R u68 Z581 68),Z4620,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1592 91),(R Z5824 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2497,(R Z6883 u64 64),Z2497,Z2497⟩,Z3380⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z6086 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z7369 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1180,(R Z5298 u114 114),Z1180,Z1180⟩,⟨Z2076,(R Z6382 u44 44),Z2076,Z2076⟩,⟨(R u57 Z2921 57),(R (R (R Z7762 u44 44) u64 64) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1388 91),(R Z5693 u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2344,Z6602,Z2344,Z2344⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z4680 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1657 96),(R Z5853 u114 114),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2581,(R Z7015 u64 64),Z2581,Z2581⟩,Z3427⟩,⟨⟨(R u4 Z987 4),(R (R Z4998 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),(R Z6154 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z7478 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5028 u15 15) u79 79),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1972,(R Z6230 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2808 53),Z7586,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6462,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z7826 u44 44) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z450,Z4496,Z450,Z450⟩,⟨Z1450,(R Z5770 u106 106),Z1450,Z1450⟩,⟨(R u103 Z2429 103),(R Z6678 u44 44),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3263⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4731,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1735,Z5972,Z1735,Z1735⟩,⟨Z2671,Z7126,Z2671,Z2671⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1125 86),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2026 103),Z6306,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2865,(R Z7666 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4108 u15 15) u79 79),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1300,(R Z5542 u106 106),Z1300,Z1300⟩,⟨Z2235,(R Z6537 u94 94),Z2235,Z2235⟩,(R u57 Z3000 57)⟩,⟨⟨(R u91 Z535 91),(R Z4584 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),Z5795,(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨Z2484,(R Z6730 u64 64),Z2484,Z2484⟩,Z3341⟩,⟨⟨Z864,(R (R Z4940 u15 15) u79 79),Z864,Z864⟩,⟨(R u103 Z1803 103),(R Z6026 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7264 u64 64),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1158,Z5251,Z1158,Z1158⟩,⟨(R u103 Z2059 103),Z6340,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2904,Z7721,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z341 4),(R Z4230 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),(R (R Z5666 u106 106) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2308,(R (R Z6565 u64 64) u94 94),Z2308,Z2308⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u68 Z589 68),Z4632,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1639 96),Z5831,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2503,Z6934,Z2503,Z2503⟩,Z3386⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),Z6112,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z7410 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1206 u22 22) u32 32),Z5303,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u57 Z2089 57),(R Z6398 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),(R Z7775 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4302 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1392 91),Z5698,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z6618,Z2376,Z2376⟩,(R Z3206 u94 94)⟩,⟨⟨(R u78 Z682 78),(R Z4691 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u1 Z1672 1),(R Z5859 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,(R Z7029 u44 44),Z2618,Z2618⟩,Z3443⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6170,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2752 117),(R Z7500 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R (R Z5032 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R Z6254 u94 94),Z1976,Z1976⟩,⟨(R u53 Z2821 53),(R Z7617 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4090 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R (R Z5405 u114 114) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u44 44),Z6486,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2948 57),(R Z7842 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4502 u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1459,(R (R (R Z5776 u106 106) u114 114) u124 124),Z1459,Z1459⟩,⟨(R u103 Z2441 103),(R (R Z6686 u44 44) u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4925 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5986,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2675,(R (R Z7136 u64 64) u94 94),Z2675,Z2675⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1129,Z1129⟩,⟨Z2030,(R Z6312 u94 94),Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R (R Z7678 u44 44) u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4114 u15 15) u79 79),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1311,(R Z5560 u114 114),Z1311,Z1311⟩,⟨Z2239,(R Z6546 u94 94),Z2239,Z2239⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z551 4),Z4592,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1568,(R Z5802 u114 114),Z1568,Z1568⟩,⟨Z2488,(R Z6828 u64 64),Z2488,Z2488⟩,Z3355⟩,⟨⟨Z888,(R (R Z4945 u15 15) u79 79),Z888,Z888⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7284 u44 44),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1164,(R Z5270 u106 106),Z1164,Z1164⟩,⟨(R u103 Z2064 103),(R Z6348 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2908,(R (R Z7729 u46 46) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z351 4),Z4246,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1373 91),(R Z5671 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u46 46),Z6578,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u96 Z1649 96),(R Z5838 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6964,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨Z970,(R (R Z4977 u15 15) u79 79),Z970,Z970⟩,⟨(R u68 Z1864 68),Z6126,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),(R Z7433 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5334 u114 114),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 Z2100 57),(R Z6410 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),(R (R Z7790 u44 44) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4382 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5704,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u78 Z2384 78),(R Z6638 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3211⟩,⟨⟨(R u78 Z689 78),Z4704,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),Z5865,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z7068,Z2634,Z2634⟩,Z3471⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z7516,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5021 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1961,Z6206,Z1961,Z1961⟩,⟨(R u117 Z2782 117),(R Z7538 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4057 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5382,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 Z2126 121),(R Z6434 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7801,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4480,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1423 91),(R Z5760 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,(R Z6658 u46 46),Z2401,Z2401⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4716,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1717,(R Z5872 u124 124),Z1717,Z1717⟩,⟨Z2661,Z7089,Z2661,Z2661⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1108 86),(R (R Z5037 u15 15) u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2011 103),(R Z6276 u44 44),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2843 117),(R (R Z7626 u44 44) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4101 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5412 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,Z6512,Z2217,Z2217⟩,⟨(R u57 Z2953 57),(R (R Z7847 u44 44) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4560 u106 106),Z493,Z493⟩,⟨Z1472,(R (R Z5783 u106 106) u124 124),Z1472,Z1472⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6694 u46 46),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3317⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨Z2681,(R Z7187 u64 64),Z2681,Z2681⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R (R Z5053 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2050,Z6328,Z2050,Z2050⟩,⟨Z2892,(R Z7687 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4119 u15 15) u79 79),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1328,(R Z5573 u114 114),Z1328,Z1328⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6553 u46 46) u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z574 68),Z4608,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5819,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2494,(R Z6855 u64 64),Z2494,Z2494⟩,Z3375⟩,⟨⟨Z917,(R (R Z4950 u15 15) u79 79),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6074,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z7342 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1177,Z5288,Z1177,Z1177⟩,⟨Z2071,Z6370,Z2071,Z2071⟩,⟨(R u57 Z2917 57),(R (R Z7754 u44 44) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4266,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1384 91),Z5686,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,Z3158⟩,⟨⟨(R u78 Z632 78),(R Z4677 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5846,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6996 u44 44) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩,⟨⟨(R u4 Z982 4),(R (R Z4995 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),Z6146,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),Z7466,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R (R Z5025 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,(R Z6218 u46 46),Z1968,Z1968⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7567,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4068 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),Z5393,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6446 u64 64),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u121 Z2941 121),(R Z7818 u44 44),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z5767 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2413,(R Z6670 u64 64),Z2413,Z2413⟩,Z3258⟩,⟨⟨Z758,(R Z4726 u124 124),Z758,Z758⟩,⟨Z1726,Z5962,Z1726,Z1726⟩,⟨Z2666,Z7110,Z2666,Z2666⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1121 86),(R (R Z5041 u15 15) u79 79),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2021 103),Z6298,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2847 117),(R Z7659 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4105 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1289,Z5525,Z1289,Z1289⟩,⟨Z2224,Z6526,Z2224,Z2224⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4574 u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1498 u94 94),Z5789,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2481,(R Z6706 u64 64),Z2481,Z2481⟩,Z3327⟩,⟨⟨(R u65 Z840 65),(R (R Z4935 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1797 103),(R Z6014 u46 46),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2698,(R Z7237 u64 64),Z2698,Z2698⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1152,Z5201,Z1152,Z1152⟩,⟨Z2056,(R Z6334 u46 46),Z2056,Z2056⟩,⟨Z2899,(R Z7700 u44 44),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z335 4),(R Z4214 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1335 u94 94),Z5586,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2293 u124 124),(R Z6560 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u68 Z583 68),Z4624,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1597 91),(R (R Z5825 u114 114) u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2498,(R Z6900 u64 64),Z2498,Z2498⟩,Z3382⟩,⟨⟨(R Z942 u27 27),(R (R Z4970 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),Z6094,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R (R Z7391 u44 44) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1181,(R Z5299 u114 114),Z1181,Z1181⟩,⟨Z2082,(R Z6386 u46 46),Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4288,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1389 91),(R Z5694 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6606,Z2345,Z2345⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z651 u79 79),(R (R Z4684 u114 114) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z5854 u114 114) u124 124),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2582,(R Z7021 u64 64),Z2582,Z2582⟩,Z3428⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6160,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R (R Z7479 u44 44) u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5029 u15 15) u79 79),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1973,Z6234,Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R Z7587 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1253 57),Z5402,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z6470,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R (R Z7833 u44 44) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z456,Z4497,Z456,Z456⟩,⟨Z1452,(R Z5773 u106 106),Z1452,Z1452⟩,⟨(R u103 Z2432 103),(R Z6680 u44 44),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3293⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4732,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1736,Z5974,Z1736,Z1736⟩,⟨Z2672,(R Z7127 u64 64),Z2672,Z2672⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R (R Z5045 u15 15) u79 79) u114 114),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2027 103),Z6308,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2875,(R Z7672 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,(R Z5544 u106 106),Z1302,Z1302⟩,⟨Z2236,(R Z6538 u94 94),Z2236,Z2236⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z541 u79 79),(R Z4585 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u32 32),Z5797,(R (R (R Z1524 u14 14) u22 22) u32 32),(R (R (R Z1524 u14 14) u22 22) u32 32)⟩,⟨Z2485,(R Z6763 u64 64),Z2485,Z2485⟩,Z3351⟩,⟨⟨Z873,(R (R (R Z4942 u15 15) u79 79) u106 106),Z873,Z873⟩,⟨Z1805,(R Z6028 u64 64),Z1805,Z1805⟩,⟨(R Z2715 u114 114),(R Z7277 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1160,Z5254,Z1160,Z1160⟩,⟨(R u103 Z2060 103),Z6342,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2905,(R Z7722 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z345 4),Z4238,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),(R Z5667 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,(R (R Z6566 u64 64) u94 94),Z2310,Z2310⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z590 68),Z4634,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1640 96),Z5834,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2504,Z6940,Z2504,Z2504⟩,Z3388⟩,⟨⟨(R u91 Z958 91),(R (R Z4974 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z6114,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z7417,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1207 u32 32),(R Z5304 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2091 57),Z6402,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2929 57),(R Z7781 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨(R u91 Z1393 91),(R Z5699 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2378 78),Z6622,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u78 Z683 78),(R Z4692 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1680,(R (R Z5860 u114 114) u124 124),Z1680,Z1680⟩,⟨Z2620,(R (R Z7030 u44 44) u64 64),Z2620,Z2620⟩,Z3446⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z6174,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z7501,Z2753,Z2753⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2005 103),Z6262,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2833 117),(R Z7618 u44 44),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4092 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R Z5407 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2211 u44 44),(R Z6492 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z7843 u44 44) u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4504 u124 124),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1461,(R (R Z5778 u106 106) u114 114),Z1461,Z1461⟩,⟨(R u103 Z2444 103),(R (R Z6687 u44 44) u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5989 u94 94),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2677,(R Z7144 u64 64),Z2677,Z2677⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R (R Z5049 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2041,Z6314,Z2041,Z2041⟩,⟨(R Z2883 u64 64),(R Z7679 u44 44),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4115 u15 15) u79 79),Z281,Z281⟩,⟨Z1313,Z5562,Z1313,Z1313⟩,⟨Z2240,(R Z6548 u94 94),Z2240,Z2240⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z554 4),Z4596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5813,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2489,(R Z6829 u94 94),Z2489,Z2489⟩,Z3357⟩,⟨⟨(R Z890 u22 22),(R (R (R Z4946 u15 15) u79 79) u114 114),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1822 4),Z6050,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R Z7287 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3863,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,(R Z5273 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2065 103),Z6350,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2909,(R Z7731 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z352 4),Z4248,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1375 91),(R Z5681 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2319 u46 46),(R Z6581 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z619,Z4648,Z619,Z619⟩,⟨(R u96 Z1650 96),(R Z5839 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩,⟨⟨(R u4 Z973 4),(R (R Z4978 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,(R Z6129 u94 94),Z1865,Z1865⟩,⟨(R u117 Z2740 117),(R Z7434 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4053 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1212 86),Z5355,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2102 57),Z6418,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R (R Z7793 u46 46) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4386,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5706 u124 124),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u78 Z2389 78),Z6642,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3231⟩,⟨⟨(R u78 Z691 78),Z4705,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z5866 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z7071,Z2635,Z2635⟩,Z3472⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z6193 u94 94),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z7520,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R (R Z5022 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,Z6210,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7544,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z175,(R (R Z4058 u15 15) u79 79),Z175,Z175⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5383,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z7806,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4484,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5761 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2402,(R Z6660 u46 46),Z2402,Z2402⟩,Z3237⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4718,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1718,(R Z5914 u94 94),Z1718,Z1718⟩,⟨Z2662,Z7093,Z2662,Z2662⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1114 86),(R (R Z5038 u15 15) u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2012 103),(R Z6280 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7641,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z225,(R (R Z4102 u15 15) u79 79),Z225,Z225⟩,⟨(R u121 Z1279 121),(R Z5416 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6514 u44 44),Z2219,Z2219⟩,⟨(R u57 Z2954 57),(R (R Z7848 u44 44) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4566 u106 106) u114 114),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1473,(R Z5785 u106 106),Z1473,Z1473⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6698 u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3319⟩,⟨⟨Z811,(R (R Z4932 u15 15) u79 79),Z811,Z811⟩,⟨(R Z1790 u39 39),Z6006,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2683,(R Z7201 u64 64),Z2683,Z2683⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1147,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1147,Z1147⟩,⟨(R Z2052 u39 39),(R Z6329 u44 44),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2893,(R Z7691 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4120 u15 15) u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1329,(R Z5576 u114 114),Z1329,Z1329⟩,⟨(R Z2290 u106 106),(R (R Z6554 u46 46) u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z577 68),(R Z4612 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1588 96),Z5821,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2495,(R Z6873 u64 64),Z2495,Z2495⟩,Z3376⟩,⟨⟨(R Z938 u27 27),(R (R Z4951 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),Z6078,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),(R Z7352 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1178,(R Z5289 u124 124),Z1178,Z1178⟩,⟨Z2072,Z6374,Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R (R Z7758 u64 64) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4274 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1386 91),Z5688,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2336,Z6594,Z2336,Z2336⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z633 78),(R Z4678 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5848,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2573,(R (R Z7000 u64 64) u94 94),Z2573,Z2573⟩,Z3424⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6148,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2745 117),Z7472,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨Z2806,Z7576,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4074 u15 15) u79 79),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u96 Z1228 96),Z5396,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6453 u94 94),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u121 Z2942 121),Z7821,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,(R Z4492 u114 114),Z436,Z436⟩,⟨Z1447,(R (R Z5768 u106 106) u114 114),Z1447,Z1447⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6672 u64 64),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3259⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4728 u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1729,Z5966,Z1729,Z1729⟩,⟨Z2667,(R Z7117 u64 64),Z2667,Z2667⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R (R Z5042 u15 15) u79 79) u114 114),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2024 103),Z6302,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7661,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4106 u15 15) u79 79),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1291,(R Z5526 u114 114),Z1291,Z1291⟩,⟨Z2228,(R Z6530 u64 64),Z2228,Z2228⟩,(R (R (R Z2998 u106 106) u114 114) u124 124)⟩,⟨⟨Z523,(R Z4576 u106 106),Z523,Z523⟩,⟨Z1499,(R Z5790 u114 114),Z1499,Z1499⟩,⟨Z2482,(R Z6708 u64 64),Z2482,Z2482⟩,Z3331⟩,⟨⟨(R u65 Z843 65),(R (R Z4936 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6018,Z1799,Z1799⟩,⟨Z2699,(R Z7247 u64 64),Z2699,Z2699⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,Z5234,Z1155,Z1155⟩,⟨(R u103 Z2057 103),(R Z6336 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2902,(R Z7704 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z339 4),(R Z4216 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1336 u94 94),(R Z5664 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6561 u94 94),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z4626 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R Z5827 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2499,(R Z6916 u64 64),Z2499,Z2499⟩,Z3384⟩,⟨⟨(R u91 Z948 91),(R (R Z4971 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z6102,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7400,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,(R (R Z5300 u114 114) u124 124),Z1182,Z1182⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z7767 u64 64) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4295,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1390 91),(R (R Z5695 u114 114) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2346,(R Z6610 u44 44),Z2346,Z2346⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z679 78),(R Z4689 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1659,(R Z5855 u114 114),Z1659,Z1659⟩,⟨Z2585,(R Z7026 u64 64),Z2585,Z2585⟩,Z3430⟩,⟨⟨(R u4 Z990 4),(R (R Z5000 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6162,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z7482 u44 44) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6236,Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R (R Z7596 u64 64) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4086 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1254 57),(R Z5403 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2206,(R Z6474 u44 44),Z2206,Z2206⟩,⟨Z2946,(R Z7835 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R Z461 u14 14),Z4499,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1453,(R (R Z5774 u106 106) u114 114),Z1453,Z1453⟩,⟨(R u103 Z2435 103),(R Z6682 u44 44),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R u96 Z3294 96)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4921 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1760 u106 106),Z5978,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,(R Z7131 u94 94),Z2673,Z2673⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z5046 u15 15) u79 79) u114 114),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u103 Z2028 103),(R Z6309 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2878,Z7676,Z2878,Z2878⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1305,(R Z5550 u106 106),Z1305,Z1305⟩,⟨Z2237,(R Z6541 u94 94),Z2237,Z2237⟩,(R u57 Z3002 57)⟩,⟨⟨Z546,(R Z4587 u106 106),Z546,Z546⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),Z5798,(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨Z2486,(R Z6778 u64 64),Z2486,Z2486⟩,Z3352⟩,⟨⟨(R Z885 u22 22),(R (R Z4943 u15 15) u79 79),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z1808 103),Z6042,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7282 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3860,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1161,(R Z5255 u124 124),Z1161,Z1161⟩,⟨(R u103 Z2061 103),Z6344,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2906,(R Z7724 u44 44),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z346 4),(R Z4242 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1370 91),(R Z5668 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2313,(R (R Z6568 u64 64) u94 94),Z2313,Z2313⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4636,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1641 96),(R Z5836 u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2505,(R Z6945 u64 64),Z2505,Z2505⟩,Z3390⟩,⟨⟨(R u91 Z961 91),(R (R Z4975 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6118,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R Z7422 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5310 u124 124),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2093 57),Z6406,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2930 121),(R Z7786 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z5701,Z1394,Z1394⟩,⟨Z2382,(R Z6626 u64 64),Z2382,Z2382⟩,(R Z3208 u94 94)⟩,⟨⟨(R u78 Z685 78),Z4696,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R (R Z5861 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2621,(R Z7036 u64 64),Z2621,Z2621⟩,Z3469⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z6176,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z7510,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z5034 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2007 103),Z6270,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2834 117),(R Z7622 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4093 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),Z5408,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),(R Z6493 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7844 u44 44) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4510,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1464,(R Z5779 u106 106),Z1464,Z1464⟩,⟨(R Z2450 u79 79),(R (R Z6688 u44 44) u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u96 Z3306 96)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4928 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1765,(R Z5990 u94 94),Z1765,Z1765⟩,⟨Z2678,Z7146,Z2678,Z2678⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R Z5050 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2044,Z6318,Z2044,Z2044⟩,⟨(R Z2884 u64 64),(R (R Z7681 u44 44) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4116 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1316,Z5564,Z1316,Z1316⟩,⟨Z2241,(R (R Z6549 u44 44) u94 94),Z2241,Z2241⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z557 4),(R Z4600 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1581 96),(R Z5814 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2491,(R Z6838 u64 64),Z2491,Z2491⟩,Z3359⟩,⟨⟨(R u86 Z895 86),(R (R Z4947 u15 15) u79 79),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1825 4),Z6054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3599⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,(R (R Z5274 u106 106) u124 124),Z1169,Z1169⟩,⟨(R u103 Z2066 103),Z6358,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2910,(R Z7732 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z353 4),Z4250,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1377 91),Z5682,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2320 u46 46),(R Z6582 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4652 u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1651 96),(R Z5841 u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6976,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z6130 u94 94),Z1871,Z1871⟩,⟨(R u117 Z2741 117),(R Z7443 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4054 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),Z5356,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),Z6422,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R Z7795 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4398 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5707,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u78 Z2390 78),Z6646,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z693 78),Z4706,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1703 65),(R Z5867 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z7072 u94 94),Z2639,Z2639⟩,Z3475⟩,⟨⟨(R u68 Z1013 68),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),(R Z6194 u94 94),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7521 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z6212,Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R (R Z7557 u44 44) u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4060 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5389,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2131 u106 106),Z6442,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),(R (R Z7811 u44 44) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5764 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2404,Z6664,Z2404,Z2404⟩,Z3245⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4720,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1720,Z5954,Z1720,Z1720⟩,⟨Z2663,(R Z7094 u64 64),Z2663,Z2663⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1115 86),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2013 103),Z6286,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2845 117),(R Z7642 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,(R (R Z4103 u15 15) u79 79),Z228,Z228⟩,⟨(R u121 Z1280 121),Z5417,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z6518 u46 46),Z2220,Z2220⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4568 u106 106) u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1495 u94 94),(R (R Z5787 u106 106) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6700 u46 46) u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3321⟩,⟨⟨(R u1 Z814 1),(R (R Z4933 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u39 39),Z6008,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2684,(R Z7214 u64 64),Z2684,Z2684⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1148,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1148,Z1148⟩,⟨(R Z2053 u39 39),(R Z6330 u44 44),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2896,(R Z7695 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R Z328 u79 79),Z4190,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1330,Z5583,Z1330,Z1330⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6556 u46 46) u94 94),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z580 68),Z4616,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1590 91),(R Z5823 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2496,(R (R Z6877 u44 44) u64 64),Z2496,Z2496⟩,Z3378⟩,⟨⟨Z940,(R (R Z4967 u15 15) u79 79),Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z6082 u44 44),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,Z5294,Z1179,Z1179⟩,⟨Z2073,Z6378,Z2073,Z2073⟩,⟨(R u57 Z2920 57),(R (R (R Z7759 u44 44) u46 46) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4282,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1387 91),Z5689,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R Z6597 u64 64),Z2342,Z2342⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z634 78),(R Z4679 u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5849,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2576,(R Z7008 u64 64),Z2576,Z2576⟩,Z3425⟩,⟨⟨(R u4 Z986 4),(R (R Z4997 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R Z6150 u44 44),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z7473 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5027 u15 15) u79 79),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1971,Z6226,Z1971,Z1971⟩,⟨(R u53 Z2807 53),(R Z7577 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4076 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1235,Z5399,Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z6454 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7824 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4495,Z440,Z440⟩,⟨Z1448,(R Z5769 u106 106),Z1448,Z1448⟩,⟨Z2428,(R (R Z6674 u44 44) u46 46),Z2428,Z2428⟩,Z3261⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4730,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1734,Z5970,Z1734,Z1734⟩,⟨Z2668,Z7122,Z2668,Z2668⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R Z5043 u15 15) u79 79) u114 114),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2025 103),Z6304,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2859,Z7665,Z2859,Z2859⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4107 u15 15) u79 79),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1299,Z5531,Z1299,Z1299⟩,⟨Z2230,(R Z6532 u64 64),Z2230,Z2230⟩,Z2999⟩,⟨⟨(R u91 Z529 91),(R (R Z4580 u106 106) u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1507,(R Z5793 u124 124),Z1507,Z1507⟩,⟨Z2483,(R Z6710 u64 64),Z2483,Z2483⟩,Z3337⟩,⟨⟨Z859,(R (R Z4938 u15 15) u79 79),Z859,Z859⟩,⟨(R u103 Z1802 103),Z6022,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2713 u114 114) u124 124),(R (R Z7256 u64 64) u94 94),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1157,(R Z5248 u106 106),Z1157,Z1157⟩,⟨(R u103 Z2058 103),Z6338,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2903,(R Z7717 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z340 4),Z4224,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1337 u94 94),(R Z5665 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,(R Z6562 u94 94),Z2295,Z2295⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u68 Z587 68),(R Z4628 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1638 96),(R Z5829 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2502,(R Z6931 u64 64),Z2502,Z2502⟩,Z3385⟩,⟨⟨(R u91 Z952 91),(R (R Z4972 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),Z6110,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2734 53),(R Z7401 u94 94),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5302 u114 114),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u57 Z2086 57),Z6394,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R (R Z7768 u64 64) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4298,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1391 91),(R Z5697 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2347,(R Z6614 u46 46),Z2347,Z2347⟩,Z3196⟩,⟨⟨(R u78 Z680 78),(R Z4690 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1663 1),(R Z5856 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7028 u44 44),Z2613,Z2613⟩,Z3441⟩,⟨⟨(R u68 Z999 68),(R (R Z5001 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6166 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2751 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),(R (R Z5031 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R Z6253 u94 94),Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R Z7604 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4088 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5404 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2207,(R Z6478 u46 46),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R (R Z7836 u44 44) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4500,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1458,(R (R Z5775 u106 106) u114 114),Z1458,Z1458⟩,⟨(R u103 Z2438 103),(R (R Z6685 u44 44) u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R u96 Z3299 96)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4923 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5982,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2674,(R Z7135 u94 94),Z2674,Z2674⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5047 u15 15) u79 79),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u103 Z2029 103),(R Z6310 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2880 u64 64),(R Z7677 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4113 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1310,Z5559,Z1310,Z1310⟩,⟨Z2238,(R Z6545 u94 94),Z2238,Z2238⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z548 4),(R Z4588 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,Z5800,Z1553,Z1553⟩,⟨Z2487,(R Z6792 u64 64),Z2487,Z2487⟩,Z3353⟩,⟨⟨(R Z887 u22 22),(R (R Z4944 u15 15) u79 79),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1815,Z6044,Z1815,Z1815⟩,⟨(R Z2717 u124 124),(R (R Z7283 u44 44) u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3861,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1163,(R Z5268 u106 106),Z1163,Z1163⟩,⟨(R u103 Z2062 103),(R Z6346 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2907,(R (R Z7726 u44 44) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z347 4),(R Z4244 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1372 91),(R (R Z5669 u106 106) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u46 46),Z6570,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z599,(R Z4640 u124 124),Z599,Z599⟩,⟨(R u96 Z1642 96),Z5837,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩,⟨⟨Z966,(R (R (R Z4976 u15 15) u79 79) u124 124),Z966,Z966⟩,⟨(R u68 Z1863 68),Z6122,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z7428,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1209 86),Z5312,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2095 57),(R Z6409 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R (R Z7787 u44 44) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1410,(R Z5702 u124 124),Z1410,Z1410⟩,⟨(R u78 Z2383 78),(R Z6634 u44 44),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z687 78),(R Z4700 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),(R Z5862 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z7052 u64 64),Z2623,Z2623⟩,Z3470⟩,⟨⟨(R u68 Z1008 68),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z7511 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1103 86),(R (R Z5035 u15 15) u79 79),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2008 103),Z6272,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7623 u44 44) u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4095 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5409 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2213 u44 44),(R Z6494 u94 94),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z2951 57),(R (R (R Z7845 u44 44) u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4512,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1469,(R (R Z5780 u106 106) u124 124),Z1469,Z1469⟩,⟨Z2454,(R Z6690 u46 46),Z2454,Z2454⟩,(R u96 Z3310 96)⟩,⟨⟨(R u78 Z799 78),(R (R Z4929 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1787 u39 39),Z5994,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2679,(R (R Z7163 u44 44) u46 46),Z2679,Z2679⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨Z1135,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1135,Z1135⟩,⟨Z2045,Z6322,Z2045,Z2045⟩,⟨(R Z2885 u64 64),(R (R Z7684 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4117 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1317,Z5570,Z1317,Z1317⟩,⟨Z2273,(R (R Z6550 u44 44) u94 94),Z2273,Z2273⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z560 4),Z4602,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1583 96),(R Z5817 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2492,(R (R Z6843 u44 44) u94 94),Z2492,Z2492⟩,Z3372⟩,⟨⟨(R u86 Z901 86),(R (R Z4948 u15 15) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1828 4),(R Z6061 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z7306 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1175,(R Z5276 u106 106),Z1175,Z1175⟩,⟨Z2067,(R Z6361 u94 94),Z2067,Z2067⟩,⟨Z2911,(R (R Z7747 u64 64) u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z361 68),Z4252,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1379 91),Z5683,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2322,(R Z6584 u44 44),Z2322,Z2322⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4674 u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1652 96),Z5843,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3418⟩,⟨⟨(R u4 Z978 4),(R (R Z4993 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6136,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R (R Z7452 u64 64) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4055 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),Z5362,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R Z7796 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5755 u106 106) u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u78 Z2394 78),(R Z6654 u44 44),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z696 78),Z4707,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5868,Z1706,Z1706⟩,⟨Z2649,(R Z7081 u64 64),Z2649,Z2649⟩,Z3477⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z6200,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7525 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26963 ok26963)
