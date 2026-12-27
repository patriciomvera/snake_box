import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 1080976068271767582) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 1022435872735952918) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 96767089967126) (lf 17114718383) (lf 17114718383))) (node (node (lf 1646761) (lf 837768495663366196) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 98967723868206) (lf 12550824099) (lf 12550824099)) (node (lf 16443285653) (lf 1022431476971077688) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 14765260832) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1135030260326170720) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 9372062984415078187066) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 693631315408535564) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260685) (lf 12617318460) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477269) (lf 1117004865827602460) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 9372026979807314968678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 846754802251038734) (lf 62129454227497) (lf 62129454227497)) (lf 3375437))) (node (node (node (lf 1204359) (lf 1089564) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 1080987063388209182) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 124804905369626) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 7674566195271317061658) (lf 974965) (lf 974965))) (node (node (lf 13624369291) (lf 1008908580038639674) (lf 13624369291) (lf 13624369291)) (node (lf 101716973625493) (lf 102266661453876) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 124807723941956) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905708437688) (lf 936838887815757860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12147925139) (lf 1117019159478976519) (lf 12147925139) (lf 12147925139)) (node (lf 12685107381) (lf 9298276018015710412876) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 101164465455116) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 118760544075846) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 15301640220) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1022420478901846028) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 6789077440436839301140) (lf 1941707) (lf 1941707)) (lf 3342681))) (node (node (node (lf 1613957) (lf 98964972404766) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 1080962874132037676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595473) (lf 124805308022816) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056419) (lf 107762474844186) (lf 2056419) (lf 2056419))) (node (node (lf 113811198697611) (lf 1026933973664432206) (lf 113811198697611) (lf 113811198697611)) (node (lf 135252279705766) (lf 8855446060660679245876) (lf 135252279705766) (lf 135252279705766)) (node (lf 9076798002144061472918) (lf 15235514472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664395965) (lf 11140923430) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797333) (lf 136347495153692) (lf 2214797333) (lf 2214797333)) (node (lf 12617973920) (lf 139652339056726) (lf 12617973920) (lf 12617973920)) (node (lf 1859779) (lf 14899314700) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 1802344) (lf 3457327) (lf 3457327))) (node (node (lf 11476967587) (lf 1080990361923141660) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 1022413881966198798) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 87970862596116) (lf 7584194605) (lf 7584194605)) (lf 3342697))) (node (node (node (lf 598033) (lf 131950321729580) (lf 598033) (lf 598033)) (node (lf 11216124826914795094032) (lf 16107044908) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 999902482107170848) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (node (lf 2039993) (lf 112162668904506) (lf 2039993) (lf 2039993)) (node (lf 14564384921) (lf 6493920523659648335884) (lf 14564384921) (lf 14564384921)) (node (lf 140204511772894) (lf 12348538936) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 7969822190145161576596) (lf 927840484519739420) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13758963909) (lf 138555109113976) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 720654009865863182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506491)) (node (node (lf 11745435815) (lf 810743593928343582) (lf 11745435815) (lf 11745435815)) (node (lf 130306960629901) (lf 124804502372372) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 936830093333495828) (lf 8523751535) (lf 8523751535)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 138547391594503) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 1035941170838618142) (lf 12416524453) (lf 12416524453)) (node (lf 131406606491847) (lf 15234940950) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577312605488510992464) (lf 120956345892886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812045835) (lf 12080685108) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286613) (lf 112161863598126) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 16845832248) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2089207) (lf 91270471270436) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 1080989263820882020) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 123160269340878) (lf 7674566187574735667212) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260687) (lf 1818686) (lf 3260687) (lf 3260687))) (node (node (lf 10478020867438799962124) (lf 1008919572671741980) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 78072305401870) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408207))) (node (node (node (lf 1597579) (lf 123151744991239) (lf 1597579) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 1080989262411497502) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192781) (lf 1022408385615937568) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 720660609754202138) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 963882479369502796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 9371783757939645825076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 124809469542470) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905573990584) (lf 114360215797796) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10256524826167014998022) (lf 2953035804) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 138551150198964) (lf 138552290541646) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025113761) (lf 103363488743436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 13288407110) (lf 3244321) (lf 3244321))) (node (node (lf 53328528793617) (lf 16912449564) (lf 53328528793617) (lf 53328528793617)) (node (lf 972891882211819716) (lf 1022435872064864268) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958091) (lf 6936669407425293664276) (lf 1958091) (lf 1958091)) (lf 3473761))) (node (node (node (lf 319495) (lf 131950321729566) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 12482723884) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 1022413883442593828) (lf 132506252353737) (lf 132506252353737)) (node (lf 1728691) (lf 120956614672410) (lf 1728691) (lf 1728691))) (node (node (lf 927837190414786694) (lf 1135020364721520718) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135251876954262) (lf 9150611980239078457396) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769431) (lf 1818723) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139548161054572732) (lf 846773493948710960) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5972959257) (lf 102258474057756) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 138553498501216) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 81373390077966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260721)) (node (node (lf 55528894341157) (lf 1117024657037197340) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 1022435872199081998) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 96766955749396) (lf 8389501005) (lf 8389501005)) (lf 3457387))) (node (node (node (lf 1253511) (lf 810743599364210734) (lf 1253511) (lf 1253511)) (node (lf 16174686377) (lf 1080987063388209196) (lf 16174686377) (lf 16174686377)) (node (lf 14564352149) (lf 124806381420592) (lf 14564352149) (lf 14564352149)) (node (lf 2007269) (lf 972865486348337184) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 16107217008) (lf 14026940559) (lf 14026940559)) (node (lf 16711622825) (lf 8265069188806141919290) (lf 16711622825) (lf 16711622825)) (node (lf 15101272217) (lf 990873291277369356) (lf 15101272217) (lf 15101272217)) (node (lf 3416479) (lf 118759604551736) (lf 3416479) (lf 3416479))) (node (node (lf 10403070090) (lf 1144013269854748700) (lf 10403070090) (lf 10403070090)) (node (lf 1630279) (lf 8855464099248444571744) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 87970459942926) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 12080021534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 124809334915092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 14899380244) (lf 7449927759) (lf 7449927759)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 95666571690012) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 14362001438) (lf 3959808043) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 1022420479841370138) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 114359276273686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9597722763) (lf 1035926879268028468) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 125356003328046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 114355853721662) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 990888686051000356) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1117018059967332359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064438813) (lf 138552156323916) (lf 33539064438813) (lf 33539064438813)) (node (lf 139652943757518) (lf 87970325725196) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227925) (lf 936856481612562500) (lf 3227925) (lf 3227925))) (node (node (lf 34636831121435) (lf 1117005965339246620) (lf 34636831121435) (lf 34636831121435)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 108861181181966) (lf 909411) (lf 909411)) (lf 3244369))) (node (node (node (lf 1089541) (lf 125353386082332) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307602444) (lf 1135039055815114782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901350691461164236816) (lf 124805307678752) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056437) (lf 96767358402586) (lf 2056437) (lf 2056437))) (node (node (lf 918813498284261508) (lf 1035940073407561804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416606375) (lf 8855355988668131672116) (lf 12416606375) (lf 12416606375)) (node (lf 135804653068487) (lf 124809469624400) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 14899511332) (lf 2072827) (lf 2072827))) (node (node (lf 14429659287) (lf 112155286552604) (lf 14429659287) (lf 14429659287)) (node (lf 69823216607263) (lf 9298239990318203011150) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709622460577) (lf 999906878811570188) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 14765654096) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164750401552) (lf 1080987063388209180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980235) (lf 15234859020) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 84672327663636) (lf 2056395) (lf 2056395)) (lf 3391845))) (node (node (node (lf 1368199) (lf 102263507337260) (lf 1368199) (lf 1368199)) (node (lf 1071953480082866342) (lf 1135009369000722476) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8855378520966094717072) (lf 1022424878559035428) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131109) (lf 738678306798600224) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731791) (lf 1026938371845161046) (lf 2214731791) (lf 2214731791)) (node (lf 1405189058262892568) (lf 9371981916323250487348) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 66526963769417) (lf 5903597691702104670220) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884832141422) (lf 107763951239216) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12416393367) (lf 126450682658844) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 675618013592076302) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211577)) (node (node (lf 1026913085091496068) (lf 1144050653250650140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510062301381) (lf 1022399588717477908) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517101) (lf 990895282047123476) (lf 16980517101) (lf 16980517101)) (lf 3441009))) (node (node (node (lf 1253509) (lf 11678031918) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 1080990361923141676) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 1022435874480783408) (lf 16443482329) (lf 16443482329)) (node (lf 8523817079) (lf 107762877497376) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 16912449543) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665770) (lf 131953878499386) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930329) (lf 5903633720499123699724) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 12348883000) (lf 3211529) (lf 3211529))) (node (node (lf 102264984453258) (lf 1116994970222805020) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217785703672605851654) (lf 9371981942711529554020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 7674593210272011567118) (lf 66527500755045) (lf 66527500755045)) (lf 3260741)) (node (node (lf 3825541159) (lf 1135006070465789982) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 16845537300) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 999883789738131478) (lf 16175194343) (lf 16175194343)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 113258757996572) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 16107044894) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 1022435873004388378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1085498367919390896) (lf 14899396630) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403045515) (lf 1135006071070359604) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995733) (lf 139649654702126) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419007622332438) (lf 811070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 990893084097576996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836929063844724740) (lf 1080990363332509798) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570810925) (lf 9150611993433217990732) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769312) (lf 990888684440387596) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211543) (lf 14765555780) (lf 3211543) (lf 3211543))) (node (node (lf 17044242358287) (lf 1117010363385823260) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 14765113358) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609))) (node (node (node (lf 565253) (lf 136347495137287) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 1135002771930857516) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573321) (lf 1022435873407041568) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 846761399320805402) (lf 2056439) (lf 2056439))) (node (node (lf 43433863667727) (lf 1144026464464650316) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577405079) (lf 131953475846196) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571270) (lf 124809335472216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 101166210285606) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 123151745007644) (lf 1677910037) (lf 1677910037)) (node (lf 12685025441) (lf 126458199326806) (lf 12685025441) (lf 12685025441)) (node (lf 827491) (lf 118756651761676) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 14765719640) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 1080989262411497500) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 1022401787338113038) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7969714097152671875092) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 598023) (lf 1089580) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 1135019264605519916) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 124809469263908) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 828750299346173984) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473613) (lf 1117010364258517078) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 9298276004821570879540) (lf 12416622761) (lf 12416622761)) (node (lf 12691900407449987383320) (lf 78074720927756) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 14765391920) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 139646432804892) (lf 14563877013) (lf 14563877013)) (node (lf 11953832472922519257092) (lf 139653412798566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 693632412101591054) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 1368103) (lf 360478) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1022408384810631188) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 936830091722735636) (lf 16980484301) (lf 16980484301)) (lf 3473779))) (node (node (node (lf 1384593) (lf 1080959577006932014) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 1144046255204073516) (lf 12148170899) (lf 12148170899)) (node (lf 16443449493) (lf 15235153968) (lf 16443449493) (lf 16443449493)) (node (lf 8523800663) (lf 114359947362336) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1026943867054456837) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 9298167921729048674362) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218701) (lf 6936669403027247153164) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326217) (lf 114361826410556) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 13690830876) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151171) (lf 9298276031209849946212) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243881) (lf 792711606722494478) (lf 62129454243881) (lf 62129454243881)) (lf 3227975)) (node (node (lf 7046766629) (lf 1135009369000722462) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945547) (lf 1022408384944848918) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718439) (lf 990879889018322966) (lf 17114718439) (lf 17114718439)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 1117004865827602462) (lf 11879653543) (lf 11879653543)) (node (lf 131406606508239) (lf 124809334931478) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040714415) (lf 7674674279463350894614) (lf 16040714415) (lf 16040714415))) (node (node (lf 7379454317793767374980) (lf 918833288956182580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 102266258800686) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854691524) (lf 1022435875017654328) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2040055) (lf 14899478560) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1144037459580928096) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486385306) (lf 9372080998813587701818) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202833862863) (lf 84671790792716) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 13959299134) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477261) (lf 1135019264605519900) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466157489772093574) (lf 9298276032309361573990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601)) (lf 3391821))) (node (node (node (lf 1335431) (lf 229383) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1135030259721961502) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434513) (lf 15234973722) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 7969714100451206758426) (lf 958563) (lf 958563))) (node (node (lf 7453250302387237781643) (lf 1026922978548154426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 8264979113515059462196) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 15235317828) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 11006361636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12147957909) (lf 1135039056419192944) (lf 12147957909) (lf 12147957909)) (node (lf 16980091067) (lf 126457662455886) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212065) (lf 7969840193544191967244) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490077) (lf 122060556255302) (lf 3490077) (lf 3490077))) (node (node (lf 18144022470681) (lf 15435874332) (lf 18144022470681) (lf 18144022470681)) (node (lf 14027399365) (lf 124803965501452) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 82473304375316) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 1105927) (lf 112159112134686) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1135006070465789996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 15235022880) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056403) (lf 114359544709146) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 1035941172919189582) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135252279705750) (lf 9298167918430513791028) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798001593970114710) (lf 1859804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 990893084902883376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410069) (lf 138546786844700) (lf 3825410069) (lf 3825410069)) (node (lf 12617908384) (lf 9298276023513268551766) (lf 12617908384) (lf 12617908384)) (node (lf 1859747) (lf 9396092940) (lf 1859747) (lf 1859747)) (node (lf 3178801) (lf 1818728) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 1117019159478976540) (lf 12013838499) (lf 12013838499)) (node (lf 100344827885064449117683724) (lf 1022425976594284558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 738671709728833556) (lf 8389501029) (lf 8389501029)) (lf 3359083))) (node (node (node (lf 598057) (lf 136348368306220) (lf 598057) (lf 598057)) (node (lf 11879702697) (lf 16643981356) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 124805710676006) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 846764697855688736) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 15301910628) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 8265060181606887161914) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 6936642381429482881036) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204511707358) (lf 7674728341350577111096) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1269787) (lf 12080021532) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 139654620758136) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 7674566188674247294990) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 15503532199) (lf 11677319198) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132676) (lf 1022425976996937748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 114359142055956) (lf 7584211023) (lf 7584211023)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 9059942428) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 1080977167783411742) (lf 12416589993) (lf 12416589993)) (node (lf 122609439662223) (lf 16845553686) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992432) (lf 122055857520662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885787659) (lf 1008905281503756340) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269451923604) (lf 124807187071036) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781975) (lf 6789194542823244169252) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 1080989263955099748) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 125358016593996) (lf 33539064504365) (lf 33539064504365)) (node (lf 139653010940118) (lf 7969714092754625363980) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326223) (lf 852030) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 1026933971449659420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436416071) (lf 9372081028500401651824) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 9529966606) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440975))) (node (node (node (lf 1335443) (lf 125351036682245) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1117018059967332382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418129) (lf 1022413883174158368) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 87971265249306) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 13691297868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 7600977391653600460852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 124807858159686) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024123) (lf 122060555976740) (lf 1024123) (lf 1024123))) (node (node (lf 84023517438318590189256710) (lf 95660598870044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576082975) (lf 139651802185806) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890961617) (lf 936825693676224524) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 972891875701358672) (lf 3277089) (lf 3277089))) (node (node (lf 10625473221738958618640) (lf 17046683676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 124809334849548) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 7674539170375017906196) (lf 1958059) (lf 1958059)) (lf 3490145))) (node (node (node (lf 581639) (lf 95666437472300) (lf 581639) (lf 581639)) (node (lf 131403519221927) (lf 1008908577555300396) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353681) (lf 1022418281489170468) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224480056518695862450) (lf 14765211674) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837190347636870) (lf 14362001413) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1515577) (lf 9371972909123995729972) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1859806) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548160517701820) (lf 103365904662576) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5973155865) (lf 112155286667292) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 5682272792713718054926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 88253503491431971867082756) (lf 1135039055815114780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301387) (lf 124804100063246) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 7674674278363839266836) (lf 8389500973) (lf 8389500973)) (lf 3285391))) (node (node (node (lf 1384583) (lf 918829990421299246) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 1135030259721961516) (lf 16174686353) (lf 16174686353)) (node (lf 14832787653) (lf 936845486160740400) (lf 14832787653) (lf 14832787653)) (node (lf 16443547829) (lf 120957016981536) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 16644087928) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 123157785346106) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 999880490532110348) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 120958627938360) (lf 3514795) (lf 3514795))) (node (node (lf 12483518610) (lf 12482723868) (lf 12483518610) (lf 12483518610)) (node (lf 47834058006599) (lf 9298240000213807661152) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071983720075411622) (lf 7674584203072756809742) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3547567)) (node (node (lf 1384489) (lf 1026919677798285342) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 124809469132820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 9932963860) (lf 8523735119) (lf 8523735119)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 98964972404764) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 15033171998) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 124804905025562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 118757322850326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403029131) (lf 1080962875541815348) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025196665124454420) (lf 131953073193006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254343) (lf 124809065988158) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 792723701350400036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 1135032459349426276) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 139651667968076) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 6936714439023520940044) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 114362363281476) (lf 3277077) (lf 3277077))) (node (node (lf 18144022421519) (lf 1135020364117164060) (lf 18144022421519) (lf 18144022421519)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 999913476015652878) (lf 909355) (lf 909355)) (lf 3342673))) (node (node (node (lf 106501) (lf 126452897726492) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 1144046255204073502) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 1022424878290599968) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007267) (lf 101165404979226) (lf 2007267) (lf 2007267))) (node (node (lf 112159649513604) (lf 1080976069681348684) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416606359) (lf 8265069185507607035956) (lf 12416606359) (lf 12416606359)) (node (lf 122609976533143) (lf 124808529248336) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 11006705700) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 113254932398108) (lf 14429642899) (lf 14429642899)) (node (lf 1432213954964701230) (lf 9372026966613175435342) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1013431976714764448) (lf 107761535320076) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 14899871824) (lf 3227943) (lf 3227943))) (node (node (lf 15100813465) (lf 1117015860944044060) (lf 15100813465) (lf 15100813465)) (node (lf 13893198019) (lf 16845471756) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 6789122476433113088020) (lf 2056363) (lf 2056363)) (lf 3424613))) (node (node (node (lf 1630343) (lf 112159112134700) (lf 1630343) (lf 1630343)) (node (lf 1071953480082866318) (lf 1144016568389681196) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8855446076609906966672) (lf 1022425978070679588) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131061) (lf 90170691190816) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473615) (lf 1035945571099918422) (lf 3288473615) (lf 3288473615)) (node (lf 1405189058262794264) (lf 9150666023434607001652) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769369) (lf 6493893502061884063756) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 108863462883376) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877015) (lf 131948911886364) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 990874390923231246) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227961)) (node (node (lf 8412526037914533249156) (lf 1144052852273938460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 1022401787740766228) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 999902481301864468) (lf 16175177933) (lf 16175177933)) (lf 3457393))) (node (node (node (lf 1384581) (lf 1026916381478387758) (lf 1384581) (lf 1384581)) (node (lf 1482931) (lf 1117019159478976556) (lf 1482931) (lf 1482931)) (node (lf 14832836757) (lf 124809335144496) (lf 14832836757) (lf 14832836757)) (node (lf 8121147495) (lf 108862389141536) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 17046683653) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 82472767504396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227913) (lf 12616974396) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 1135009369000722460) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821732469624815622) (lf 9150666049822886068324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 747675610448707598) (lf 57731273498665) (lf 57731273498665)) (lf 3342661)) (node (node (lf 7046766631) (lf 1144013269854748702) (lf 7046766631) (lf 7046766631)) (node (lf 12322920481182758551622) (lf 1022401787874983958) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114734831) (lf 84672461881366) (lf 17114734831) (lf 17114734831)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 117656670355484) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 16643981342) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 10067181590) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476787339) (lf 1144013270325116980) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 8855446057362144362542) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 1859646) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775325369) (lf 828752498369429540) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836931263069331460) (lf 1080990363466727526) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570810909) (lf 9371972922318135263308) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 792710507210866700) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227927) (lf 14899773508) (lf 3227927) (lf 3227927))) (node (node (lf 34636696870935) (lf 1135024762163740700) (lf 34636696870935) (lf 34636696870935)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 14899331086) (lf 1958125) (lf 1958125)) (lf 3227993))) (node (node (node (lf 1155205) (lf 136348502523932) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 927840484519739436) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 124809335013408) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023651) (lf 103364428267546) (lf 2023651) (lf 2023651))) (node (node (lf 81604190059559036492267526) (lf 963883578881130574) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12013854871) (lf 136351522422836) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 124809469689944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347516) (lf 103365233573926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797335) (lf 125351036698652) (lf 2214797335) (lf 2214797335)) (node (lf 12416589985) (lf 131955757547606) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 122060555780108) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 14899937368) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 1117018059967332380) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 1022405085873045518) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 990879888884105236) (lf 7584194661) (lf 7584194661)) (lf 3424615))) (node (node (node (lf 139269) (lf 123154228576300) (lf 139269) (lf 139269)) (node (lf 26941189365801) (lf 13825065004) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761491) (lf 124805576458276) (lf 1761491) (lf 1761491)) (node (lf 16980582645) (lf 101165807632416) (lf 16980582645) (lf 16980582645))) (node (node (lf 5435957261) (lf 1117010364392734806) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 9372062981116543303732) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 5682263784414951669772) (lf 15101272279) (lf 15101272279)) (node (lf 140204310388959) (lf 14899609648) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416458905) (lf 11677319196) (lf 12416458905) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 136355548954736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 999883789201260558) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 10846892702916925472774) (lf 131948911886366) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323533) (lf 1022413882368851988) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399366860) (lf 972858889278570516) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3252619))) (node (node (node (lf 1646737) (lf 1116988374025961518) (lf 1646737) (lf 1646737)) (node (lf 1532083) (lf 1135043453861691436) (lf 1532083) (lf 1532083)) (node (lf 16443482309) (lf 16845766704) (lf 16443482309) (lf 16443482309)) (node (lf 7986798679) (lf 118757993938976) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 1026943869269082208) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 9298239979323086733370) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 7674539165976971395084) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 118759872987196) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025429) (lf 1008918473160097820) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023109831) (lf 9372063007504822370404) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 96766553096206) (lf 66527500754985) (lf 66527500754985)) (lf 3260743)) (node (node (lf 3825606697) (lf 927853678659469342) (lf 3825606697) (lf 3825606697)) (node (lf 114912858300559) (lf 1022418280549646358) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 999887088273063958) (lf 16040911055) (lf 16040911055)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 125353386082309) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 13825064990) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945487) (lf 124809469149206) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974385) (lf 101165136543766) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 927840488210939956) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 8855274920576303972398) (lf 1482805) (lf 1482805)) (node (lf 990910679371776148) (lf 124806918635576) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17114783975) (lf 10738270240) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 1035953267547095140) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 9150512914241415659596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 6493974566855176880140) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211535) (lf 14496235582) (lf 3211535) (lf 3211535))) (node (node (lf 33537050976269) (lf 963883575726948380) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 9372063008604333998182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 120955809021966) (lf 66528037642313) (lf 66528037642313)) (lf 3457357))) (node (node (node (lf 1204363) (lf 1105948) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 1144037459110920222) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395977) (lf 16845586458) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 990879889286758426) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 1080966174076698682) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 8855274923874838855732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1022431477910601798) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521802424) (lf 107763145932836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810731505810817156) (lf 1144046255673950320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 131955220676686) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179345) (lf 990895281510252556) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 14765572166) (lf 3178785) (lf 3178785))) (node (node (lf 18144022470673) (lf 16107044892) (lf 18144022470673) (lf 18144022470673)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 5903651739295679725588) (lf 1958115) (lf 1958115)) (lf 3375457))) (node (node (node (lf 122887) (lf 1089566) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 1144013269854748716) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 16845635616) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 118757591285786) (lf 1859795) (lf 1859795))) (node (node (lf 927820697673220230) (lf 1080977169192976462) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1107986675349635222) (lf 8486529193584326639668) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 2056412) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 828759095439196208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972893717) (lf 139646432690204) (lf 5972893717) (lf 5972893717)) (node (lf 12349472928) (lf 131956428636256) (lf 12349472928) (lf 12349472928)) (node (lf 1876069) (lf 7674512145478718750734) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 1351717) (lf 1135033558256893980) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 936826794463068174) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 90169885884436) (lf 7315693645) (lf 7315693645)) (lf 3391851))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702673) (lf 16912449580) (lf 11879702673) (lf 11879702673)) (node (lf 14832836819) (lf 15235072038) (lf 14832836819) (lf 14832836819)) (node (lf 2072821) (lf 103364830920736) (lf 2072821) (lf 2072821))) (node (node (lf 10805715087) (lf 15435874309) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 9150503897146556252218) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 7231790286609372577804) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678942) (lf 936849884542795832) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 32437673631771) (lf 1080962874132037660) (lf 32437673631771) (lf 32437673631771)) (node (lf 15369609413) (lf 139654889193596) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 990879888481452046) (lf 135805189808295) (lf 135805189808295)) (lf 3195197)) (node (node (lf 11745419427) (lf 1080959575597105182) (lf 11745419427) (lf 11745419427)) (node (lf 8117504253868195217548) (lf 1022431474555158548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 122060555845652) (lf 7584210991) (lf 7584210991)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 2953019397) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 1117005965339246622) (lf 3154485291) (lf 3154485291)) (node (lf 131406606491791) (lf 1022405086678351898) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225344864161882050265136) (lf 10066837526) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5033271307) (lf 1026919680013271092) (lf 5033271307) (lf 5033271307)) (node (lf 33538661720085) (lf 113261375242286) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854576788) (lf 15235252284) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023655) (lf 6936768495413189017636) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1117018059967332357) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 131955086458956) (lf 33539064504349) (lf 33539064504349)) (node (lf 139653010940110) (lf 990879888347234316) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178773) (lf 108864805060676) (lf 3178773) (lf 3178773))) (node (node (lf 18144022454295) (lf 1035941170838618140) (lf 18144022454295) (lf 18144022454295)) (node (lf 5973286983) (lf 9372081032898448162936) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 7674728318260832927758) (lf 909421) (lf 909421)) (lf 3457359))) (node (node (node (lf 1597587) (lf 125353251864604) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1080990361923141662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 1022418281220735008) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 990882088310046746) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017446539126980612) (lf 1026932871938015237) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 112162266251316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 15235334214) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 120957285761060) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 98959536406556) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216705583) (lf 8855446074954330406990) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 972854491232059404) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 118761215164496) (lf 3227941) (lf 3227941))) (node (node (lf 87046200935750735069642768) (lf 1026943867054456860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5302231115) (lf 124809469067276) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 990876590349172756) (lf 1859787) (lf 1859787)) (lf 3514795))) (node (node (node (lf 1171591) (lf 95666571690028) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 1080966172666970156) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966728) (lf 1022420480512458788) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007157) (lf 14899429402) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (node (lf 66524279119897) (lf 8855473082258443518004) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882121) (lf 2056414) (lf 66526426882121) (lf 66526426882121)) (node (lf 9335178535360133824700) (lf 11811668016) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893333) (lf 113254932512796) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 131956697071716) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 5903633721598635327502) (lf 130307497435301) (lf 130307497435301)) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 1144046255204073500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 15234875406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7969822183543728963604) (lf 7315497005) (lf 7315497005)) (lf 3375473))) (node (node (node (lf 1646727) (lf 927837189676056622) (lf 1646727) (lf 1646727)) (node (lf 1080961229026295952) (lf 1080989262411497516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832787605) (lf 1022431476434206768) (lf 14832787605) (lf 14832787605)) (node (lf 2007221) (lf 122056528609312) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 16912449541) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 666609717644263436) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 14765457464) (lf 3383707) (lf 3383707))) (node (node (lf 12483518602) (lf 1026922976333217820) (lf 12483518602) (lf 12483518602)) (node (lf 56630687948871) (lf 9150621013826612281444) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 738668411193950222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821)) (node (node (lf 2751782949) (lf 1080962874132037662) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 124804502716436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 5903651740395191353366) (lf 8523735087) (lf 8523735087)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 15301640222) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 1022425977399590938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124990160) (lf 122060555862038) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11476770955) (lf 1116991672560844852) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 136351119769646) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 16846143550) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 96768029491236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 1144039658604183652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 9371954907919625748556) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 90169349013516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 972885278631592004) (lf 3326229) (lf 3326229))) (node (node (lf 34636831121431) (lf 14362001436) (lf 34636831121431) (lf 34636831121431)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 114358739402766) (lf 811051) (lf 811051)) (lf 3424599))) (node (node (node (lf 172037) (lf 131950321729564) (lf 172037) (lf 172037)) (node (lf 26941189349415) (lf 810743593928343596) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573325) (lf 1022425977802244128) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 7969840201240773361690) (lf 2007251) (lf 2007251))) (node (node (lf 112159850864772) (lf 1117004866700378188) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416508055) (lf 8855364995867386429492) (lf 12416508055) (lf 12416508055)) (node (lf 135804653068439) (lf 13959454800) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 792724800862027814) (lf 2056379) (lf 2056379))) (node (node (lf 963853893275631750) (lf 117653515780124) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685090993) (lf 9298276019115222040654) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976446263456) (lf 936825695286984716) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260711) (lf 13959495760) (lf 3260711) (lf 3260711))) (node (node (lf 15100813457) (lf 1144037459110920220) (lf 15100813457) (lf 15100813457)) (node (lf 13893197963) (lf 1022398488803180558) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 6936696429023057936404) (lf 1663147) (lf 1663147)) (lf 3457381))) (node (node (node (lf 204807) (lf 113258623778860) (lf 204807) (lf 204807)) (node (lf 1071953480082833550) (lf 13690830892) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8855446076609906933904) (lf 1022431475628900388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389566565) (lf 96767761055776) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 1080981567239487574) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 9298239976024551850036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691792317210438467608) (lf 639588117061419020) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832141374) (lf 114361021104176) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805780629) (lf 136347495268380) (lf 10805780629) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 136354877866086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 999881590177972238) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309881)) (node (node (lf 1026919682161262724) (lf 98959536521246) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724033677) (lf 1022405086275698708) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 846758100785922068) (lf 16980484325) (lf 16980484325)) (lf 3482023))) (node (node (node (lf 1646725) (lf 1035923580733145134) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 1144040757645852716) (lf 12550840499) (lf 12550840499)) (node (lf 16443449541) (lf 124809469362224) (lf 16443449541) (lf 16443449541)) (node (lf 8121147479) (lf 990906277968871456) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 17046741118) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 5903651734897633214476) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 107764756545596) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 1144016568389681180) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768226848774) (lf 9298240002412830916708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642343) (lf 91268994875406) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 3288670245) (lf 12482723870) (lf 3288670245) (lf 3288670245)) (node (lf 100949364581849158054887438) (lf 1022405086409916438) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194319) (lf 6789122477532624715798) (lf 16175194319) (lf 16175194319)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 117656804573212) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 16912449566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 124809469181978) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124760752) (lf 6936696432321592819738) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 13624270987) (lf 918836587491065914) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447589) (lf 9372026949020989390894) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 2056254) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 101166076067876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516071190675) (lf 1117019159478976517) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570745373) (lf 8855473095452583051340) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401054597152) (lf 96766418878476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277079) (lf 13154189380) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870927) (lf 1144031961552699420) (lf 34636696870927) (lf 34636696870927)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 9530310670) (lf 1941731) (lf 1941731)) (lf 3277145))) (node (node (node (lf 1220741) (lf 138547391594524) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 12080021548) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353743) (lf 124809469231136) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 122056125956122) (lf 2023635) (lf 2023635))) (node (node (lf 81605370651179753903570950) (lf 13825515598) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16577257623) (lf 138550545711156) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 124809066119256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756220) (lf 11140579366) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825410071) (lf 126450682544156) (lf 3825410071) (lf 3825410071)) (node (lf 103366442483872) (lf 136353804124246) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 120955675148300) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 14496366680) (lf 3457325) (lf 3457325))) (node (node (lf 3422871587) (lf 1135032458745249820) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 1022407284896333838) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 999887088138846228) (lf 8389533805) (lf 8389533805)) (lf 3457383))) (node (node (node (lf 204817) (lf 125353251864620) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 1135020364117164076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 15235055652) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 7969840204539308245024) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288604689) (lf 1135024762768031830) (lf 3288604689) (lf 3288604689)) (node (lf 1515689) (lf 9372080995515052818484) (lf 1515689) (lf 1515689)) (node (lf 14564384969) (lf 5903624713299868942348) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678942) (lf 11812012080) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563942553) (lf 1135002771930857500) (lf 14563942553) (lf 14563942553)) (node (lf 11953940559313576148996) (lf 138554572243056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 84671925010446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955)) (node (node (lf 10847144904496058220550) (lf 136347495268382) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629957) (lf 1022418280415428628) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 9932619796) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 1384601) (lf 1135002772535476270) (lf 1384601) (lf 1384601)) (node (lf 1466531) (lf 1144050653250650156) (lf 1466531) (lf 1466531)) (node (lf 14832672917) (lf 124806918291512) (lf 14832672917) (lf 14832672917)) (node (lf 17114800375) (lf 122060555943968) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 9372026955618059157562) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553499295948) (lf 7969687071156861091852) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195149) (lf 14765490236) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025421) (lf 1026932871938015260) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 9372081021903331885156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 828740403741523982) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 7046832169) (lf 13690830878) (lf 7046832169) (lf 7046832169)) (node (lf 122609573945543) (lf 1022425977131155478) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 87970996813846) (lf 16040911023) (lf 16040911023)) (lf 3441023))))) (node (node (node (node (node (lf 286727) (lf 126452897726469) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 1008919572671741982) (lf 11879653541) (lf 11879653541)) (node (lf 122609439694991) (lf 124804636934166) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129454063665) (lf 103364159832086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 963869285229969460) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 7600977388355065577518) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691476) (lf 15235219512) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114783959) (lf 747687705076613156) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 1035953267681312868) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 9371873843126332932172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621446862) (lf 6936696424625011425292) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244303) (lf 1802302) (lf 3244303) (lf 3244303))) (node (node (lf 10478020867438799962132) (lf 13825064988) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1646665) (lf 9372081023002843512934) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 122055320649742) (lf 66528037642281) (lf 66528037642281)) (lf 3359055))) (node (node (node (lf 1335435) (lf 123154228576284) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1035953265466703902) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 1022407286104293408) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 999887088541499418) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 1135009369605242938) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 9297996781644673400884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1022435875957178438) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708208312) (lf 936838889426518052) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1237015) (lf 1144052852743716988) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 136353267253326) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179297) (lf 999902480764993548) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 14899789894) (lf 3211553) (lf 3211553))) (node (node (lf 53328528793629) (lf 16643981340) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564335817) (lf 1022431474018287628) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 6493947549655459119124) (lf 2056431) (lf 2056431)) (lf 3408225))) (node (node (node (lf 188423) (lf 1105950) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 918836583665713196) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 1022408385884373028) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 122060555894810) (lf 1859763) (lf 1859763))) (node (node (lf 7600842263877932630150) (lf 1117005966212005966) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252279607446) (lf 8855464075059188760628) (lf 135252279607446) (lf 135252279607446)) (node (lf 53332287348809) (lf 15235530856) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054703804) (lf 101166881374256) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825475609) (lf 98959536521244) (lf 3825475609) (lf 3825475609)) (node (lf 103366442483872) (lf 136354475212896) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 666610817155891214) (lf 57731139018789) (lf 57731139018789)) (lf 3244337)) (node (node (lf 55528357437477) (lf 1144040757645852700) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124496039062568972) (lf 1022431474152505358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 7674638249566820237332) (lf 7315693613) (lf 7315693613)) (lf 3441003))) (node (node (node (lf 1187975) (lf 139646903238700) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 17046683692) (lf 16174686383) (lf 16174686383)) (node (lf 14564352197) (lf 1022418282294476848) (lf 14564352197) (lf 14564352197)) (node (lf 16980549813) (lf 936836688792502304) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 15436128358) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 113262180548666) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 7674512144379207122956) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 114361557975096) (lf 3195139) (lf 3195139))) (node (node (lf 102264984453258) (lf 1135006070465789980) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412634141899923931268) (lf 8486529217773582450784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 999887087736193038) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277119)) (node (node (lf 15503581351) (lf 837768490630152222) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 1022435872601735188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 14765162516) (lf 8523735143) (lf 8523735143)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 8925839388) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 1135020364117164062) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297862) (lf 1022418280818081818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 108861718052886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 1026919677798285319) (lf 1812062219) (lf 1812062219)) (node (lf 64324987297813) (lf 8265069182209072152622) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 16845865020) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 7674638258362913259556) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 1117018060839911524) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 136353133035596) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621446862) (lf 999887087601975308) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195157) (lf 7969930296323065118788) (lf 3195157) (lf 3195157))) (node (node (lf 18144022454287) (lf 1080977167783411740) (lf 18144022454287) (lf 18144022454287)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 107761669537806) (lf 892971) (lf 892971)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 125351036682247) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 1117019159478976542) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 1022420480244023328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023669) (lf 90170288537626) (lf 2023669) (lf 2023669))) (node (node (lf 79174300680324) (lf 1026932874152804428) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424645268) (lf 8265060178308352278580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1022435876628267088) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 14765293604) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044749778950) (lf 102258473943068) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823216705567) (lf 9371954909019137376334) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890896033) (lf 9395748876) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326245) (lf 122060556337232) (lf 3326245) (lf 3326245))) (node (node (lf 10625756950164884619280) (lf 1035951066443415580) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893214411) (lf 124803965845516) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 693635713455046676) (lf 1859755) (lf 1859755)) (lf 3375461))) (node (node (node (lf 1237127) (lf 98964972404780) (lf 1237127) (lf 1237127)) (node (lf 792729753094504590) (lf 1116994970222805036) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8265082710607389065360) (lf 124805576114212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389599349) (lf 10335617050) (lf 8389599349) (lf 8389599349))) (node (node (lf 1140973581) (lf 1026938371710943318) (lf 1140973581) (lf 1140973581)) (node (lf 1405154423310975000) (lf 9150620987438333214772) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526426882073) (lf 1859688) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 7674728336952530599984) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 360476) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 138553766936676) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 6936651389728249266190) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473717)) (node (node (lf 810740302977712260) (lf 1135043453861691420) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849485) (lf 16845488142) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 101165002326036) (lf 16175177957) (lf 16175177957)) (lf 3408241))) (node (node (node (lf 1187973) (lf 963865986695086126) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 1144039658134208556) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 936845487771353136) (lf 14832836805) (lf 14832836805)) (node (lf 2023543) (lf 10737926176) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 16912523388) (lf 14026940557) (lf 14026940557)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 81373255860236) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 14899675192) (lf 3178761) (lf 3178761))) (node (node (lf 102264984453258) (lf 1080966172666970140) (lf 102264984453258) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 9298194966416557129828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 90169483231246) (lf 62129454243941) (lf 62129454243941)) (lf 3195205)) (node (node (lf 3288670247) (lf 1116991671687872542) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 15234924564) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 693636810148102166) (lf 7449731119) (lf 7449731119)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 102263507337244) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 15435874334) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1022431474957811738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507124990128) (lf 14765178902) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13624254603) (lf 1116991671687872519) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995749) (lf 138550143057966) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788950) (lf 15234564158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164312) (lf 7674674287159932289060) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182728842672787832836) (lf 1144039658738401380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661785629) (lf 8486529206778466173004) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769360) (lf 7674638245168773726220) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162391) (lf 118760409858116) (lf 3162391) (lf 3162391))) (node (node (lf 34636831121423) (lf 1008923970718318620) (lf 34636831121423) (lf 34636831121423)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 118756785979406) (lf 614443) (lf 614443)) (lf 3178841))) (node (node (node (lf 303109) (lf 136348368306204) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 11677319212) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595533) (lf 1022431475360464928) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 990895282449776666) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 16577405095) (lf 9298086853637220974644) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 15235416144) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 96768163708966) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 245788) (lf 1253401) (lf 1253401)) (node (lf 12685090977) (lf 125358687682646) (lf 12685090977) (lf 12685090977)) (node (lf 1013430876934635680) (lf 114358605185036) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 122060556402776) (lf 3309863) (lf 3309863))) (node (node (lf 123156108083344) (lf 1035953265466703900) (lf 123156108083344) (lf 123156108083344)) (node (lf 927853687049044106) (lf 1022399588314824718) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444023323630321834) (lf 7674566191972782178324) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359079))) (node (node (node (lf 335879) (lf 117656670355500) (lf 335879) (lf 335879)) (node (lf 1071952929991475342) (lf 1117004865827602476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8855446076609772716176) (lf 1022435873675477028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566517) (lf 7969822190140798730272) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 1080981567373705302) (lf 2214731789) (lf 2214731789)) (node (lf 1515701) (lf 9372026952319524274228) (lf 1515701) (lf 1515701)) (node (lf 12691900403601495359512) (lf 7674485122781442850828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1720444884832075838) (lf 118759067680816) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12416393365) (lf 138546786959388) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 138553901154406) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 82472901722126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326265)) (node (node (lf 1026919682362613892) (lf 102258474057758) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130306960662733) (lf 1022407285298987028) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676941) (lf 103364025614356) (lf 15906676941) (lf 15906676941)) (lf 3424627))) (node (node (node (lf 1253521) (lf 1080959575597105157) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 1135039055815114796) (lf 12148170915) (lf 12148170915)) (node (lf 14564237461) (lf 124806381764656) (lf 14564237461) (lf 14564237461)) (node (lf 8523800679) (lf 936836690403262496) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 17046683655) (lf 1204243) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 139650460008506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980386013) (lf 6493947545257412608012) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 108864268189756) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477275) (lf 927853678659469340) (lf 33537319477275) (lf 33537319477275)) (node (lf 127008023060679) (lf 9372026978707803340900) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 7674638246268285353998) (lf 62129454243913) (lf 62129454243913)) (lf 3211591)) (node (node (lf 3825541157) (lf 1080966172666970142) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 1022407285433204758) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194287) (lf 720658407912374294) (lf 16175194287) (lf 16175194287)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 229381) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 17046683678) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 138003608715290) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506990543024) (lf 720660606935629850) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 11476885643) (lf 12483338298) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447573) (lf 9298276001523035996206) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1022431477776384068) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708437720) (lf 103365099356196) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10268876947) (lf 1117019160351539302) (lf 10268876947) (lf 10268876947)) (node (lf 11658617006051033448476) (lf 9150621000632472748108) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123710025212121) (lf 7674674273965792755724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 114362497499206) (lf 3293463) (lf 3293463))) (node (node (lf 34636696838159) (lf 15033171996) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027399367) (lf 1022418279878557708) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 5903633724897170210836) (lf 2056429) (lf 2056429)) (lf 3293529))) (node (node (node (lf 1351813) (lf 139646903238684) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 1008905279020367916) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573265) (lf 138003608764448) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023603) (lf 10335272986) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 1026933971449659397) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101167016493206) (lf 139650057355316) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076770979996205891734) (lf 15235481688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690684) (lf 114360350015526) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972893719) (lf 131948911771676) (lf 5972893719) (lf 5972893719)) (node (lf 12617973936) (lf 138552827412566) (lf 12617973936) (lf 12617973936)) (node (lf 1892579) (lf 14765096972) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 1818844) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 1144039658134208540) (lf 11208532131) (lf 11208532131)) (node (lf 59928551661581) (lf 1022408384407977998) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 720657311219318804) (lf 7584194637) (lf 7584194637)) (lf 3309929))) (node (node (node (lf 335889) (lf 126452763508780) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 15301640236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1022425978204897318) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 990895282852429856) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 15033475168) (lf 5436088337) (lf 5436088337)) (node (lf 1515673) (lf 7600977394952135344186) (lf 1515673) (lf 1515673)) (node (lf 16711885015) (lf 6051198665889813790732) (lf 16711885015) (lf 16711885015)) (node (lf 140204511772910) (lf 103366441533496) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14564139161) (lf 837768490630152220) (lf 14564139161) (lf 14564139161)) (node (lf 13758931139) (lf 139654083887216) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 6493974567954688507918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723)) (node (node (lf 10847144907794660253702) (lf 138546786959390) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793800333) (lf 1022420479438716948) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047)) (lf 3408249))) (node (node (node (lf 1646745) (lf 1144009971790233646) (lf 1646745) (lf 1646745)) (node (lf 1466515) (lf 1144052852273938476) (lf 1466515) (lf 1466515)) (node (lf 16443482261) (lf 1022425979412856888) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 120957017325600) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1080987064797626464) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450858) (lf 9298276008120105762874) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025162959) (lf 990876589812301836) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244301) (lf 14899707964) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 1080976068271767580) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 9298240003512342544486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 101164599672846) (lf 62129454227529) (lf 62129454227529)) (lf 3342663)) (node (node (lf 7046897705) (lf 1008918473160097822) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 90170020102166) (lf 17114718415) (lf 17114718415)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p29631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a41644de59bca05fc69d508b9c4a37e40cc8d64a113007c0108168a10f17d421b861aa10b197c275869ea10717d4220861aa0f3084480ec32d20f1147628e87eba03a1faa83cc5ed0fef1aac3fb4759807a010483c46ed8dda1d62840c74d05220b2c350507f8caa170c35dc6ab0d75417e29f905ea0fb341c6d4474f8e9e1cf63ea873ca0f73a7c6eb828b1dbd41e62738484a0ef00ec020844507d941d60bc8c0c8d7b1aac35e4f5784223d5a839cdc102f2344282fc67f20bd41c67de81d904b20902837cdc11a2205e47154fbd8be2185a70ec1c91d291fde35d8fbd0fed1e363ea878c9a0f33e468381791c3933e60b9817f19f141b63d987e30e7541663309058a0d716ac30d5059807a00fc139905883db07b463150698bea10f430a50678be61b7a832c2e10581418e1708344a0c3197c3dd505f8be215a282ec5f704ce185a3ddc2e10d061a823c5c7bb0fc61e2a82dc27b05811ed63ea87b4a0b30b8415550578bce1572379c7db0de6019282ac7b30fc61fba3cdc42f0f221f6c3cd84d8a0a7054404150518f2e1c5e3f28716a073056c81c503fa07e1c6a827c7990e1f1f9c3874a4b861e292a826ca4520970c3c52950498e5206c27d6c0f902551bf60d58fad0df913c627890478896020a822c04f00a20b223ebc7e30fae18b2821c7db0f35410639287038fca1c0a81fc7db0e5140f63f386fca077057481cc0f1010540de318863905c21a8281ac0f3010513b627686a291fb23ec47e8082a067136437ac0650dea1e72818c79b0fb61e42396c7db0e59245e48a8917010540be074808282db057c041416b82da00940b5502d84d609a4041448d85920b040838151026912162428635091940ae0d3851a9f0b1acc7c250298d661a142fc86de9f7f1ac47df50278b46167c2cd9009a0121b7a3cac7e30f29409678d85471d61408e07a80828ec71dac3b147bd8faa1ef2810c59f0b361a2436f47f78fee1d64369c6ad0da618a4178501f9f021fa280ec7ed0f4d1e1e3fc87869f7714ec7dd501b8cee179c368501981ce031280bc2151fc140561b6855c8d8f1744363501389660b22808c27b1f811cae395900f8dea01923a9c7db0ea5403605c8d9a8f3f1e7c3aac7a30ea93fee26d8ffa8ddb1bb439c500b8ba61852804c63f05fd401e2f086d08d9313dc36450058bee186a364c3230d911f263e485988d931ad433286c88dbb1a1c36e500386da3c9a374c6e90fd5400620f860e86071ad410a83029fff08542db4ffd86ca0f8a7fdc45b09793fe631b8649090d1b5e35686d69fef01ec03f81b68f570dec7d1445388a61e1a375c6eb0f553d4e35a8f529feb041c0b44ff38cca121a260c5ab09813d3635a8f4c9f9b172c7e64f4788ba117c01744c18d6a3d1a25dc4c10c7a12ea1d9c3b5076600ba7f8c6ad0cee179c36945618a7615822b6c53f0bf60dec345856c9fd317447f44fef8a7e150c0f44fe98d6a0c8c7f44fed83660b7c1a047c38dda1f0c2cc4feb8b321fa43fc87c29fd3199436343078d6a0c1a7f3c02d02d13f967e187fc9fc715042a1802e9fc31ad413d83069fbf19e436847858faa1e127eec5c1083e0eb405383c49fb7182c7ecc7eb0fda1f3a7ebcf4b0f993f562f08fd38d5a1b4a7e8c53d0cc617542a84fcf9cde37740bf8d2e9f9b1afc7e4c7e90dda3f227e5c21504a53f263fb86d09f8f3ef43fb4fc584f60c8c7e04fc38fc61eea7ddc36d0ac11b6636c8fbb04813f062d585a705fd165e2c785970c1e08dc1fb46d18d5a1b427dfc4f70cca1b127dec7f90fd11d063ea87409f771d043ea87fe9f73032c064802500ee04d27dbc6831f6b0b8435246f58f961bd27d9c27f0c96042c1614fb1869a0dfa157c03f040206fc0e942a5854a18dc1574faf8e1e3eb63f387269f57035c0d54105820a040c3254fa98d1e04d27d3c27305853e9601e827304fe04927d1c68d1e910ffe1cf83ff08a13e8624d84a10c953e7e01e815701053e760df81d09f3719b41544f99873a0e7c1f14f978bf60ebc2db4f9580a208140414f93820204920e5c1fb059d0006005800103ee072a7c8c10102ae0492255c4b10956192a7c7c39f07fa11527c6ce850c0e39e27c5c53f0d661a1432540af807602ba7c4c33b1d991dd63f287749f0f1acc33e8f858c021b7a175c6b10baa198c36342e985d20bac0414f838d5a0cbc7b98f5d0db10f1e7ac8597078d3e063fc87589eff3db428b44538ff21e92226c44d00f6114a7bec41d0a353d662e68f589ef71ab419685ed04221b5c7ae82f49ea319947a8454b8a7219642e3854a9ea309ec35a83231ea21b1a7bcc2750559153e29e854e9eef1c6c3ed87069eeb1a3c3254f738d5a0cbc0b28311041e0bd27b8c2e705513dbe13d864a9edb3d2c3d24f6b84ea0bfa7b4c6b10d913d9e29e83650aad3d9632b85cb06321aea7b1c6b504f60bfa7b0c6ad1ec13d6e3568f5a9ec31b5436b86210b1a1aea7afc6ad02ca3d6e7ad86ed0fd21af431086250daa0bcc7aec7fb0eb71fb43ad4f5b8d5a1d643fb82f30c521b527acc0a7045d3d5e13882f09eab1ac43634f5384f6085417f4f518b460bfa2a5c1c90a953d3e20e85168f1f1c0c3f2878e9e9b09ec18047c58b321fec3f687c48dc71acc3714f4b8ff21fda7a4c53f0bfa079c2b6435186a20e127a3c6890dc93d161d6836d07e5) (ReplayFast.packedGroup 6 0x9ec32686570c9e19545698b7305ae0c8429e82a908da192a8aec6bd0d720c242e582ff0b5e086410d8ab510c23d1c334864a9f6b197c7da4ab58b86172c5364ab19562107455a515b84ea42ac7b551598dd21aea8abc2f90c9545561d985b6a2a71ae47e386d4a2a30c745305117875e17ec88b466b8cd6153a8a7c67d0dc14536048802ea297180437251498b961ae28a3c6810cc143e632b90f88cc3198417386a29eaf17bc7ab5145842a44528a1c31b0cae1af28a0c0b90bde090a395c72b035544fe32790c69ee319847b8513da18a2d3257dc0eb07cd2b5689e8ad5061a2bea89ec31b062a2a9289dc3af0a1144e603c807d036d3f0631786371f821b7a89bc601042a1f8253bd13706360c5c53b513795aa0c74520513580f60d9a899c487090a19a41b3513188b6121a791c4951e4544be03b8456a25b09d4154512b8c0616da894c32f0fb5449e13a864aa24b1fac28c51238dd21ae2890c5c30caa1ae2065c09b0195447e10c911d84363d1a88dc095015d44661b484b8a22f0dec20747a78f4e146288ac3211ed5444e34285f90dc944467ae86d48f4f1e9c3d286e91e961ae42c686d0a21f0da42b3510d9f8e1aea885c1c3039d44262ed85b6a20f0d341be5065a18e107483287f2a20b17e434283a10acd440e2fc86850acd440622d8482a1ff063470650fd9cf239cc1f88d68a1f7041c7d450f986361aea87bc1a71d0543d61ac90f38ed20192878c5d50cc61b123eec77b0fb943be16582a6a1a3175486850ed8132030a275c65f09d61a8a875c6e90fbd43a6016837e8e971d2c37850e783e61bca872c1570249438e10a82fea1c3026406550df820a049286ece851cf61a5472d50db8de21d2c13050d99e8a3d0a86bc12d21ab1c5c37350d38cd2153a868c6630a9d3ff621a83af0bae13d47fe50cf8bae3ff2866c0990189432e13282630105432630086e2a18f172435c50c58bae19a41b2854e8fb310743ec50c386460baa860c5d51f7d42fe07480c8a16717647aa46dd8bfe1b72852c5d909f61b12846c0f3036d420624f84f2a0cb1bac28b50578bfe140c37250399ad206546ab5015840e075a804c0e501053f3626486969f73064c7414fad8bfe1b927afc0e701913d5e10687be882316a42084f459dde1a5479d4cf9869a0e023fcc6592101165e2f785968db31ab436c47ed809a42ca3f3c27f21191f963558fcc89e31124278448da08a12323f1c67b20291f8635990088fb70c547af47d98bd23d123eac3cb21491f4e0c08cf88f971abc7ab47c9808e3eb23e3c53b20ad1f0610590388f6f09ec83247b1809e3ee217ac6af05e9045601a81148abb14ec2ae41cd806e07321adc03906b50d6601c835886bb00e41ae40ad806602b2054c033015102ae01980aa825b011c096412b808e04aa097c047025d04a60238128823300d408c40bb808a02ea05fc045017d02f602280bc83bb01240ee41db8092076a08dc0350235077e02481de822f00d408b437180960dc21b9c04b06e50dbe025836e86eb012c1ba46d58d5a1b522afc53b0abd1e0e3f687828f5b1fb43d8477b8ff21eda3b8c7cb0ee11cd63e587348e031f2c38047498f961d22384c7cb0e111de63e5877a8e671f6c399471b8fb61c6a388c7db0e211dae3ed87788e7f1dac39f47238f5a1c8a3dfc7d50f911ece3ea87d28f471f8c3f047738fc61eca3b4c7690ee51e863b487c08f271da43d0477f8ed21e4a3b7c7690efd1d963d187be8e971e8c3a547378f461cda00ac7e700291cc63f3876e8df31f9c3b246f78fca1cc2316c7d90c5916663e3859880cb1be403246f18dee0192377c6f100c91b9e3778064802b1b9c00a42f18d5e0bc2179c6af05e50bde35782f68d731aac35c46bf8d561afa2a4c5390a91427e026909ea0cf1acc8335019809a4062847c437211d421e2e99086a0ef174c83b46c78d621b1a36ec6b30db93ea60278fa8a17b03b40574fb180a63ec285dc5eb1fbd3dae35a8f6a9f3b08047ce4f91807a3e427c9c03d1f2542e604980ae83d301440f4438180a60e021c2c05307090dfe029837e86fb014c1be438380a60e0a1a8c05306a11b8635986e08dbf1acc36f46e58d661b920e8c03f03a102ce01d80b286ab15041aa4125807a0492063c04d018d032e02680ca826b013c09a40c9809a0322061c04d0185031602680c4816300ec05840b5807602d22a8c53d0aa1155629e85548ad714fc2b545698a7e15a22b3c53f0acd073e01f81ce83af00fc0eb41d3807e074a0eac03f03a90d9e020836685ff1ad417f43018d6a0c02182c6b506093d963558f648aa714f42a945578a7a155a366c6b10d991b2e35886ca8d8b1ac436250a3809a428a84dc6ab21353fbe0288feea16f08941108d14a16b02e41b68d90a167030c04d809d813a16da858cd9d031e393a857cedd1dae1a547634ded870215041a9864a99e333c46cf81791bd942b63258111214d42ae2d7821b0432192c230c46108c600ba854ce651df2145477d50a78b5e16b40518fe2a14b0fe4290844ea14703a41fd909ea14318cc31d869ea13f0274062509d8b8e0724115509b8d5a2d92276c65f09d942666c5823b1d79425e71881751a3942566e781731c65424e340865f09be1a8a354c45b09111a9e353862f0d5142460b9817f19fd423e2fa83af08294236822802b020e)) (q (ReplayFast.packedGroup 6 0x5440a98d7f1b2e1a546ce43538cda0a1400280551f66048c1a98d490f321c3c08c4fb38cda01246ba8bcf179a0af415a8fb302694a2e1908f4c86a7015402c814f02a635a46cb835309b14a2634a854712214a1e3b8879c896f0a2c2a3888e895f12bc25b864aa38b12bc25b91c486a701246ba804b1b222f3c5e685151b2a366c1cf83fd238212cc1c183530aca4712942cfa923894a0e0a681511a920a2c6bf5281837e073a852c665214949fe13d868d058549f6140821905fd2a1e2148421150d49ee0ac8f92a4f319f436f527781da03d41f34afb81e62bea93ac0eb07d149ce07290eca4e3184c30885b6a4df1874936c33b0d4d49ae17486a6a4d3116c8ce514789be451a933c48907be121a813c325204d45f622d917ca4cb443436852638cca1b12930c6650d8d187e816861d8c3e166c30e525f8ba6111430a47e38a761f8a92ec5f32301496e0a78134a4b319d426492578d7243ac34b52558d123dba929c6870dc149462ae869706d2131425c524f8bfe1b8a3bdc77b0fd149363f887b30c11492e1bd868b097141263799048a4931a0c7b752478afa1a5a922c6651ea93e5e29f8f969edf1ad47b752438d7a49063f48f4b20353d9e3348f66a47f07a416046cb89f61b2a3eec6970fba157291ec69924771e8c3e852398ba23efa91bc5f10c2918b60e4862d0f6a152291ac36d21761ffc3c683f2a46717fc36f52318d661a2415c522f864e3da2916c5e10b7e10a4304522b841e0bc28ffc5e10ce215f48ff52298cca3da28ffd2131fa5447632491ff223a0c12877c7ff0ffa1ed43d185490d32071487752278c7e0a9a912c5bd0d7d487e90f87fe8f5b1eb43e751ada35a1ff2910c57d0a92488434c522388b613ca910c7ad0fbd487e3d9860aa43b18f4352521b8b7a1ae290cc657061e1aea90bcfd70da148562148516a2b71ad48ad52139fae1822908c44d08ae03a420c520f8d360ad42b4520d82160424325520b8122038c0575209802200241f880bd06de481e3b7870aa40b0534092866d1f523e9432552038bfa0942900c0f902310fb62cd85a907cd0f961f685a107c90f3e1f083cf0b6d47fe1408219060947f606b8033008e03e4377870f23f147ee2d185b507d147e60bf8116a3ef03ec0b98116a3eb14ac30d51f38ede1c8220bc34b06b110462088416a3e3145479d51ef80fa13ca8f6c0f508ad47ae03b84f2a3d30f6422b51e781de11528f2c129001e076a8f1c62f0c7a121a8f0c59b0b520fa28efc7690e2947760ae84f2a3b7181c7a151d98dee076a8ebc08100f211521adc56f06b53f6e2de8fdaa3ab0e3c37951d38d121b828e8c68d0bfa079c2b446cd8cce1b328e7c3cd07b616da163c1f7006e011c09e900e857f0b1c31f82bea39b13cc32f867f0c95119e23384750c95472e086864aa39317ec3468568a38f03e408b42b984e6192a14dc29b02490ace15c82b30c95471615d864aa38703ec0bc8116a3830ff4259837ca37f024c05851bd813e05a2382c087017a02ac81e8704822b04548ae812aa37709fc01751b9810e02fa8d3d1a70e0d46de04880e301891b4e7a58f810da518ae313862b236b3f4c8d9cf5d05e146c607780b09fb73f6c35c5151876645428d7c193027646a407e87070e3604aa8d6c7a30d3146ae3368f47091118a631482f0a353023c05e51a78e3604a23b2c3971965162e37887650b15469623084bc99f30e7467c51a38f461ff28d0cbed051a316a24cc3690931467e2e586bea33b1ad413d8f74a30f3f1c35f5009a012094a8c2c0eb016945b607280c8a2bb1c3c38c51518bf616da7e2c09302d11ee604c81688f6f038c05a41898f6e13dc3db81891f891ede0c48b5f04f61ee428f852322da1fa47a587b7167619e48bb8a93042a3f8480d8b53091b1a340f3848c9ac317b47e947b789fe1a3c59285eb1ac22a4c80d86d116a619c40f387b69ac317ac19886d68f6f1edc5ad47b996ba06245af850b0a1a45748af87e916b63d2c338901b0daa2d4c198919c8cf706646b041899f82062429185010a062c945ae916f0cf62ae43dc8a6120571ba47b24fbb84f60b0a154c1f9201d06268c2845b16ba26948a88b45034e13f4344827b0d6a45fc8c082a902c6166c2d485a50fe6192c39186eb205611ec0c4841b230d19ee59d827b0d1245fc8c09029091a17745a981d90cf63eea8cec37b1f462a4a8cdc2151f0a18fc183516d96ba45b47da8b5b2333193c35e42a98d6a1a1c5ae89a522be0aa48a886bca2ff09ec8bf9180a32f1c043895193a01e464a8cac6710da9464e3ce84d6a323079c164518f8b921afa8c6c1070269462e3f381e9004e05a28c4c20d2281461e05283e6a30b14248c1c5ff23031a2436f517f8b560c1a8a9c67122a545f6336864a8db317b436c517b8646168c7b151678bf61a2c8bd4fc58a1a142c191827b1f8a0c0417f90e304361a3c8b3816905ba1f9c8bdc37b0acd45e60e486590a9145de19886d4a2e30cc48b8517585ae45ce1398f9aa2e317b436b516f85ae0c841a0516d86120d0416b8a7712a63d944b24fb58d063ed28aec27b0d1e411435a915f055245728b5c2d70681409e3338f549f830c8c7e090271ea945a63448f848faf19cc3eb516785860d0419f813122cb03c40db51638cce0c9c7aa516184fa07a28afc2e121252dce2c786ba8553) (ReplayFast.packedGroup 6 0x4dae3898118a6d3028404f85b6a6cf03cc22b536584ee00ba9b1c49f0a114d862fa83af26bf174c2db5035829e40d29aec68720cd449e35a9126a6b7091c9acc0e70fd94d5e1d683c0a5d33f64307521d8c6a48728f5c39f06fd469e97480fd234d095603d91ea849f09542d5824ea6ab200c36b53538c02085412983390fc14d4613a83211ee14d3e34784bea68309ec9a0534d81ca43329a5c2d71f4d4d2624a8ef6a68710849a153478c6e0b0a9a2c0eb21714d0e05c8d94a6830b84161533f8c9e499299ece191bd22b2607c8ac8a38f04e48e3533b896604d28e5c10f23954ce604393389ecf175c7b3532f847e4cba99cc0cf01554cde0dd81daa5d7023c9755283a5062d4a99ac04b20914cce1cf840106f94cc620591b6a09f045c82784d6a55b03bc956532f8ab6077a996c173031a06b28e6c3a102ba127c29391cd07010b5614582d4a59b0a2c966532b80964aba8d5c0250042006401591aaa65304b4993d1f306e54c961428118a647057496f5321a07e06ba98fc17926294c761ef80b0a63703ac058531981d602ba98bc0db077a02aa98ac08901554c4e1c5836ea62304f40ff812905a64b1e3aa871e959304e49638ac8a61f168420c530d810e033c05e530ba41a04d2984c3a106f94c1e234847905654c161d3853109e5475602591d4a60700640108082a603005c00f8082a5ff011c0c6872aa5fb0d3c1b352fb801202aa97cc04b069643d297bc29f21c947de0a091f6a5eb0a7c7c852f3812a025c2db52f189464b82002c03503621c9c394870f0de6001408b52ef847e02ea940c20125014bb639481aaa5d70fc405e52e9833246a2957c035255d4b9e01a8145072e4aba972c087077a02b2971c4f724514b860a9918ca5bf00ec0758082a5bb0e241a5836f06b21cc43bb52db8c9e1aea36ec5050db94b662e79068848f091c12685b68463125409542298452163c11852d78a4606da96ac153094604d2969c6f1059f1d5416747378e6e0772154c037027e011c1cd82a8a5a3051408b904f09a9042e256810b02694b3e203909ea59b07dc16752cb88164332964c45b09be197c24452c7a2ba045a962c779201e000c1b752c388aa113c2e983eaa583026c12380c6a57f06b47d78116a57b0e742059106a57709240f48027018d336e01c8393201d24be04780ba8fa71f4c66d817719c524ae4a2892f065a24aa5d0cba1030605dc5ca52b9892a301a168c14705a14ade04c8fe2a35f03448d752b59832145460b52b381a22f1a650c6450c660d5c2444c9f82722b2607c8128958f15bc58f4ac58a7a14fc5628ac90aea2b1a623cc9f19420e4465941ed988e07b462d52b1829205045f352afa01e1c4c08b528981c602440614c11a51206aa5d0cc1102ea2e82569c0e101a62f1a567cad3159d4ab61ec80b0988f07e40f98c4698a300e401b8c50993f0e641ca8c9e97bf2f7c0c0817717a52f7e5ef8173182126ce06b80df174d26b64d689b2a557007c03380b0a5530a842b252a79966145465e4bbf809201145df52a58122031a951c6331ea9363e1d08d8ea54332c428a8cbaa53f2f9c28a8be4a53b30dc0b98c16a5372f8c24a8bd0a5331e141e25297912e333a94ac23b179547fe2dd91fe912f14f429f8896a0a314bc36247618e461d824dcc12b20a2135244bc89713724a4e2ba857d136d2b4e2b78ad2a523033c807528f9f2601a425b4fb3829a3eca946c70301754a2639287170251159629e85430ac926b629e853f135e15c44d652838ae215d45b4474d9f021d32619c5471865483e09d812aa3d3012c0238bfca38b02c401281249bdb18ec322853f0a8212fc25e83fd06fd27066678cbf0d2a321a4dcc53d0a7e27042b889b89b2f10148db4d8f8a7e150424f8380815340f40544c1b902620540414c05997e32dc28a8c4297d30f445d5c3a306cd12de01e84b6939318ec32382c2912f14f429f888f937627242b789c285e71fec3ad82f28f3f30ec5d5817f02ea2fa493d8c1a8eaf03bc8f4474b8e96097a37ac6f70dcd159610481d28ac732a465d84951809151610181e8896f04040498fe2895f2ec40bf8bee890303d422a43538bc219c47e94055808e01546ab42bb8dea13520f1c2d30f3e135a02cc59b0b46094a02bc7790f39015602580491b2235d425785630aca120402a869f241e1a8202acbcd179e01246ba804b1b2212bc2b2848106a612dc02a8d970576078c23392810aa9015625b8545009235d415a8d7f095e36742ac805500b2015c34a85890f421d5c16944b786a601246ba82b51afe2f345e7804b1b2212bc2b28481241a36741578d6f096e365c34a889725060a2c0928d48896f01246ba8353055e35bc5e68bcf0096364425785650902367415d864b08ce11a425b4481809636440248d75095e36742b28353179e2f3431b8669056a0abc6bf8d6f0902365c2338479096f363c25b8d48895f0d4c0248d75009636440278bcf179a0af415d82b51afe223c25384af1b2e19a41578d6f09023672447cd7f009235d40258d9119f2363c6f68669055e35bc6ce84810a8e365c4478479238937b60258d9119f235fc0248d75179e37b404083a109d6365c9408d9d1b1e35bc2aa9288890319a432f92890d2a363c44b8481238b0a2c6a44fb381fe04921a9c0491aea012c6c88bcf179a19b48e283531f66))) (q (q (ReplayFast.packedGroup 6 0x15f4923923b28f551f603b8450a8f7178c2108608a8f317548b1547786ae4342a3ac2e31f3d045607c8114a8e7084417850018b7e40029f2c5e308424f92a38c34d06cd51be38891c6a8db17d4209546b8842183aa34c4290b7e183aa33c5e10c111cae06b872aa8cb16fc52c497d8b92170c4be51558bea45524dcc13f1371516e3368483090e0d84a2d5463890e122c27283668e6b172439a54618b520faa923c651248d517e2f38b52955710a455554498ca25122a2ec3a50915516e09180829483516c520830d12a5516e185831112c9516626485168fc715d43f1524b88b6136c92554578bea174c21b8614a8ab174482e545382fa3442a28c4450c39513e5a991671649462612e9188a89b02e46c3544b862e083412e93d8a89315f49d354478b3647841f583a308a951161058f9ea88701dc1365441844634faa1fc15b036d50a63438f8486a750a41a9543d8056059a887c3ad221e0fca886c3192219409e1089424864b0c947b585a3204d50ee357820f27a70eb49e954398ce2401aa1bc5e11fbd4c6e1339086a0db16ec12e917920da42723a6c09326350bce2f582f2852709c410781c905ee1d341495435865e48aa802c26720091d860b28f730ec2062aa19c2710ce246d619685ed042246d2888c32f22223dcaa18d36902cd0bce0b2832f05e63f4aa17c5b504a518b633886ad0a7215f4316542d85ee1ebe7c087aea85709cc16b82c0a8531fec3ad922aa84f1c940d754258bde0eb43e154238d12508636f86e10bfe1422a0fc5cb283b17b4996502ba0561feaa0dc5eb0da150662b891788ac3179c2b0501d8626083c2e5901ca82f3d4c93e81e8a82b1a24a09c321269644547a6810723792d9e2be8b668d7b0c3c35e54118b761efa95dc2032575503e07280c4a81b03c4559c20304d92abe5598aaea37709f48dd4ac19df63c0434a8ede95672b0420f8ab2a8171a1c3255409807e00f415653a3829a4e8aa03c21b1fc150167a58352a7eb10dc9fa93fca80708040f445958bc216f488645918b2a164235ec6bd0f953ffe2fb8ffea8033a046f3817f1a7d4ffe17d85b6a11f10dc84753fd8ba610dc9ee4e6b9b0a38240c98e6a99eb10dc1d783e694e3061467a4a2d8ae228b2536ca6d0ae229c29fdc7b30f5139a6020803f0aad376e07287ec9a5b34b4734817f1bb54fe6099846302211f5e29d87d6a7ef190c3229360a1571a3c85553f5a416104a9f9d2f301654e3e0b289aaa3b343245494735875a1efa0edc1db0e6a1c720dec1bd23b24e3a9e7c5df279d4fc60df81e88abf177c2ba86730abd4fbe2ba86730d314fb62eb8552898309ec2605357883e4d5a9f5c6730ab94fa629d85e90f7d4f8e2f193e2a7cf024c0b753e58b7615f430453e3883e18223d6c7ad0c1116663b98598a7c305944d453db80524f6a9efc43527bb0ebc1f453db805a05c29ecc0a70b9a08b29ebc0ed01614f566e88d2502fe397a9e9c5cd0f7d4f460c28e5ea003178c80053cf8aea182a5c4cb8916ea15c45bf53cd8afa2e0a260c4c1060d48862dd9220a7974bcc05853c981da02d29e3c59b0b520f8a9e2cf5315314f0e2f2860aa78319fc2b44fe780523f9a9dfd2f321794ef6032877f08594eee10281e8a77303bc85c53b784a2093c30190cca407079c90151918d1a46425b8c57516e14ed6128901904ad4ece1409399060d4ec60f482bea75f1704116508f875e174c847920b07d14eb604980b2a7571f0c3e653a99d46089c69752278c5e489a9d3c7b50f661524110860aa74b08547b553a381fe04d29d0c5c30caa15228d6d1ad06a54e7e2e890670c5e3d5290fc5e10b760d4c2be921ea73b40448c05071a0e2417a9cdcf651f8e45c29ccc027005605a29cbc59b0c5e1b7a91ed23d0c15344e05383171a254e568d18352a70f0c64106825d1eca4e0e84e873f8e7e1fd2886d10d1fa5411e2249046a45709c4185922a800b050400252ff82764bfa0f1c14b03c5454629f9150a57f050495f51cd9b1e4732827c145209d4be61c492f8a58b012c96250ab8d6a42aa943c38d250d4dee0a59382a67f0e6c9bd51a78332469a997c1f3265d4cb6338933ea46b04ec996520981aa48228fec13b23f9481607f92048c5717ac91a45918b2218aa9bbc39b26ed4dbe0a1936ea06b013c81a52eb81aa4baa118c13f04614b9606a92e4a577039c95d51f9828247e2382c0cf0e09105e1c68416a40304fc9005365880a42fa982c15d260946ae09091aa8fc717a43f152378b9e48da8e0c39f238146e606791b8a51b081c0e84ab58b7a2ad23e4c1390f911f1e33b87c68e87034c130928d0e85038e071938680ab011402a52a581c64a92365c5d90d95441e1ce91069f630e747d84f9d807e3e7213cc27926c91af63b187f50d7916362c6858f23694e4e1ec861aa0273e8c0f3901282db082c0b6456b8bfa15aa9c8c207039d4a1e09f834b092a0d7494384d6a71f0e5c07086e6a71b03bc05a538b8cd215529c4c39f07fa0e0a9c3c091236e180c0615385a19a180c876405780ae13529c1c69505a54b06023813f0de519ae0e7866b03a1027607380c7258202729c0c4f50a194dfe074840521994df63018412a6f707fc9bcc14b0de54dde0a5869509b14dd607690b8a6e7039c876478f8f1e10b29b8c5ab0b6a10629b7c28b02354db607783d9237d) (ReplayFast.packedGroup 6 0x1c3c8fb552f812242f2a40c0d101ba2f02825c5710ade2d6a5dbd04b031a063c5db4fd98c163f64a65538f8c7618cc350504b97ea06645dd4c9b807a150c2a08099020200ba581d38f143d2aa65548b0329022b725fecbf9180e156c5fe4a7994f22562632cc652096326aa96c4e7214154ae7d98ffaaa3f3184652528fa51e30d23b2c76507360e6465747658eca32f25f4c53d0a822fa2630ccb30ab63182947cc290ab6310283acccf18ca156c656504d999e328c2a38c5c986730cc620504b847231e2529c31514a529e653c8b03063a25d253cc3130622274a148c63314f20a443638a758b4a167430b85658aca29d23d7d1790f5e48aa568d301015d29be83a830582fe05d45e9429194de0a4453c830515a20b5c2b2951f19152b46537829114f216bc16b856519163d8c554430594de29e418285658b4a1674568430594de0a442d786470a7a322ca96856518b6412c9478305155254ac56e4aa9a09a0c641898aa8a0970a44537856518b6322c2d78baf044e29fc5228f63209554b616b8a6eaa3f15948d08adca1d743ac34c4bb997e62ee40c98c0caa2f45e43b987ef1ec941d683a8bd496fb099ca8b4b0184ce0d12565c3d506cd29f629f8541094e0e02148c29114df29bc53c8a758c76191c13482671fde0b02148c29114df167453c85a50c2d0a461658b7d14f214f429f825916e20b5c19a8acb2a3e0a44537831919190a4653e857115de0a4453a4a7d94fa2c04148c31905212e1e27a836696fb18cc29e8b7d0a7e2e1c2b887bb171930ce6198c26a5471674951552b96fa072453f4a7994f22dc631987ba94f329e45b88cceaa53317463c822317612e1662e8c8705162fba5b8c53f16e215f42b78b8496e314f429f8b7116f5549e3038c78aa4b18ec323824905811d3e29e854325190a461388659041e072484e874f0521548e1d28486a56f00248fc4b778a8a0b0253cca7916ed2e0608392b696ef14f45bb853f170218ec31986a116b615c4667529584060d12804c5a50b5e40247f74ad781ca094a53cc53d16ee14fc5c082e105ae2d6c2b28ad70ae2316c0e48a7898c74a546315521874e1152a89c53d2a2541b6106906caa3f16742d785a51ec62b4619a861695972b6c565857115a154762d185ab0c2d456e336940922b5546e28086e0aa33271c4e885751399545e2fb8fcaaa2b37746e4823d1a91544e22d866923393dfe7bf86d0aa23116c25f502f874e40baa87ceb11db6088c6a0550d8bc216f4996550b9ca634441118e54aa133a0479c85151e61541e76a8ea9044634daa78c45b29e154165d88bef02fe310aa81c03d007600fc6e28d1502fe394aa80c319063a306a86ac39521a9510601d803f1d5e510476c4f75a3763dd2a7fc5c90c9e15d492690c6a61f166c98752578c9e495aa7ecf331e4e0fc46cd462b875a18aaa7dcd371c8605e46f154f98bd65242a7bc7fb0dd24482a3fc5c3203615bca3f87fea16342c474254f58bea16841fc8614a9e700b41be44c3809e014c261427d8d1e09f432554f18cbe4672a77c2470fd953b61d783d5069a104aa75c1070f7153a613d81e7202e464480982c129cf05448c654e5864e4b8aa71c32122ea3d347b1810123795386189820f065a537e2f687f6a9bb082c136510d8b964432a6dc5cb063a1aea5b9c7fb0c4a2dcaa6cc50123a5535e0c78d86a9ab0e7c1c04fd38cf23f4aa69c25d2001504629c94109fd714e42e18feb20fd52a610894a8a3671ed48bc47f78fee534c31291b2a9a73f4c31087f6a9a340a40f454cf8c42401aa66c6890cda0c9c16b942b054e0bac7ce54cb8b7a1aeaa64c6250d7508661408219060d531e13d866d05ae0c8415354c59c0e064c6c152698cca49a2a61c67924c953062e490f8a97f024c01754bd865e3f4aa5dc66d007e00f415545699f3a15a23eed02916ad17a633a836d0bd21f727e6c6751f9952ae29c94aaa04f1abc81354b983820872928c67324a14e4e190816aa5b716ac2e98095217a4e4a875d0eb25b552de1b49102a72b19c49ca47c78ae21f1a9cad395248d1f762b887dca96b451454b54b38bea103aa58c32d243d0b3e167871ea95f3ccc2988e82a95b029c69f54ab8b8e3d5a3e2c7c522ed468e33894392346491a4ccc679133152a619582f48daf13fc59346298dae1b542c98628a94f1ffc8b84a2f8ade28baa52c5e10dad528e07a845096e71d6c3748b7305e9158602580490ac1528616b8344a4af19cc2de857524ad1dee2de855f0ef61ae25bcc5750ade2de2a4fc1971b31527628191d2a9370e841c041e583ca084c1285499880616daa4bc357090552562cd86de82e302640b8549389fe4e8a3f5c4210b7a145c3f586b8a92319c43685119a2320fcaa47d1e1291b11bc1f6543d804e50f28f2c71b0e664792a45c087017548d60c980d1246a4104497548982aa3e4aa43c0b3275a086c18253a1804a01dc092512b842a44aa82ad3a120aa4482a42cfaf02351176242845d06cd50662e394189fff1ad47ff53d182fe4f429d9c21927654dee0ff937aa4130e2c904524b89fe492a2b0c6770ac133d62e98cf4a2f3171c8bc51638ba2458a877c65121dd37966f28e7ca9072d4491b8b58a9030c2c53f547d80fe51f2917c17f0e09199e333922e9cd3175473446ed8dda3d62366c3270d9951fe3d9947aa477)) (q (ReplayFast.packedGroup 6 0x3ec405b804102aa06ec02780ff18b2429a0ddcca308ee14f42a083a306ce0ee456580f30a7e0fbc7d8863b0c8a12fc0dd86ff26721bec5d641bb994611dc29f83ef1f620e8c56580410e6606ea40cd07511a506ee6548bad037632ea399c4770a7e3ec4322863b097e0e8c07986fb8a521154833850683bb14a4a9f41bb819e00cc0aa80f3008a0e3437d92c118062fec9548f9517ee2fe40dd8bf90e662ff40ee46fb82aa03cc29e854303d6020c028836183a207b20e3c53f07de3ec429e8541186a0fc461b8c3d07462fa45658367172e0ee499c86ff0e22071c23b8c39172e033c01988191881071e31d85a50c8a18cc5ea8487238e14945fa84a328b502fe0e98ca3017e071c61a83610a7a15041ce83670a7e33e47d880b70b4a16b420a84b317ea1bec1ef8c3a8df70ee42d6859d172e0fa499c847d0dfe51bc5ea4361986a14fc7d883fd1879071e651853d0b3a14fc2a081c707462fa40798acb06ce1bec1b093df088a26344c5952d209632aa37dc53d0a820e8c1b3853f1f6210d4079820597d20d820e3cca3016e16942d681c7082632ac2d2853d0b3a14fc4c6954f1315071e2d285ad0b3a14fc7d884151b1e18548509296817f074c05b8ca30b4a16b429e853f06d2071c05f8205082632cc4c6898b0ade554c4c742058a7a15041d183670772309c99c87050dfe1bec3888703237208144a68beb17a231a45f08c7d0e9e4dbc6274beb8c76169419886df05212536613853d0a820e8c1b383b926721bec38191b90e0a03cc5f4863b0b4a253419882910dca14a41b0494d840a253463e8bd1867631a24a6c477184e14f42a083a306ce0ee499c86ff019e00cc1b4804117a240d44a64bd1808a07ac6018c92840b309c29e854107460d9c1dc93390df61c0c8dc82330dfe1c4481e80cf0066011405b853f0a8608f411d8bd118c607a4102820103d6321462d8c0326de32f423b8bec97a303cc5f483690c8a18cc1c781fd0dde2f44089848717b314c41b04bd1959601045ec8bd1009e429c07f8be097a32f4423b894d874637b429e854106ce2b2c0798be90b3a0d849ef852912992f6609b853d0a820e8c1b38acb01e62fa42ce8c7117a211dc1b093df0a522faa5e8c53f0a862f645e881e9040a04f45ee4c7197c23166aa380f30c76191423b84b90a5206da613cacb17610d861b081b698070e349bc40bf8a7a150461b83a317d22b2c1b38b97077200cc04380cf01561bfc37d8703017e1c440228c41071e206461c847717aa471c5fa8c03185a050c0ff86f298070ad4614823f186120661c78733008a191431984c5267e121c61692a9184e07e49608bf5056a30c49978c28838f0da40e980b70b4a16b420d8413038e328c61d846f06d2206461c83690c7619145fa84bf092a261240cc53f131a14f44c5863b0c663104947857113220ad435241c79946553465181d30b5a0da42d280b70836104c31d81c7103211bc5f585230dbe14325f5c63b0c8a12e4aa3894d8ac6261240cc53f131a14f44c585a50b3a553c66041c78b5a0da42d280b70836104c6518819008216748538c03038e0fa4a9141c799460da42d685a5016e106c20988190082429c601863b0c8a18cc3238641215a253407b80d5008a11bc0e38ba91976053c29e854325ae148c89c80f103a231c41118c56838f053c4a6853d0a86071c96b8523227203c40e89528838f253429e898b0a862fac97381eb038e074462c4c0386d218ec322847701fe12fc4c2847d1972125460155238c8a14f42a086332a460d9aaa7c56f0c2a263a60ec4a30a11074e65181d3183a553c61d853d0a820f7c1b3807b0169553e5cb8a6f08fa30ea60ec1d31946553c661847d1839557e4e08b5b2abb333ca938cb6983b328c05b8cc32aae3074aae85ad17d21694209863b2abe148ca2d555f97d605e45d6555d8b5a2fa42d29557082611bc31d86450a7a150425c85231fee0d9c9c0955b8c7655662d286deaaaf2fa402085a50b5a1914323853f00a63ec467c90a7082a11f42598110983b328c66180b70a7a1504aab836709ea16b46518be90b4a104c237863b0c8a307425c86df270130762848c1caaaf01ec03f92d71839555624a89b8aaa716942ce8614aaa307dc15d43618082191429e854100fe01f4034807702ba0d841b3554f99465536075954d1985516e36f850686c3516c322863306c2121c0aa9303024955361ef80b4959714f42a083a31595074e0e98ccaaa9732c41f88ca8aa8f053c8c651358a7a150404983df226a4c72aa1c04f020e52fa0e9d5431946191431981d317d2121c61d8c658a4a2b5e0798a3582ba06da0e9d543016e328c2d286450b5e14f429f85430a8218cc62195471f620e7467c8d8f06ce13fc933816b2272552c19b833906422b5c0e982532a522e146328a34aa9716bc32382feaa8f02dc2d285ad0826551caa4d1810a19551e32286330a46149c243554581d606daaa1cca308fa30ecaa0c1551f26538c0b5553f82aa423253ec3a114f954f631d8645009e014c25f514d809a4532a9dc3a709e53f8e07f8fe2aa6f1674a9b553987b24e32a9bc6330d8954d632286330905326e0268c9aa9ab14fc2a094d4aa6703940db4ad7a27216942d78fef15ae18ec32381b7029e0b0aa5fc5430a8200eca5f52cd840609247f747538e521d4c0a192ccaa63) (ReplayFast.packedGroup 6 0x1c2c82186f30efe135426c8037117e10bc249869324411a9602180bf0292328c5f4883917ca00d415d443199462fa405f8b1f0f6e26ca001cca319862fa405f83751986328c5f48765000a046c0dd8003008602fc0a482cb0d4a1c440e38bb10dde019481e877f06e210c423e8be288632fa423e83ef17ca2f4c21883f10c0e2ed45ed80e721991c466518be908fa0f7c5f28be307e21edc5da46a59986328c5f48765000a046c0dd8043017e052401a80650de61dfc39486a517620f7c15d903310721a4421886050aea2b12352c0bf02fe06c21b8c1752629071e01a8037006620145c8404397d60ad48f44003817e05246518be9008214f40e386a5107210b43c8877f0e22410c26c8043000611f45f1803523ee019460a804523d22e045e140038ed6475400183710ae223e427a88ac9073123c05f814919462fa4652804b092a2ffc0a8918d182e201c23e8be4900f05cc48846a599462fa405f8375819a2c7c4d980912639071e0a484d50f2e1dd40e380df01ba2c7c6528c6d06ea4b3463041c789aa1e7460192c5194906ee6518cc317d202fc29e853f0a823ec41ce8cf907de0d9c247847d07720f7c27a81c7136606ea0e3ccc3194614f42a0839d06ce0f7c23e8be9017e4a8428a929f184e2e9a0ddc14909aa300c3c98ba717ca00cc0bf882900c9046e05f81491946330c5f4853d0a7e150465992a701be046c7d8839d19f20fbc1b3848f0772300a08dc0bf0292328c6618be9254e046c5d78cb301be1d94655804b00661bbc387800508fa0aec5f6848f159a47e40a880f70269046e655804b017e328c6618be91966037c95381490eca11f45f68035038d00166518cc317d21d9405f853d0a822f6408d8005037632f46598baf254e037c23e83df17da0d9c01a839d1956012c0e3c2bb0dde2b34387954323ee30820ddcca31986046c00280bf17b22fa43b2853d0a8211f40dd8c8319022e7c5ee851501be0f7c01a8367073a31fc02582bb0dde12543878bfb23ee550c60741bb9946330c5f4847d100e046c002863b0c661a9405f8bd90eca071c6618ca308fa2fa405f8839195e2f9c5d480df226a06ec3779531256920e66618ca308fa2fa405f81a10d2a20e428a929f174e0f7c89a87b7253a4ad458f891181f64aba41cccc3194611f45f480bf03762d1c06f8b1f09ea1edc5d348078c7618cc35285a50a7a167429f8035163a2f9c3a786950c32201a0e3cca31986046c002863b0c661a945f485a50a7a167429f8045038e1a5448889210c2a412a0e3cba9038e2f220ddccc3017e328c37780650e1e1e4c9bb8be7175247dc89a8c188237046c0fe81ff03f2319c3a78c4a823732140fd81f718ee1d3c62d4005923a02fc06b8ca319862fa43b2811b037611f40028bec837702fc651817f08fa2fb208dccc3017e328c08d81bb02fe11f45ee41bb9946330c5f4811b123a02fc06b80330c7618cc3528bd90eca26b499a8c7e8237247405f863b0c661a945ec8ca319862fa43b2811b037611f45f341bb817e035c0198ca30a7a150434a8b47037611f4819804b17c5046e48e80bf01ae00cc31d86330d4a2f646518cc317d21d940bf89ad02361a5441c90488237046c65349ad8a7a15041ce836709ea26b248ec0bf17b2328c6618be90eca14fc95092a7121a4a7c48e8c8303fe046c6538cf9096647f4600411b83fe02fc0bf80d7006614f42a1804b0dde1c3c08d936f050a075462b491d817e328c6618be9254e243494f817f2542144c06b803317b21d94020851519021a540ff891d184e329402586ef00ca1c3c3c985a50b5a471c26b8bff091e013c5c084130a11309e05f8ca30a7e33e425991fd17fd247605f817f1946330c5f492a101ae029429f92b5123a32947d8840b2aad247607d932a921b328c23e8cc2900f2474825890c900b2e649548b9e8087010c29e88070ae215ec4028064900f010c29e853f120e201c2c18064983b013c7f14c03872e10b481884d497fb063c9754b9d81ba035c5ce4bf9892a0aea5f5c04b0092317a5ecc14917a3051c6414b8783d63fbc0f64b1f81be4aca58ec035006e2f5a566ccbd257232aa562c53d0a7e2c7458f857d162d074e29f8ac503a6412c2be8acc959f03f40cd89b8959703f44dc494d88fa0fa23a1d2cd0e85071e1ef87b6817f02fc6218ca31596253431d85a50c8a2f340728ccb038e06dc205814f097e1b7c2854acb9986148c665498baa4e333a4a6c47708de548c4c58bd91299262e2d6859d01e649d24a6c46f08ee548c2d285ad0b3a14fc1f482050a4e136c67c840f236e2f32102c0eb1469074e29f8acf1589071e072863b01923e1428641bb873a2e1a07fc615252d02fe65181d3017e071c65185ad0a7a16742a080ff0376055423e820506ce0fa407581b7040a14fc1f78fb1131654b44a6498b8a7a15041b385a52015081629f83ef1f6208144c5898daaa6225a4c5c63b210906ee29f83ef1f62552c32286330376121c291955b0a1906ee29f83ef1f6206ecaa5494d912e081665983f1195506ee293846f0b5a167429e8541074a0d9c1f48c1d01d6057402082050c76191c82240ff994603fc3228be90c6606ec2434115827204523a1c63b0c8e0b22399c5a50b3a0cec30b4205840a020a37dc0870e85081616e89c8837703cc298820481ff328c565853f07de)))) (q (q (q (ReplayFast.packedGroup 6 0x11a423c864a801f003c4e440578d2a078a007c05d02b6015c00780cd00060d5c3228633015e4e3400f802507b2122c2418125074e51d202bc05706c20186030800286c3015c02e80cd00060d5c32286330912046e0ae805f8a5a06da02bc05d001e046c066805f02aa191c29e85430c66015c0928361251a0ce4153411b80ba003c08d805706760d865698bc101aa31b208dc00f019a017e01280ae80bb06c431d864700ba017c08d81b1001e00949568c3a823706c400780571776034c61585430a7a4a3400183571866303402b8bb71429017e00781b100060d5c29e853f0a86017ca5f805700a2014c5dd80d318564a34619928f120d017e00181b1001e017c61b936d020201861ab863306e9017e0d880d501c22eec3a18c2a80bb30dc06a80e1177630ac96682c880af00ec2a185412299003e5d880570236003c06c81b118560334218842e801f27245d880cf0362003c966833b1775003e4e4836102360e14a6a81b100ba018402f800309260cec61c8c29251e30d41a5849506e64ca43be800f0e6d124e4e481b106762fd21c2c63b0c8a124c25f43619762036406d81b1186e076c636411b9762036c65b8057019a0e9c1b0811b08aa1ccc4e4411b870a2ec406c80cf02362f021c2c1db06c306c46214057976206c402b83610a62149461e436181b632da02bcbb101b618ec3228057097e12f427f8361196d015e5d881b100060d5c3228633070a1a4c38580570d4a2fd2385cc390a5e32e202bc51301b2033c0d8805d00c2000c3858bbb185630d4966834b092a4a3c02b83728e17000c1ab86450c661a9629784828d272ec406d81b1186e1a4c2918cb08d27000c1ab9534870b2ec406780db0a7e1504a6a8385178e102c6584493873e37b2218c155036d10be6508002885b055496b41db867627220d8c061019a000c06b80d10362076c4d98b8f259a2ebc5cd842d174a0d2c2ad843117261a945ca80fd031a10bc249837323e6483a249c42d174a000c1ab85ad092a2eb45d484050a4a0e9c23992c2885f076c06b8431172601844d980d1171e06c49668b9b175e10b45d2855b0d4a2e540c6849300060d2c02680cd17221a4c24a8ba9074e10ba352d37f17591a4e99387c88863035c0ed81b113662ebc0688b8f259a2e6c2168ba50ab6124c0268b810861124e001853d0a7e00fc4828547173110c606b81db172a06c43a781db01ae06c40688b8f259a2e6c5cc800313662ebc2a3842d174a156c29e853f1746064451341db81a2076c5e6442f82da2722216c40106c10dd6322848a86c314fc2a091ea83db0d2c1b741dbaa5e06c20e3c1db025106c606e80df29022e746368091255a31ca08dc40518e902fe0f581fd03f207b2001cca3000611bc66140b181ba06c2021c0d723ee465c1b8401181f6063c95f4005871e403a001c00303d6001408d8010800b243400181eb000a328c6618be90eca02fc29e85430a82010c0fc81c707be0d9c1ce80b1056a07445eb8c55189e2fdc629851501f20654aaa41c7800602c44868003008607e400281eb03fa07b402f82b5038d07b629e854303a231220e3c53f0a8607a411980bf259a046c5eb8b99189e2fdc5de8195291606ee7bb8c9e823714f42a181d0816307ac29e854306c1010e486800303d600146518cc317d202fc29e8543254e2fb40e8805f017e328c0f68b8718b608cc0fa82b5192e31dc6038195259a327c5e5871d246a1c24610948b226a2eba008ccbd03f2315a001cca3198611f40018be7017e4ac400280b10086328c6618be9195e037c3b288071832004489a8ba88023000c05f8ca319862fa43b292b117ce32bc06f80050162010c4038c19006a32f465391d50e520044020817f23fa06b4600804f17022f240cb8c928163004405f8ca319862fa40018caf01be001416587650a7a14fc2a08fb1073a0fbc1b3847d09ea0ee41ef92b117ce10b45d481c702fe1e4441486f28023000c6518cc317d21d9405f853f254202c45d4801119f212cc23e8c0123fa4a7a008c005059602c40e38003175202fc6518cc317d232bc06f87650086329c00883b91946330c5f480bf08fa4ac494f86ef02fe40f40558009255d004605f8ca319862fa465780df0a7a15041b3847d00fe4ac494f86ef00ca05fc8fe8807207a1dbc9578c01256a0024008918d0156123c20e9312816302fc6518cc317d2000c65780df000a1d9429e854108fa0f7c958929f06ce01ec1ce8043100e46fc95a40039946330c5f480bf06ea02fc0018515000a328c6618be90eca06ec02181490a7a150405880350dde019481e870f0ede046c1b3807b1072201c95a842f237e2e9a217cca523f247f40088bff06e60ad4a8f411b9946330c5f480bf0a2a0ee41ef8ba702fe4adc05540b1817e000c6518cc317d211f494f4003800a328c6618be90eca06ec021811b017e0524165853d0a82000c1dc836708fa01fc21880b1038e1bcc15d8729091e10bc5c8929b231a0c145e981ad03222f82217c04302920b2c0e39033057601fc403848f184610bc0bf8ba5092a46345c9442f8d222632058ccc319462fa43b280050376150429e8003077211f421886a506ce01fc03d8043023602fc0a482cb0b4a16b489a87b70162104c012842f006a201c15d8c15091e125409a8bf2885f052429e8be317a62ed41f88bfd0e0e) (ReplayFast.packedGroup 6 0x2124438c22f0b7a208442c831d0d7d2126424870b111121b6000887090931fc439e822f000221c4410944b10b108be11788fb1126195c00088790bda21b486387e91e9623540008879007a01049648b5b11de212247dc22f20b22d6c3278671000221e42f6886d1f92431a117c8bf000221c4117885891df19c48bb422f8e1623bc43685c9007a010411788fb063223fc3388679121e4b2446748ff8bda4992117c07100de01cc03a9501041a17b443686ad00e201bc039807520fe3fac3f887b5045e029c1dd854b183508be83f87f10e7a21b410685c9045e072444448ef8caa195c47d486f800200f402086710cf221ec964886e90db21b442c48eb8422537a436c70b10d91fde18987f690db418447f800110da21e44778b5b0fd219c47a59177109123567ef88d490db240418c85cb000221b445a941d10d521b67b287e91e9600ec0208cf511d653e418c85cb0002507443649018b960004038806f00e601d443488950bda540499648ff8c9e195c44a48fb917e2232477c00110f200fc80e8f65114a531c44948dd9f023d2c197862891931ffc3d99466917b2194331885c9177178430540018002197c3dd8000916f4e2c489485b921250dc4674827814e34523a2c4f70eb11ade0ec905e8b8b1954863448d807a00ec0208ddf1a6605e472040018b8a19b444486b710b21714336800106521234334803b007e238c45688208d6f08542e28637104e0c1a2e2c00111de2164475864f0b8a3d948cc88890626451444f45c58b8a216435b88eb0ce200f402087f10fde1fa43da87a31e961a5c34c84c50596122432494bb111245e44719439117e23a22e2c041007e4e2c47585c511c518b601e804108b6136c244400191d6000435b803d0082198c91c84f7090a1314316886123462172316c0010d6e23ac24685cd008200f427b86650916116491c866329ca1b2447188e91112227c32882710c591236000803d007600fc0208745116a3d9c27a848d121d1d1600087451156211601e803b0062007401f804100ea3d9c27a848507ca41dc388841b0a4a10d4484837d1a8252bc7a18de91e363c9c0a080d70b0e4be23a2c001007a00ec01f8041115613d4246c48507ca14948128f42800323ac000848d0b8b15c48e888e6891b237c35b88eb0ce2000424685c50e891b5601d80411a863c741de8f348b8b237c35b88eb0ce20004246901b0daa1adc473821f113e0cbc422448d8ca21ff4a7b87a31f9a2164466845b0919155e7a78f6d29f112363ff87fd0f6a1e8c328803d008245e434b84c5091219b43328898843f405c13d87ab091902b62e285e10afa22ea000c0ad00021adc356806f007600fc020807510b62d1c48788b50cd2155c45f85b916b6115c10f886290b71adc45b88fb0cc622fc48088ff0c9e232442d48b78d6e02b4000806f007e010403a88e30cc619a42ab88bf0b72115c45e88b710a622cc32788c9a292215642a87e8917b1ab401d803f008222f44648923043f17842148d371d523c4c65a86090776087c9d548c98ce200f4020864f227e1fbc3d186971f9a1314244845b119922f64328861227e1784214924c917710a430487cd10ab3d2ca1c40ad807e01049c5890f10aa24242ba80ac90ab010401f938b121e0004457885528aa244a42ad13f0fd23d2c35b901b015b47444824001800223ac05685d320b902b601f8f6701591d1e475803f1ece00ec0208cf501591d0e2ba8904815b23a42be88e280031adc00088eb015a237a396c319265902b601f8f67214a00ec0208cf5015a1d0c32786710e8e1a5c262872d11c51d1e32791230fbd1d16a7c88bc8e5b00fc7b387430c9e00f402086b920aa1fbc3f487a31e963f34a7c88bb10aa116c0e484890cda2212056c671007a0104480891310ca232432894f90ffe1ff43da87a322f21a5c7e68899098a237433686a8800323ac474803f1d6600f46f5803b1a8642947b386b70082000448980ad090a13148d140ad807a37ac01d8d4300e201bc41e8f4302fe4b5c74240018d6e178433883b90466193c2de890d24363f6c3f7822301b207d412f87a30e8e1d1434c872d207a0004056490d8c9e0a3414590ea91f301c401e804100ea1214911848a917f00fc02086690b9e155a35bc6b711e91f0e3e183ea915b072468946b7908a006400b81691f0e1adca14803d00e2144c03a84f300de06dc01d8821034e23ac46684c91b72342c0bc8e229143125496e46b78d6e466c413c019002e05a235bc8ad11f2209c038806f036e1adc00c80171142059c0b28315117e0ca4486863d1f09243633688f91f0e01c401e8019008201d424484f30d0e452c96a934a917f00f401d907c915b22fc47c88ad120123e601e80411f0a4324317863d1072147c24448bf8a2623bc456cf8700e200f402080750cca3e1431e868709e61222453c1991bf51b9628f86e4914719242454839807a0104414c62f0c7a122a33dce1f0cf637da402c1f9072a47f23e1c3af08a91e466718db502ea36a23bfc1471b991df6113884e8ed7228c33188a68e87170c2e5885c8e6f193c92c47338a721f0c39c909c8e5300fc02093ec8e2300f402084db0909198e3318e688e1709cc16b94ba8d4b19b413994088d27039c5594541873a51c2249c033008a4a421bac203057d0d860c6813b1821078e81f81aa80bb)) (q (ReplayFast.packedGroup 6 0x8762e8861a80630c440e486ed24550066117870b0e2200c443683ab0e560874430886300320a1c1918851065a1cea143c65b00de00ec02080751eaa34a477a85d910a60ef477c874508ad006600c822f043a218c43680310e160eac39582870a95006610e803d007600fc6e28d1500323a7c0c2880e80331c4410e8019101d087643680310e160eac395871106a608340e4821d0d6d1cae449825d109d0eae01887110e1601bc000807304da00ec01f872b109e3a5468e82271d960c8c1d5888309f65102395c06f00620004039826d045e00f401f872b10c63a546e4828b05c23b1a395c86d00621c44385835300de0004039826d007e38721a9c06f000201cc1368663007a00ec01f890910ba223412e8e951b9234743be828b1d963b1c19b882d02fe3952117c3530e2208bc19180730062198c338870b10da17b4000806f007e09b4395876b10ba22343e58e8d062e20b23e5c22f0e2221b42f6870b0ce201cc018866306460d4c037800104da1cac3b5888d10ba3b2c3bec03d0076089c1468ce08ed700ec01f86510b7615f4749923d1a363b24143877c86a70d4c395c03111d10d4e436825d10b108be338870b10da08bc01e803f0e560d4c12e88bd10a2213c328857d065a09048d682870512370a395c671006221b4452889304820c3441a43538e1600c4436822f000201bc039826d06a622f4a58885086a71c44331886d045e1cac3b5888d065a0d4a395c03f0afa487c749832d03922202388c7110e5600c4000806f007e01cc1368e948e771f2c3b188032949152e170854a8e2308bc01889230e2221b239cc1791c611b4e32e86d28e5708bc01f804110ca1c2c44c81c9116d1c4612e88648da700fc0208554877719b47bc4031845e1c44018870b11320eec018822f107a01c4037803f2a063abc96b8eb0877707241dd403180621c44436822f0076458c10e86d3044634a4191873903921cac3b5473990da00ec440872b865a34ba369c711006208748b1886d041a00fc74f83230d6e22041968ea28d6f00fc74f83230cc621b42f68019105a205c35b832d04e21b4c120865b0cde1fe200cc323007600fc68a803d1b8a006400b817902de38ba35bc86d102e50cc41b421d807600fc85b40318e2200c410e831710da0004037803b002e00fc35b854b27520cc4395828d1d2a345419d8e5302823eac3928717193e37fc15a8e89047e030c6b7472b807a00ec01f8dc5044e33ba35bc03d007e0a1c1448dc48a9700f401f8e9d051a373a10ec03106121a944444031845e087401883bb917e244a120c271236900c6117821d0e162264404886d0e22083401e803b006200fc0e4909d0e761dcc2a59179072a090474a8dc51a2a0cd419c8e9d1d46540c729814303fe0cc43954241807e3a7a10ed26110da17b4388820d0e16198c1178323043a22343b5832d245609c43af91b50e8219c433b8241121e1adc482421d8d5a21b42f68711041a1c2c191803b007e01042e3821d10360eac0e487331a2a0eec75243ab90da08342f6881311021ce49ec421d8002006c00b87110d5a21b42f6820d0e161744191821d0d6222242e3803b007e01040e487331d2a31741d5927107cd206e436820d0bda220c44e909d0e730cb436987388e2308bc388926110c91c46117886522c61744184886d0bda213c1918851065a084413887cb236a1d7c33886770e82218c838885e8c5b3d9439f944a891b0cb4475422f845e000401e8041109221c43f48f4b091a21aca1b88a9259222d433891771085123631688df1072195443887e91e9608bc2de87111036123444f831520f1206ea1b803d0082206c9649439106d1c4643887e91e9608bc4379006891b21c43f48f4b045e50dc41c848d2872235482c8887270e215a246c22f007e010441c862d209a116c38888710fe21ecc2de807100de006400b919d036e05a42389503091a151c79e94670a2a3a1241cc03f1ece238a3acd4cf24351d1e327885524351c46316822f0c0a01c4037807300ea1c441dc84570eb223e433486d50f9e1d1c5a347cf88523cc23acc711007a010424284c50c5a08bc9648759286e23323acc8010dd6485446f47118e2222aa3a3c57d11f91c460378075045e1814316804100760f9422a83ef007a121403887110cbe13cc24787471e863c747c792dd1e511c46020803b07ca106c01f8f670c5a08bc2de803d11f24b243ac871128cd1d6611786050f9e1f343748f4b2242216a388c041007a18b447c92c900de08bc302803b00ea0f9422a83af07d6166c01f8f6710721c443ac856f11ce159c7c78eaa8eb301bc302800100e609b401f887310ba0974748471180de08bc302800100e609b401d87110eb221cc42e825d1a311d66117860500de00ec020856f0a8e239c6988f8f0acd1c46117860500de1c442b7854711ce159c7c780411e351c4611785e1119e217433c82270fc918b601e803b0062007401f804100ea2124388862d108a12143ac83e5083610d429294af06fa3d0c7588d411bd23c6c0a08f2703f2035c97c4759807a01044228485098a21243ac822f007e22d48d1938b115d211642488448e232124388884589ea22aa388c65f0cda2124117803d0082121438884c511b2211444a8f6510c5211633491a3108a22ba46cc22f0fd23d2ca1c88d5845e17847ef88d89093) (ReplayFast.packedGroup 6 0x492443a8f62912716f48c39436912303bc228488d874611421d9c28307650f0e0198039075a16fc20f83c28efb0c543be46f589ce3ed22aac03700921bd42aa41cb833604f442992c70395000600090089117000460e4889800240ba443c001170122160008f748c3f000430f488380024552440c001237521fe00090aa90fb0004823487b800240d213cc00104f105b6000816c90f3000493548758002447a439c001223921c6000915090df00048d2446180021182436c001219521ae00090ac90d3000481d47c180021f02278c00109e1219e000902c876700041d9486580023d1a431c0011f2900be000802e8107000404142e980020ba2430c6b502d5217e09f8bf890bb34a41118e9e876f02841db485b8d66502a32cc233217e19622fcc6010bf207a242cd16929a1215e00083a72045215681c819f032e37f2429c13d02512146aa3884f88b648122e3c5c7289118b60ae862c86c303f41b04031841e00c2425c27522b517a632885e8904b17d4412401182e6004203ac41f00e9212635a912a908b053c0db4843829e4b5a13ec54304f91dee2f594bc876b193c3bd429386160a4a0f6c38903d900f61da803c8d27092434948418d124d2a41fc273299909fe13f93f8907b19b489648398cda449a153c66d054d0ab633682ac906f098c0f0824e906b19b4877482d8b764e9a413c5a9288d1d861888760904b0ebc9fa47358d561cd232cc33128990a4e32c82928d7b195c35e48218cf2444240dc68d2025205e01c92f8902716fc9ab480f82164a12404ce831e12065c6cd47f9863a0c644b447cb8dd21d6c13892190b1e0bc23c5d1b30ffd1df60b294a88ef33e9402e476b908e2384412806900ce013402781a7036e422484547539c2e06646cc47458b36168420947438c5e18d425f473b832e06546aa47339b363ee470c4729881a101c2db470b847207bc8f242ab8cda0aaa36ac15102160aca369cf5f081a4d621f4c3eb07d20e8c07484548cc709cc33146a5a14603240628455089e026c2fb935e8cc71a3c8be462d9fee13ca008c0d1002117be0a1817f0ea63eaa1b7cd211a861a5469c400d8e121de405e800d06dd15560fa8239266d154e1a5838906b9152e01980cf0dcd0fd606b80df1a6d0efea11850a86e31a3c28684b886b319d42f1836d0aea15743c583f286a70afc8b082c2851f19c433b8b54846f035c1b84235806a00cc66e422f8b7619d4264923a842f19d426492468183178c3c6841f221d01d61d685e307e501ce16992c7025d01be6eb817f1a5101061c98358802f05d400b403f827e04aa01ec2170182028a01dc429083e2ba200ec5f70037085412840198002013c82940178066035c97f40018e1608d41a9801d0a96000401e803f00ea40a400d803b002e21f443588750b7a006443d86731bd62434759401b807e01042aa93970aa5005e00d807300020d4c81481e9002e3c2c11f8ec080770d4c8148075046a1a94331806f0032247c2b7890e80330d4c00c86a5007501be458856f115d005e00b806f000200640638d89003601cc0008353205207a400b806f0032031c00e803d007e35cc6b68d4704720a341458d791b020cd46be40758d4a08dc147890906a640a41178b5b046a22cc00c803b80de00ec0208075229e49e42cd85a907da0fac2908454846f1a94147823712110a3e11a86a50e5222ca11bc6a50a96248c00e90550392218211ac019046a1a94462806f00ea0ee422883532052230c11b86d3118e15d436a4237803208d446186a5118a01bc03a83b908a223042b786d4846b01bc03a86a500320ee42288001007600fc039823510f2107c1369507109508d603786a5000201cc13685ef075a01d400c83b908a2007401e803f00820efc11b83f5046a08343168c6f1d9e371c7478c6b051a4f4c3f8828e846b1a942a58861046a21921dfc6a5083e23a2147c03f00de01d4352801907721144747801d007a371c1478c6f0a9601041df87330d7622da316c03f047a088c75043f58076345c11e8d2a846f01bc352800100e609b42f783ad00ea00641dc8451002e031c00e854b007a00ec01f80411b1a335c6b58d451aee0fdc1df8223051a0a3c3c4915910c908d62df801d0d56195c35c841f0b7e17bc1d6806f00ea1a9400c83b908a20d4c00b8001018e006c03987f10fd21e343d9860f046e0fd45e28369284a440c11a81e91ae108de20f85bf047a08dc648942480e316d41f3401980321a948c18925003a18b4038890310ce152c00c89270b7a000443f85e51eca4e1c3f889150f66183c2148729117118b600c800110fe097443340718a9600648c18927000221fc00e807100de00ec020807300ea18b445c8435075e0f9c43385d7063208347b29383122d18b600c86a52306249400e854b0032249c000887f10ce18b441f472b8bfe49e200ec01d0e56006444d92331082005c000806f0186222c352889310d201d422a93431109007639580191136546c00e472b80321a2444d401d910e00044348019113601bc00b801d00ea415c063888520520df442090b511211bb6344905a8d4b49741a9454b8dda1a942a547119d9634741138e948ddb0c9c2a546b782fe05cc67b4663845e1d0a2a5c889214a208433188e3007600fc42c88ab075707244134353803223d2143c66d246108be2be85711231))) (q (q (ReplayFast.packedGroup 6 0x1acc29f86851f162fde14c8be297eb060c67f4bf39a1a05f47124bed926210a449c47eb8cae1faa14dcbc5057d04160ac8105053601725cdc6b3026a1a2490645e9927a24ec49a89330bd225025b6cb9b16da36ea5cdd3d5030606046744b6da7a2343258bc57d0aea2c5a447c605111d25de5cd8b6c918f181446388cd084225da447d293111d0e861d0838297cf069c5b34be588ce0f925edc17317b52f8e0ac90de97bb09cc15541c1838207524ebc9d7061e277a4c6c98d168d2f6e5c08faf23ed2de62de85c128c92dbe5bc93cd16dd201e0a0880697b3195ca654bd78102075a5e4c035007200cc672457f8562192c2d7857e975f127c12a8f8e96db2ebc6cf813d1b6527fe4fd89fe955718145578421155528be1ab800325fa4422402c8051bc234d42f78ea6806f00d401b803319bd1f0e1d387c2944f28bc5158575144d16161d090808aff094c7f745778afe16142bb8b6c978f2f240fb81ff1d5908ee11d8b9e945f15f451748a38c6e228a2bccbc70af239625e9c68906a52f3645f88fb09e52e6e0a08b9a8153021c0c98fab01761c9c12e80a8979736dc2398e74900b380c6e58ee51dc63a5c4028d1e8a97152c38191b897933a640fc8eea978f07dc0ff8e50978b01441018082978339540c68e0090ab21546c58e6f032638320a2c143028a3ba25dec0db019e36523bfc9030efd2eee06d80df1a210fd61fa80db1a212d9e5b38b46976b3e1437086df0b361b4a5d7c143028204e46fa4bad8e261c0498f458181be3b522bcc5870b0215e45b648ef809a23ba33dc051010508ee11d867b032e06546a54ba997523cd41c78f1e97530e641c58f28974f081c10582a4971f2e3c6af80cf1a092e965d28ba9174d27ee214842113f52ea606d80d519a12e9e68480cf1ac52e9606b80df01a2335a5d1c10b050d2e7e7158d69033237f25cecdf31c22355c5fe8e0e9737051c09d8da096cf15d45b34b99828252140d54b93840e082c1554b8f81ae03446694a8b8b7a193c7ec47c38f86115a543ce431cf2063470848cf8c0a2a1c4678a8a9707014c1ce8082970305040d54a738afa15bc539470b82761c2a5aac0d301b23342096c0f90259217e023885e9687386c0c98d9c8e1706543854b1f9bd62bac70d40058096001258ec0ef08ad072e07e81ca960b06345644aeb89e6123c574c7c922ba471a571c3a1094e054c2794adf807243d2569c49511a52b2e38b8c9e958b1acc2854ab38b3a16b41f346ffa40e07b2379c0db0dce1bcc38186ff261a10740554a9f90c2213a54dcd0b02fa388a547ca8f1d8607d474c4a8f83ee07ec74849b3936607c40ff81fb1d6926ce75c81ef1d8d02ee0d59041017526c68ef855285ab07dc16a49ad8a420f5c45e42cf82720b3c64f487f84f621fa4c7c941014e27723e9c79103061f4a4c6cb5b0852108458249898d1612fa1d9d0e3109249f41d947af8afa1eba4bdc17b02fa33723c8cd070f2119ee6f78e1f0326356211dc23b033a06440cd8d4c847719ec0c7818d1aa1002611d8008924f05d40b98cee914f249c453818d1aa9249e71388a71acd249609f91a692473cc469f83bd1e3124866bd83f11da521760fb81fb1d291c4638890b710b91ce639c8d1c923f3f1c8a4491d852a3e4248cc0ed29b91dce189820f0b96532417846998ee653e2278c6990892112c27882e904d20d1248bc5bf0f0a51dc1e049158cda14fc34682b88fef083c3fb49138b965382488c45b09ba1222487c1011f8922260268888921b04f407c8289023124260e081ce920b0e5c5654903828a05240a58db29203169c2d88412813f026404f8252909f213c9d148ff87aa4e3247ec3670772010a453c18f114d23ee03e944291f31d048c448f582e637a2477c0e701051cae285872b0a1123ae5098aeb02ca267a474c0e501ce0d12473c3af0bf6104a471c04f11c3014415f48df9bd205cc74141c38386075246cc185030636f246ad1f11e65233e54d841f151d2336214841d131d231e4d8897b083e2622462cd271ba605fc73048c3808e03e486b48c1844e151c52f48bf80f60204136403b80762b8c2108ade90f338c472186071c9d1f5e94081d704c609420b7d301260605ba3ddd25d0a19162e2a383950b15196e32d87ba8ee720043758f7c8d9b0c341204531865a1af213bc27703a113be0d986cd09de14c430f46cd836a21e4224926e8d33112c22488788abb192c24183570005124633a8fc30f461f5c2ae84910d2d15a6366859b0ad10c961928fc1117e2afa328c6510ee61e8c2a48699038a0b2c15348bfa1860c8c45f8fc10646230c5a88b6313560c5c460926116bd230e7e08a66918315f483693c4917f196c8bd8f5484af17f410a81e7202e087c9da809904ad22f603f912e917333bc1de8de2916f179c3f248b5a8ba121a14ec29d039d22ce347868d19f1227614f8fb286c3035c0ba83608e171c2c976484b81ca4b2a3e5c30f0f95004e2f184211139001e003801300ca1da41ae41c78642212a005c273054d00260f791e50e0e02ec004800b038d22c625193a2825f0654097465d8cfe197435047ab8f562e0a457c32712c91eae5a18a9f0f562cd2455c14b25a522a62fa85d10c29229610093f0913f1994244489d8a2e4fec30443c78b9a1cf43c280a7078d226e12e93c29133049401581ce912b) (ReplayFast.packedGroup 6 0x5e469f43558a4a19242d485ab0b360d7c23783e706aa548444483b086bf16a42d5859b07d6209c1f4835f0763019c1d882788a4b01e48eb8c2882bf16942338c668223556c344811102be11a4292883902d520a6a628e648a4b057c93d811082bf057c905811102be4184292851f0af3095485c45258af21494088815f012642f4613457982be04449dc90610af2431408892f1205231641d28c3b18d515e683085788e6f150497e84128af3044412a91bf02bf04445d7809926fe20a41dc906125e2057c28f850902d64e6412a8b9518de17fc20590a5218a11bc061910300e244dc0e88c7304a20cd44bb87370af2205c4478f0b032a386a40bcbe718ea350a2bcc5791cf239cc7388bbb102d057e0888baf02be140c634415f82222ebc9bf882920c20f9486292bd074a30ec9788b9509e6057c9cc81d1179931ce8b481e8975f2ebc28181111fce4c2428f906118de4bc4639910318d531ce8628828975f41840888829227614247f38c73218a18145d79103214a31bc97888550e6d2d0e5a18e848e6f1cdc5138c7d9a863a1463ac17f1bd531ce2ff84132052526a414c82902d60442638cc2b02fe30d2637c5270c5931b642e8ef0986f38040ca8ecc905320a4088851f0a4e140c9788c69186d31ae42a87d2986f215461b4c69a2d2438261bd401126d2f365e38d3f1d02385c6f38ba923f920a68308605186e31a40af84f3074a3f0427e8c2710523e145e64c69822240a49789061172a2f4a633c64b08ca2fea631c17f1a390a06140802e97fb4dd41a24bc190aa27ea5dccbfd1ccd2e6e73c88fd9a6e05fc6f145e99d0234fc7988b9b1bcd0446a1185e90a3e149429385030222139c47e91b7177123f69d1823b205243143e9ca271e8117a65e081112846140c29385250a3e23f48db9029098a018462c847506ca1f4c11d8c150bd12ffe3038f1291fb0444a1185250a3e140c29383e5074a139c1af836517fe25ec4478d431d0a37ac47e8e4e98c305cc0c08e3a982f27c44ea831313cd30466038879182205cc60b4bb988ee0f92435c6330c8e191443547378e6e24ec2e18942976f2edc5dc4b5581ba2d52494c7111251317e0bc817b1a5131669e388290dbd315e8148bd298ab36bc0c28d0098a705fc6814c4b9a8637ac74280431c9d31267788edd1e6a3ca478e8e1b027a038440b4c29a91a209a610c13b028e381260dce1b1c02181c7084bfb8b36518257dc5a90b3603cc0758afa80133b5475f8ee71c2200246ca42cf85160b3a004c0d300112bee5fd8afa97230b9c15341119722147c238811118352fce6ca8e43033238425c8c1110d662f04a1185030a4e13a42728b91126e0d0c5f9804f25aa4e8c436802b021201848ba868920523d7c9c884672716223c8584bf3926e0d04614823a9723508c293811117212f0627394228ea71d4c7254b919d023bf40bb8e4a92632e445f98e5e8f9f24c43e78938950f301c43c818d150e2f043038e1a983713f48108f5497f305dc0b98dd48223312c27285270a0604449d1846908e611e423b8c1b02b241849e48bf918a63124610823a98a74e2c15182071131312649b8a271cfe31247244c4f8e5238ac6fe819b1cdd312e088906102b213cc8828b952746306c19a8bd2989305d469e4c4188f20172615cd1d1a86181c69b4c1b822218148308c372aba11e4359868900b92f4e8b48bd28223044461590610a3e181462047298e5238fc0ca8df28e53064487f46b780da01a427941119856418428f846f08ca11c412a8605186e1accaae8c490d86306c28485ff0d6e013439492cf08161fb404d821306aa00bca10863f02211ade61590610a3e1acc12a8605186e557462486c30a1217fc9e584711836312c11d89370d6e301a625cc2b20c2147c7fb8c3a986b30d46e44c499856147c27e4c2b9856018419c94230a06312c33290f11f7e1f4c2cd8c49203200a436f863d28c5312ea1184e509d2140c0308c2b189e30846254c4f821645fc1438328989730ac19c8c49a79208ec4bd8936988345a45e64c3d880e53ba61dc52723b930de1d38525117a13ca61acdeb0c0e378a619c18f1b1530ae6158525184d30ae830860504aa30746134c29841623ba054c13b1a7e02a46cc4c279e623b643038f40984323bc1318f5e983b0e9c22b4c1baaba1f4a60cc8c71e61305e6e486071bd52f065e08e3092f725ec7404c159bce3a040b98e4a982321e460381731bc5303e6e481731c61301e7c68e5497cb2f94238846508de2acc3254be580c22f9239bc93b0e6e24d62be8940852f0a5c8854737928224e449a87371285300e41c8be2980337e40cf8d6497fb34ac0bf8dd8801304f400440718b4601c21d8c3b101452fd613a948697232e4469281751c6d2e460bb8bf48d6f1adc5e5860717222fde5fe8dae8d6f2fdc35b817519c12ffe883910297fb05fc6804bcb97962ff467381751b552ff60b9817f19f52f2e7108d0902f22f2a13bc2771f352fee23791e084ef09dc1524a07a502442c16049ff82f638924fdc9fb13fe107c5034b9b82fe231a538c1bf0bf11f0e3e183e492f742446d6817519d11f4e0a98b9a8f231f4c3c8897b14e236925fbc6b71b4d2e5604091ee8a3b2dbc5b385bd0a3a1afa5c8c17302ea33b2537ca6f172e0c161828b9102e62e525f3cbe7144d01765fb805c97f3)) (q (ReplayFast.packedGroup 6 0x377469781791c7d1c0e39c8dc88d171a2c381819b033a355a381cd5d033e37ca345cd8b1c1a066471f45818cc60ca21f3c59f0b620f9a292c37b11cd0dce29287030e2e2e7409587c901fa36c21aace2b1b8237f48398aea846f23d4726420586960e241b941ab82fe348205ecc631b91010e02184e1211a02f20afc51d1d0902f622d809108e2137c02183a70c0a1d5c0af8c1d089a033407483ef22ce06ac05e82051902128440442058c0a0d548588a0f046d02f6048846f09c211cc513848f1d0a02f440b84a7163d06ae23790d109f9057e048846f08b611c426f8043074e11cc3028757218a1dbc0af8c81094212a434587331269057e04884df0086106c30283a70eae11cc238845b0772431427d846f0ede08142708309035612a42518ae302be0d56251880882bf43141dc8605098a08d47418567175e1fac2d3835502bd06ae3028043074e024426f841b0eae11cc238845b0772431427d846f0ede08145aa8309098a123c0d583b1093e14348818235950e312a0d5c2350b0206aa102c309098a0fbc8b38a87040a312c5a184a919012a1e65a888e8edf43141dc8605091e320c668840122ce1dbc40b8cc0846b08d46fe4581975e08d46784205973e3a12021ccb9012211cc0218a87040a301c9d68580950f024426f8c1b08e630d4270845b09ba11c46158c670942320443c817915d62a1c0cc819b146a03946c54043997202440218c670942126c1028c0708e211cc640858090c705e443c4043812230ac633849f0942126c60d83b909be11c426e84e1218a11bc2398c8107da30d443c8567008605e4603888f15d628d4072886293671f24006871c8d430cdc350476f980e181464183ef19510d6e02586ef00ca1cc43b7835a855f07e40ff89b3055e3a2a05ecd431e523c746ce81ed010e481c05e4b9f9a8637ac9178d9c87d30fa40fe80dd00962f2437386ef0eea1cc41ad8f1a8dfb34cc0bf8dde86b70d2c1ad8372846b08d40238d111b823a1472a8e7102721f240fe80d921a908de6248cd1173d06ae37e8237027606ac39287270e2e40f497d812a8b03304461a8c1f01ba160260fcc1b091e2a1c63f42379be6149411b46fd99e6307c68142378dfa08da60fc13b03c703f40f1812a979f307c61f40919986024258ec49f19591f4e6128c45181646bc5e740a9998a3102048c0a9040a02442518f3e8123334c6338cd30152137426f860501de479c58e809122ce43149dc83b10fa5334e05484dd184e181407791e7163a0f6c2018cc5195524d65138f42815302a42708935153e42346134a9f97e62a7ca0049358152128c2708935211a319a49ac0a90946319c26f80a9094624d4660c4dd0c0a320c074916708ae43144478f42926b181405484a309be2b8c5fd830923a6202463440a9984e02a4270908c90c7386c6ce81991c9d02a661384e109ba137c0548cd302d60bec19083451f26500466090c5126a202407490ed10c64eda669c0a909be334c23b8f191e823a0470b8ed91a7e392c1ca81fd002d334e27084dd182a312466090c5126902a630284a119a2334c4308c41280202a2669c60519a22fcc0544cd1880a320a65ec5d727b932860838fc497f74294332844d197a30724a2d1c70e1b1c34096c717025924ee8d78d9c8f870ebc36e84770c0a13143e18bfb1942175c62084a1094a31244a28418926b24ec49a8b1e99830e9c3028b1d183a500407480a8997b1b14074930e99773c1c70b819f1b312a1e5438cb98946319a440c881058524f64a0893d128532d65f3851c927b495c49e465987de19623bfc1410efd0b560a182d4825f04ec097489b8b82226a659c14f2a6532c62de947a995f0b741ba412d827204b2538c1552a890a76104829c840308045384887809a221a597c5df29fd2c56597841f162932566a082231d61307e64a8191183d1fae499894312721fac4964c81990205aa655d2f3015d30665f98c18995339cc96e8e7081532d540544091812202ba653c6b12a6e0172652d0a50169328e4638f329943167c2d883ea993f199487886c509164bf42cd8541081d325e4478b1e9927094c2b3835299230e9c642c0f308a90b3e6f18ea91dce0b3c7084c719bd231c477740a99d0202a476c4c8381d25482640c6b522ad31fe3e487170e4a2e025ffcf1d17fe3b4263ac65f0d4131c61458eb0975b036c5d64c679e66476c76d47ad8c0650bc9be45498f5a15222b5cf490ad63e749134b1780f207424a2cc67128a25048d1893a958f2c5c5634c6f9faa31b67eb88ba98cf482c6334c6b81be03446c949ff98d627fc6dd81771b5927fe635818113fd31ae6e88e5f02e638da634c943128a54344a04c679a76391c0ba8e7c98b3446c1834b6d875e1d141f149f3a6ea2db24f3c8751fc1278690b860e93ab27cc4ea89f113ce244c4f041d784ee075a624cc491d05314e07490ec989339340c68e1897e73a0469f81751c952b1e5638b1894e731b4624488d87aa2232162c637058900265f98008941f2f9c44741118222474a506ca7314bd28265078a0d24ae282261dc0d901b63b52037c06f1cc930a66388c06979b41bc5d7c92718a636c25cacf1d077a350a5c7ccf302fe368a5aacb55171d229e0c1818119dd2226295844c815302a470b4525828204ec6d143e9872a0e3c78643b1914e39321afce4b1bce) (ReplayFast.packedGroup 6 0x1c6e330863f1ee1057e2e5815e8e2f16dc97994b88df70b7c16e80828d7b0c4c18c895e8d4b193c8a946a18eb61ba43b945ef8bde39f22c5c1f90b1517be79785151e6d127624e896e8bd3359c0cf8dfa8b4316842d4861a87d317d421b83e9210d170e6f48d4102fe3a0a2bbce4d1a8205e46f4456da0522f4c94a82be8a8b23344bf435b8ba21b12048c35b065e024228ec5f5043912be0fe81f503de3a1a252c5d70a9d1276197922b1eba465224dc0e90d49064e24d81950326361224dce09032e354a245c3a70c3911d619586bc8847078415f42978ba60a5a20cc021003e0134027816914de2edc40543e9a6b6104a1bcc76326a90d6e4fb832d13c90b568b48a92852f0fb430d427d8eaa0b5211bc23d0df5057e2e18a5e8153461469f409186622a1202ecafd14660cac54e4043a0ea241a01dc04300761d3c29e853f06120cd419c938f199e15dc048805d1985024600180390a7a14fc2478c5d190e310c6678cb703f2051c0d88b6708520d6c58e8cca80bb18149c784c508360e9c3ab91ed08e6429429e853f102e12bc0af403b8152010c11b827d007608dc054832302d61ac433284a100ba010c85293c90672137c048846f21a2459c14b4237808602a485293c906460ce427084dd007602441f4847308de0de4868826311de08da1f4d0a50cca116c26e86c5193e166c2d08ca7094a103a1bcc0a9008642949e4803b06460ce426f809108e611bc8689167046e039c8768297852e41bc4938be717ed0a5e26f888f18962e541bc4237a2ce138426f84dd0822129c0b583b1046d06ae5c78dfc807702a4021803b04fa00ec0d5849f0942128c24d80a90d62024402183390d8232047d0805d09be13ec23793c9220643443588335176a08ec14b8bc1144e201473b427d8cca138426e849f0942128c24d86b1066a1b142cd88e304fa0afc2b3886d0a890a5e10382968357143401d40c78356373a01dc03b0152199422d84dd0122010c19c8323214a43c49e480c70d1e329a063c48b19460d9c9ed897a8077494c02180a909f64f2423784730672138426e8091066a0c9c19190d1202a328c01d84a9018e098c47783e8818f11cc19c816b1ebe2f045e5403b812202a427d8473008618141938ca306464f2419c866509c2116c26f84dd0612130c4368c8117962634063803b155650cc4674415a13e091a1f4c80913f634dc73c8de31dce17bc75443799e6a34dc73c8de302fe223a1aac4fd17e50a6e1bc802e846f0d5411b8c96825f09347af40c78f922c542108b068153024402183350672031c26e84e101524f24097804d11d221b487684fd1d023cc47838e4b17e606445f6412f87de123c27e8e811e0e34fc6cc8197261a1f3c3838a9f0e3604bc70b40a98086031c26f84e109ba0ce419a83b905360134474886d22ce431490590ed07d211cc05487c287d3312c5b38a27111e069c837429b818e0ebc02184df08b60ce404884c50536459c1f484a30942127c42a8901082624f4620841918290fa606384df01220a6c8b383af00860ce42628411082a202425285a7291e24f4620937518290a6e1dc8043018e1b7426f845b07de0ce40488309091e11bc23883e90946128424f8c8110aa239c3a28ca918d2153c5f3829a87d30ebc1f7848f082210544049117094e12942cd854f190206be513829a818f010c19c8335012206bc9e483e911d2013426e84e110da031c04c84fd18310fa602181af27920ce404883e9094214343598c4109fa17a21f4cba5101227ec73c8f31098a11cc6f188fd17320a143f541af89ba010c0d7804d1ebe13844364373846e41ba167c1911e1106be0218339066a024430281af0936128c250849f07d21acc7c290290dbe1064a4780ed04da07ac1038c41047613142478977059e0dcc26f8a0888334dd4640847507d90fa628681ae86e743f4210842306e6509a0d7c04306720cd404883e9091e21547418f331e1238646358c21025e1c5c39281af084228121f4c043094e0ce4048880929fa281214dce1b1d0a24ec72742358b7a4ba4912409189c2010c1d38091066a03d414d409189463cfc2548091093a11c464040bf8c6e0b02048c60500860e9c8f690a5046a02fc3028043074e120419c825906120fa40ac809087d3010c1d3823501ea2f140218335057d024636e841b0c0a131460a83e919a208ec048894287d3312499e4235817e181425184a717f608d2054c4a9015108d602183a7017e181424091ed01ea08d419483e907d709ec62c43e98d6a12a41f4827b08cd0fa61d783eb060b168c7f0423582a62f14254942a817f181402183a723da13ec3028043074e47b43ab848106720ee407a841b0612131426f84e108e62f142b690c5046902462de86bf0fe21fcc3d986eb0c1e145c2f08a248087010c05f86052aba0e9c04887570a7a14fc2a1865b064e07546679529141902fe04880430c7655741d384730c0a1d5c4c580030a7a14fc3198309098a0c141f48ccf176202fc1ca84190a3a1a846214419981247f45f743e98c0a55741d3875708de16942d6848f094629f4443921108320ee46488c79199e310c5f78cad02820fa2182c605008655741d380910eae262c29e853f0612131426f8473102e0c1428e8cce902f14f429f888f199d1f262148b148473426411c823d1ae91dbe89286be8e73))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216a0e9ca71068902560b5850d0a16025489c8a7101d650fc42291852632446c84383af004e073c2a886b10bb23e5c0e985b70c060d4a2a8d20b065229446538c8f191a360c71d8e0720f60f8497981990c06275204ac50d06860ca46778c6b241605ac66f92ab016a02cc9c68029004e009404b8095182a01e40e7807b06521ac4285850d02d61b04361845b10e21544608889f16b62d4c24f84a30ce64df411d86cc99df1474843938c99db289c34a8b5a99d704d40158109247d33a622d812521d212fa61fc40b187d339e22d8988987f1a3c61f82c290ef21dc86d417989fa29440bc498986f62622672ccf508fa4ff2671c40b269d27de20188fc8d9b28cc4f289ed0d9a27da670c025110115fe23f8fa50afe0b2256acad5154532a66548f2c800b07cc0024cdfa14a0ca266ec3371799335e23c8ab299ab13f45288efc99a7294455141f783ee07fc75946fd8dfa39c2668ccd128a638aa668c1770306340a660ce5b198238ca1c2c385180933060ba8d2091031a3c4404cb7996e4dd40634cb9a9122e22063c0c71cb532de84a8e5a970b4db465a41d3999e2e140e94c6198c205ec7154cb580de229e4538d11030a3702488c45b073e0e8c25c862f122132ae0bb8db09953181c79e4ca79bce392c0bd8efc94e70ef45394ca3847242ba622ca6304ba2a525f1c6b108f211cca9b8be297e32fc4612817318892ece5d98c44993f17b412142379db2366469f82371e0d2f1e11c8ecd1d6e08fc6bd4073978e385c7768f3900e63d0264bc4fd280132465288c1c990708e43814c7f9be605d46794bb3984a05d45d94c79871a0e4c7864c6ba14a2fea634c0ed18d12ac622d8ab098ab31540bd817d19d931a652093ca97c712845f146358c6a44c2039c69500e5312e34a9310987f192425f4b43870a22121a9c68f06a529fe35a93fe90df08f486d44bb8976014c43746358c5e18d425e41799a4a05e471b4903920630fc79583951e1d240e1cb8c4a8eff1dfc4818c6894a329fc5288b42894b39742528e3498d3395c631c143028e36e2625c39107323c5261fc39307363c42617c047008a353a583cba1185d12960ba8d22838712940e149058a2a241257ecb0715f90fb623d83ec95633ecc23984bc955f0e5c15d4aab955e144c5558ab0983f11fc60f4a4181da29020bcc1791ba130866e78e3302f2348260ecc1d1c75307e0aa90de983b317c6eb455583de155260cc5071dfd305e8e88a92980719f41708c7494770c7451d4c01865a0de4a39423584ba08d23c5c78b28712fde332835a976b291469f4aa7a30a2fec60a4a7f94a22ed45534a51862e0c3418d8a50948b2fdc53347f994fe1fe418d8a448a9316ec2a44bfb81664e8405a4bf9a3c60b0a5fbc0a716252fb634694e89797467c9128a6095bb467c8cc918f14ad2ade8cc91431575219632f886494ff2b7418b8a7e94bb2adc18b8a5c947b0c7418d8a3c95b7193c56d865717192f26a00927b17e508b62e0825d041a08b25e0d13d16192ede7328d2902ea38ea5c4cd3f1dfa06146f34b6f96de2e225dac30d0622290a5d7c63d09111a5e327869689333e8c24c9190973f53e45cecfc723312e664338fbc87073e641c14b95883e2cba5c7cb4d0b9243145864b67a4ca172c5304b43862a2a8244fd0a506ce227a100c201055517ee2fd93c08933049c24c478f81aa1e3c8d44b1fa7760b2258ec57d22f1030633f85fd01812c563fe94388abb18ec2ae41e78d1a079ca154b07960e05dc0bd8dbe960f36bc0c08e2895fb38e45fc8e6295f305642c24acb856a093a561d3bf210d2ace35a8c02954b2f7c6174aa39bae39940b98e3a953b50ec52f4a87a12e395246fc4731e7d236646f8e4c918b23644624a85817a3952443c8871df9236646c8d0f030233aa53ec4731df921e643c8c0702ea30aa4f3c9e70b5e279c323830690cb21949244a6fa9ea51b2157c85d055e3a6c0fa8ec4949b2d1c5b39282949702d4520c3e11955218e61a8863185528fe7838e171dda3b640e58e4a941f0c1c1944a0d8d120cfc160820310b1259673d89651c89279e32f89e724910abe0fe82ae9413000c1ab8ab288bb11747f9455d8c66191c322855c88ab08240e7407f80fe01dc22a49fb93f6275c0cd8d5491ab235474142cf859e3a0a044c089011e33624fdc19d13ad24ee49d8c1693af361c71e81991c151a8e24283a322650b1634182c50d45263606c80d319a9262e4c5819129ad262e71e81971ab525de133937292e7168c835496fa7ae009c9c849679c5635a40ce8e6e92cb384c1b08d38928749c4226493d9e12065470c493b93ae0c2c18c89f88f1715f43c5419383263004735493591f60cf2495c3d32931249e3419340920f249c48383191495249e5618aa3062628fa483ca6b06162be247ec0ef271a446c8e748f59e72385c24a8f24888346f47b1443b887611047cf48ef8a163cfa474d3750685239e24a89b2890718f424148cf92e6259c1858956919b25bc4e5831312a51516463854491933bf474081831a7d221e74081811bcd205e520896e901718bc9a348059482293418b8aa48fd716f42e089568f9f274c3fc89588f932b544b289cb061e25ba048c8c9294902360f382be80bb024402e408b811a022c3df42b98cda0ae23e1c20701051c9656587248ee724ac3abc33112b5) (ReplayFast.packedGroup 6 0x29fa126d39900020c8ca0084fd218a07540c982f904be0a6c19a824d28460cce343845b10b60fb436f427da05217fc28283af08261b7c67c889e849b13f400086b50a1614341308cb708b60ebc01d827d0f724dcc126935b0816041c1ee8743091109f63bf8b9b07ea00dc02a852518fa07dc1cc8be70de2370486e827d1ca50a6e0008c2904c3062450c425fa7320004191940109fa43140ea819305da4dfc1eb83cb14fe100c286850923ae1b3c81485f905362d547e78a85047231f425783330ece1d24130825f17ce542a1d4cb4710aa0e165108a232a1a28921b3d4e7026a0d148b488fa8327000417d83230d6a0d9c7d981011f2249ec10987b902d202849b485d309fa064c509834524e254221b3c00105f60c8c35a87bb26c2325a1a9ca2704fd0b365518c611956370201ec03d0ad90b267378ddd02e638fa04bc3570006025c12a403d85ba1a2401e4297829e33aa11bc3d90899082e2018c84835f32ec11b40978942119a03cc70f121900ae25183528033123c287400980f201f48e2400182d60004004833b066a074c000800904160cd419d80ed012e1acc814802b015e02d4013939100324e7c85989190c5e3e1200cd20b016a446c0b58a5100322a940bcd3610f7500660b589ff09fa3d9c1ef83d902f208ec00c83bf094612cc1d4417995fa289c56a402b9f6643940158103052d025e00080ed00120cd419d816b0a1a02bc88d80b5004e007c01290e513fe0f8404b86b1216618cc63488830c06246204bc16b19a5002600081af227203c44228c57012e06bc00080f1146a211419c8ff702f200240b5850d0a163244852936719ce32441758c1d29f6201462a8ac70852293204bc1af000203c4422913918ae06bc00080f1108a0ce489c8179001205ac28680af223602d41368027012e180c9c885510d6242cc2ec86330b6d0a6e36e9429117e1202132c03b022106be0bc816b179a0d0400080ed194905e6000817901e210c20bccfb30ada0d040bc816b17e6142c286845b1f660d041948be313121ac40008179001205ac361829b04ca180c23e90d1091e0fbc660896504fe293434a838516b630f411d81ae8537142c7d98001001223ec092802d0042338213fcd431d0a05d4727417998d60ca204ac4a51536060c0bb8cfc80130004004809504fe0ce40bc94570f7509fe0b58009179a0256109800104d602bc05a85d3012a0ce413f86b113aa1b1a13fc33914a2323c19c826b015e02d42e98c8d25e5025613580b50ba602bc109834106521ac42b292f28013000413382691f660024194925d077e143422d835317c62622007ccf5075e33e41f44009800209ac218821304fe3ecc05780b5241631ac01380250ba60ca45289391024a30bc09b8159191e18149798003001e31342ae955317d2322c62889c10b1500060b580950012000466e829b0002002404a816b0f221d14a1f429b8002002404a816b179a2534a1f400180124394081802b1f66000414bc2dd077e1a3c01ec859059100060048001066e00f4872845f004a00840168fb3012a142c14b86b10cca2f8c5a1850b0a1a05ac43c8a1919c608ea14bc329000300f400490e5020600840ab8fb3012a0a5c89c8ff7287e03cc1df868f0592000414d86b1183e48a214dd0e5005611543034297812a09fe0b581d399a22eda01ec009012a05ac01e81d3042717cc2fa850c83a70ca42e88616807b4394010803d00f2111c92e850d129a10ec28e84fd126100f6872802102ae3ecca1f893108e611fc23e86c709fa33942e98297088614242868b990d0e33a2004c09502d6115c03c8077019a00241b38a03065200f45e680f301ca556c0b5886316b640a48b486b10e063084a7d805503f6508c5e9827f0dba12cc5d490a515560d7c16686c110ee203c641403d812a115c0048367141a03cc072850b0a1a019c0b5873910c6074c02e803d04a61eb4109827f0535283604a800910e1280e0b583470e8b03cc431880518390d9e22b8baf0652174484187ba8013115c03b807900f602540b58fb311320494016802b08be040c61f8745065242943328a0d1f1631cc7e88367068a03cc07291690ce647741c08008931f263c50140098d1600246518bff1856289c5394ca396b6328c4f24a0d88ae01dc0928025005a3ecc03388810a151d1661f845700ee0494081802b012a0d1c07980e519be2834286850b19aa1ac492286650b3a12ac3a24cdf81e601dc03c8899214a181e5288ecb1e021c4477c860714c130fe22b8077024a040c22f8fb300f62ebc19485d10cca420c1ad85090a1a11cc3438f8b19d12ebe22b8347129b03cc30e4447888e174c2d0894d052d05e6930816b02f1115e66f88452272315c22b430d862e0c345274457975e025466f8ff7108a28d46788cef08ae14342858c3f02d61a2c0b58863143133be04a90a519dd33c604a8baf0a1a337c51a8cef108a142c28e83fd08b64d3a677c16b0652324266fcbaf012a21c25d7c4310689227e3178bae90e305ac5e641d38c06100c431805c812b05ac04a86b303a6482c4388329113e0cdc66f80ef24ba1a2436f8c110b4a286411d86650da9337e4388ca5994a0ca24eac63325e5227e04a8345227203ac4228c5690e30cfc1a186cd81d650fa0e9cfb3012a074c87290290056040c8b493bb0d120b22339c6872ab2)) (q (ReplayFast.packedGroup 6 0x213c905850d13ee08ec199950908ee2be45b640a185be000419380a127920d52050c001057a0066050800100321acc1ba8353279203b452083030c0209b41398b9286a70004190837502d60284a9c80190d66482c336835306060d1436a823b182228621bacc1500320284000832127ce041c42043538032028400080b500ee2e8c420401980020c840b58bf100310c16347850a84f3173c2e98bab0c39025e2d585b30b46000404b93bf04f20af614f834484f3025c88d8077000209e45d18001108209e613c8097223601dc2d585b30b464fcc47e920b277e0004190866d060a0d4c36a810b0b6a16ac2d985a304e60ae415e82ab049e1c5a1a9c5ab0b66168c9f9866d269618f4933430580ee16d42d5858508264e0213cc097223601dc00082791746000404b884104f3168c2d585b311fa16d49f983e32236019c90592f3000219b4286841329da09e4255850a85bf4e4c00040978b66000404b80a1109e2102050c001064221c204bc5b300020066331850a8003025c00c85af0c8e0004183920b0c761694323853f0a86550c9ba8fcb00c1025e00080971e9a0284191800081430d4c04b800122fe000400c8097014203ac1f540a1812e000400c80a101da0faa050c00101420d1416f92f708fe142c231919c85bf0dd4182830900320004905809705920e1405083d9202e304416f438592ce065c0c88d5c86eb028400c8305012e000496d8fe0814302841a9c0971e9a0002182c0010032025c13e40a18002028404b917e860717cc2e988fd277e186a13ed407016502860008097060a000435a8019012e482c553850d13ee1dac05083af06120f8c13e8a711fee44e407593231ff2316213ecc151f6611dca8483a88143174c2fa8ac2812f00649a280190002025c19188e8812f025c00c8bfd2052024c344916905ba0c0a04bc27d0142006400086b5241609ec9d6937521724ee41a1830905f60ccc04b8fc5079e14342858261020e043c204868f007612fa199c385168d025e184807700f6000435a950909e6161404b803b16da2d6c5188a33173e282a181c7e702d109f600c809324163fd442a40a1803249749d69375210e143200cc0a10c8e006400085af060d064e5d88c4302ea308a050c01900023d3413e91390032000410c833701423ecc0aa812505060c1c10a8072814309f400c83390142064c0008323066e0c2489c8ff70432405c8bf807310f6218c16fcb5b146228cc4ed941f13c909f600c800101421ad413e83030f220c0431b863f0506437c8728934853711fc86f427d8142064c000832300322f347d982190d6a405c7f085a304fa0d141ba807284fb2fcc5e682df08fe437c23e868d0a9e0d4c14d419383263ecc00c827d08620394345427d83263ecc00c8c4e8327006400081931e99082e078826c83270064000819304320cdc19c91391fee028480b807310f60d7c4318188832700645e640a1a4ba000400c8f4d003200040508ff722720ce419b8219202e3f84039887b12e5028600083230142082c19a81928417000400c8219068a09a41338bcd1f6601ca0c9c50d210e13f2050c01917e5018658f82c280b302840b440198032191c2d7800105fe0c8c35a805909fa28242d2863b07721b7c001850d0a160fbc1fe848f25ba32b202cc0592912018202cc79f0ab90066000801904fa44e402c8fc10a1a142c8b38f531ec61a3c3f391bc80b3000400c805904fa0ccc0c991391fee522484484fd0796082c0788869036e23ec9a990e30a1a18dc32483df07650f2e0ad908d1ec60efc038847b10fd0cce19992728417006419f41af94ba0c6c51d4193a7323f9c84486b50426064c2e9820b26d2143401783af07660a0c93981ae86671ee414190e284fb000400c805904fa0f2c19943df87ba12221e5cf5311f63e4c65a433380320d0a13ed3991fce422435a82130326174c9b4802f05060bfc2da834312ee06bc105c5d320524d7400787ba835f1434285843719ea06bca3641939fd213f20bcc0f31f1d01ce15f927f03d1016600c8cb911920066000832305f60be403994891fee44e419c833702f2006427e9399218a073c157803703260164814833318e64774a10850904fa1b6c128927280b300047fb84fd03264e6489c948905f21ad4286850b04c20ebc8b3803b185630d461d814504160f2c0f488490d1e016465982c28797123c4618c1b096a0b02105cba9120606be23d84aa8327082c12f401980e6000400c80e5146a32cc19b948905f22fe200cc17900e60cdc19c8019032606bc6138b5b049b3bb479c86951e8106be19b81931fee522410591e30dbd064e7fb800105f2064a00cc17900e60cdc19c8ff72912000417c82fb0d6a3c1c77681af1e7209340a580551bce34fc76c8d991e6200d45de81fb047a0e5c807854b10de1e741f7842100321352126d367190a0ebc4958484835f3fdc0c9d2f123ba1284161417980020bec19186b5032605e427e419380e60ce40c9937f0c39064e3028073066e0ce489c894d273221140e78a8f035d01ce00082f9032609340808f931f221ee40b480a100e611fc1a288fb22d21ad4285850d0956212430189ad082501ce1268f9302021ee493d8f912732064c03e81cf026e0d1447d91691f66142c42a848f00e50a6e5ad8a29145a27b451489db2a2e28c212fc3d70796) (ReplayFast.packedGroup 6 0x70a07fc3a71221032606e870a8177052c6314045808a1bca057c0d10175028e0e087d680bf0e3442f404393e627fa004c5cb0fed000e661800300ce01a4004805f01fd00260018067003e002423980af0831002600180090192019c00f80af0146010a07fc0032a7a014c028804f0a7e32fc604907515a632b2064cb7100a6013c31d86450a7a14fc26186b70ac6236c46888d30ae2331a051c009000601a4033806b00da2dc42d78647000e0a4417f816e808754f45b88053009e14f429f881d107620c4419857115990026001805300a2013c31d86450a7e002426180430a56158c40c40438006002429a847309ea4aac20c40098a42000c28f95530012557402980510e9e010a004d53d16e2014c027853d0a7e235c485891b20962b32001cccb0146000c078884303b5000e00480a3032611cc07f80028013028c5b880090192191c00080ff0e9e0a9a07fc193255203fc064953906a503fe07f80c90b3a18cc7aa81930192094c16f41938326028c06495390e9e0d4a0b6c0f502d9064e00480a3019203fc5b886470a7a150c000928d055903260518339014600245b8800701920cd423980038e9e2dc400183570a7a270482689ba8193064c0648173864605aa0b6c3a702d9032606480a32a7218ec320817304d2099c217885702a64d94435419381460324a9c800900060d5c0b984fd19ea1eea064c00916e2001c06440a38412064c0d880a3067e4aa415e40a383620a7400484730b3a169430b8b712aba2d6c4e092a903962dc405180010c7603ac421934a84a7002425b8252860b2bbc4a8831313890a760c981b1001211cc051834725520a7415ed53903950a762ce85a50c2e14f4aae8c0516d22dac534831d06a9094e50484fc8413064c95141b1885e08240ae80090b4a16740d8908d0c3106c60c980090362191c29e8543060a0752104c193068506c65b88647055a000444b8c771916316c8d08221128d064e0048b71000e028e5b885a50b3a185c94b4009801214846654009801211cc00480a30a5a16942ce861502e72dc40c99296814705cc2d280090a5a16748fa9505014505ce0048473001216942ce81730362185428f852d26ea2dc415e8332836305cc004852d0b4a16748fa83472aba18cc7aa85af0c8e08241568c8d1ec61f220b9c00908e616bc32381730e9e4f249ba8335055613e45074173801214b41a280092aba000c1ab8c470b4a16748fa863b0dca14b428985af0a7e150c14e920b04a64eec5c38bbf02e613d49d641738b5e191c183805d18622f84609817303610cce44b8cc6860b08247cd400989ee0022051cb71252d00262d7839500120c1421780a302af3d8c0b540a39f66222c31d85ad0b5e191c05182d706ea4b341604009872a002431d864702ae0cec16141578666055a1cac00909ea4612182c009066e0ce40ab4009860a00242178fb306ea1d3c00c4305860a002421789c925520d4a1bacfb305ae055a182c009085e12dc5b885a50b3a185494b82df988632340bb8c2281ff2dc4064c5a50b3a03fa004c7650a2614d4004842f06ea1d3c19a82df0192326c5d289c9029a463424784b3060a000c01c8cbf18ba554464340c9801210bc1ba83350a6a27242d685af1116028c0739525292603221bac5af0c8e055c14f92f5141d002621784f50011055e5b885a50b3a186caaf400996e218ec2d286450c8216749e487b70c3655745ad89c1053e055c44e80090afd0d560018c4d0a8e322a021c00306ae14f429f904d00850d4e001853d191a333c5d888c118b90cce10481ca8363000c01c81b1028241220e5c00306ae14f40e54305860a4b345f5420980060d5c2ce8543041219aa16fc2df17a230e2182c04b008a2f0a181c6ef0e62154a16fc14b029230b215ecaa517be30340bd8bd485232e845838b9702fa30320fbc001000e45aa005cfa700160afc346940283a305ac8de8f6a839b0c4418e89f880330b5c00540078032150c29e8007057a211489c80eb03a214f400183570672072e826952914bd064e6218bef02e605fc61193751761001e00c800300720d5c31d85a50c8e14f429f830900020a1419381cb03260cd43a786df05560a446218ccf190e317482681b116de0e540fb8147000e2ad435f81cd19861fa439784731e961e844e0901b0b11064e00c863b0b4a1b7c0e5800106420c9c00c830905be330ca9c816b03250b7e29e853f052255746678b5b16a62dbc5368671116d0af600080190c764d2a0e5ca7500330004142801904fe169c2d886b306720cdc4308c25193a31ec64481cb18162114562850d01ca03cc2598412853328d425f427f8032000419b827f052f1a3c15c84ad1f4d09fe00c850b20520cdc000913922d22104344829684db217496942239a5e3a8c1118ecc824348048ef841681db101c2fa840526b6186a050c4b5095a20e204bcf030a2a3c1200cc01905be028404b8cc5000211f4091847302421acc31c85b10b3e0a7c9c080ed26760d1493b942b178a10cc1f3920b120103b61f78ac5091e190c31c84bf08161f4a04bc0010cda006414c80ed08da192c23980a105be0a7c04b884f04da40a442d86db22760f3c2db85d30bae09fc6278cc119da2592136c01900020a64076846d000219b4182864a81db000400c80a105be025c1938309109e2104286936117e6))) (q (q (ReplayFast.packedGroup 6 0x1fc43c288130fd23d2c1ef81ab05be50e436b43df86422fd465a43cfa31e431c18e864f14c50f2e00182fb88f611ac924418ba7c22bd201ec18b24ba00f2155d3ad0555062e29a818b1f6a0bec27f83a913510ec60018351134e1a943b98267200a0d0c2cf858085f7062c4d4803d03163ed417d8382875326ac4d3864f130e53e43fd86e9218e25e21c1c9ab06a20d643b986a5134d0d462e585c912950c5e2d185ab0c290bee01e818b1f6a14441d4831706120bea18bc97d1356269c99685ed0bce256c10f89a2839b1af44a4830f128d062e0c58fb5007a14d427f835107620ecc4ef81cd062e0e0c4f843b3863a27621d8ca1f143a286c1d5cb9f14090d4629a909b09fe0d441d583b3079619c45948a6516220c5c18885cd075a2af457a83b129690f2e0018a7b05ee0c5c35a866315b10ece18e83b30c9e296c52a94f91f8e431a1d9c31d14c50eae1d58b610ce22c4459483ad14ca17341d88359152d0ec610691770ffe52ac9f48b4f246e2d5a1d5c3ab173e2b743f48f4b1f02296c8b8901b1ee62a345918bed15cd0eae58783590b922c9c2f583ad152a298c10683ab29b6188431187c487571fc43f48f571e96189c8bb43518a6a0d443fc8b65000619b422d919d07950d4684d84ff16c62d943278b2b162617241d686bb0fe2299c1a8835915310d4610694ab27d2520a155c7b7016602d41d8802500ee04d2137c23b0daa0d12114c7fb0dd22ada0c5cfb5007a08a40b585350a224b640c583aa80630cbc018418ba356062c13782ab14390bde57f831114f50aae3368b1116c22bd459f8a65014e19c43b08f831ee609cc08985ed0bce1d742448a9716ae1e5422c849884df09bc4fa89d91226278c16b8b0084df09bc3db80b500ee04d411d426f87662f320c5cb6507960d443f887e90fe61cf47c0872314ce0f2c57b8b13148a2c0c107818b05ee3d64089826f038a0b5c1554351a0fe0d4452f85cd16350f2e18e8a528757294419482cd17f62eda1a9ca1704ae278a1a8c6bb20fe193c5bd4229807a0f2c114803d275a287430e83512732099c134833516ca01cc9d18fcf06622a5a1a8c5350a220bee1d58f62845300f41e58351007a3ed41d49399275a45bc0ea83cf0c3a000c17d83090a6a287c9cc83a90d6a144412c826704d20cd40398107110616e41a987f10e7a08a499685ed13c508a64ee8a2b131e08a44f743cf93b228544fe88ad13d10d4601e8351079714d42888fe10757168c83443a98a6a4b642884351807a3ed49d6916f06a20d66133861c86a314d4288939925b20d4428983590c3a000c17d939903aa1ad41f7860512ee09a419a8ba500e64e8c083877f110616e448183a9066228dc5488a8907562a021d4cbb91a5a1a943cd435980060bec18485350a221ad496c8adb0c3a0964134833500e6041c44185b90d761fc439e8a6716a2291455f8229839208a21a8c3410686539c4bb885485ab16d418341ef934e1d1c4d540c78c9e486c3f787a30fe21ecc2de9257076a2cbc9e793ef009207bc21580c6807b00f45ae803d134a3ed401e8b5b0c9e2c342e4807516be14d450c818915e20c5435d87e91f021df416a40758b922d6c32790c70fd23d2c50c867122ee2a4c352901b065e2d4c12b8af0807b3ed401e89a9134e25e4327921b0fe21e343de828f135614d42818501130e26543f18075296e268a147c747134d06f6327921b0fde1e8c3f887b30b7a1aac2ef857524ae0ed459793cf27de124426781f10379031e0a58aae807b3ed42898535007a23b45888a1d16c223c42df80c7091e140427f8b65165250e420f87ff1cf23cb478987b3034606941c982bb0b0e4f8a063cb61143a2c4429a8b3f06a214445b294390ffe1cf40638af510422992063ca1d162214d41c183b3157a094c147918d020e539c7f68fc5068a031c53283090dfa22e412c80a7051608a21a8c5031652107c1d683590fb90a3e001825310aa0d443db840d080e117c65a848914fe19a42ed403d800614d47da85bd007a140427f8367051e05ac1d483cb070a313c3db8bb3109e094a1e5c6a50fb62bca1d4c16b07522bdc5818e4286cf286c3a38a1e851f1ad4a7183670d5219343348a3d0bb6094c001921b0fd23d2c2de8fe7076e4eb45cd8cb51f9e29fc2ee83a9200e4cb4198828f04ae2a521d4cb13083e2caa1b3c003109e0ea201ec5bd0a6a0f2c281803d02d60f7c50d89fd140a193c1d6841f243639e472187f102ea4a6201ed029007a286c4fe8a05172a285a01ed3b30766094c13d803d020e0d9a1e5c5bd079605ac1e785e107be286c4fa831526590f7e1d98252879f05ac5b18a1f16262bdc32783151606486c7218e410fe60ef4391818b0226094a1e5c3cb29c60b7e2f085bd147a2f2c99687e905be2cf21e5c3cb0357287c1298a1f148a4eb46888d2f032e065466c94eb03550f2e50f83b3a7460ea642a8c4f072b04043dc4383a3560c840e8928a86eb31b480d43559ebe000c073841486a743e483f89ea86a30d443dc885486a32f343db823a86670c6c5cf42df9e9650da164c5a30cd50af60fe874a855b3044153d3c917990a76338899885230a444c58e27033a359a148c98b1cd9094e5e682c90f6e0e12104c0032491076e4718880839717b460041c394de10420e0c351070506c60b189fa832713bc278416f8c6e) (ReplayFast.packedGroup 6 0x2c0432c8a9683272874a3e81a5032504ce20d8439087a10fc5ae86fb0bc216fca1c8f45242501d65b2803d802201d401e8445087a04cc8af83a88267004403a803d087a14848af81ab0266068c666841911b23a0c7268fb302ee31241d541a3a2be286c13a8af3065e059471e4133888a11242258b631626287c32785c903462bdc18a86bb0fd23e043be81331531068e21e8b2b088a2c4c1d685c90836068c55f94c10fe21e1452283c483571124225822902d504ce37d8b00807b04cc0088075088a10f401e89951356261c33c826f0ff6506a0c9cc492746236201ec521087a1114224844b0df606ac0c981bd03de286c502803d13e907be290843d088a112422586fb0356064c0de90d9167a2c9c5798679062a0cbc3bd82f302ca2dca0ded16f202e06f485f82908327064c0b541bd9436281419989e8835743645b141a3864221cc0d541939fce0d141db86110c2612bc1a041338022064c03ac4f500ea068c8af81ee80eb00440d1915f04a606f4153807508b614843478ffb09722ac4099839f08a22244a5180e9179a229c542816b1fce46f4912951306fe480c3f8880913b2285462287b5163a27a2153c1bd002214840d1845b0d1e106425c8861073e22445d941bd802214840d1915f08b6094c21f924b057a01d420d82a70d1e06f425c8ab1199a0ffc24c8bcc857b068c008852109850a9e50d89fd165e285a129c1a30022106c5898b5f04a6457c5b142538c9e2cbc8638b590fe2492c3c28b2b1fba299a0d1c4f503461bd40f7c1ef134906f69b681bd043f041c15341bd8e66026412981688347068c37a83671431068e008821f0346004415e86f5087e10e420d8a1b13fa286432785c90bc206f43f887b30c1e096437d8344857b004421f84390a421bec15e8ccd1892133622188d8857b0d14404869301323fd415f42538202170a10fd47d0a4206946668c490886094a0d1c011043e068a129c135179a00948d841a5834a463439941a581d243320d1c5210836287c5a088f311ee2d7c5898b2b0b7a178c37a8b630c9e33247418f3b2436068c0d284cd0fe21e143c687b30e6a3f7480093e30b2e0af210fc0110a42106c50f8b5f16261bd45b1864f165e431c5ac87f10e7a087c0b58ccd1892110c129421fa9c6087c5228a3d14ce08b454c44c3999a106212fc78d2231000e001825e81db000c07640a18006028214bc003052d09fe001827e801f000c007429b80060a6a25bc0031bb512be0018a7e8957000c52044a58006335a24dc00310c912660018a4a8903000c3bc447b80062aca235c00312850ae600182b888cf000c62044638006320222bc003261511560018a9e888f000c61e410580060412221c003109d10ee0019430885f000c44a442b80061b52213c0030da510660018662882b000c428441380062122204c00309350ace00182b2880f000c98343f580064d6a1f6c00311090fae001926887d3000c44143e780063ffa1f1c00326d10f860019358813b000c04e43df80064d821e7c00310710f2e00192f2848f000c12343c78006472a1d8c00324e10e76001917c8707000c7b7428780060a1a1abc00323390c6e00191ce85f7000c3f642e5800612aa16fc0030b6d0b56001864a855b16f4a3342a782d20264404428f800653c213ac44b089208a20d5c0030892112c41c81ab05c60b9443e422984f61bec347834505820b0c0988bc483570c840d58347244e048c3e1401189ea00420c4c25712b502ee8b8901b0f5650e45bf403d862a2e7a008c03d031202ec147853502d611f41ab925d134a144c13a85e312f2107c1148de31cf20044721428f807a11ec23581890006495213ac503130d08a61d68813083e1e043c383f6831302ec0c486f504ea26ac11483b1135108a611489a884eb1bd40c480bb135226ac1c1827d1351062601e80bb0312000c23d846b233a26a44d5827504fb0a744d2826f0ff6401a13ac29d04de1fec36885ed06b2256a137c6e9134e44fc4bc4229851e269205dc0bb007a08a40b5847d24ba094c130c2ad143108a6001803d08f611ac92a80ba837b486c8638a00818f0c5418e8a4e817714d405d803d018e11f416682a729420ca2063c03d017611f413e8bcc8177000c0b5803d08f611ac05d8229233a3f9c06381bd0a2108a600193ad08f611ac23e83df114e32d41308c810cde082450e8a1f0452401a05dc0bb0a69070e001826e817700f413a8003017600f4235847b233a11ec23580030a2217d435a827b1ede22cc0de8fe105aa168c0768412837b18744bb81c28313000c17d803c818f0e741c092370a8102ee01e80c704ea14d40de80030796062423d846b08fa0d5ca718f6f275a2de4337868d16ca17845b08fcf17361b445dd87ff0ffa2c445ab8abd14ca1ef43d987a3084e194c2af93cf27de02ec4538555078d01d603a8b0c818f031c01e827582d606f623e8252818f031c01e41ab864220f2063c0030a2611ac23d81ab0412031c5868b13161e193c90d87e91e964674a1b8b08818f11ec235847d018e01d45af40c780060f3c3f48f4b037a50dc8ce8f6f167a232c34680c7167106f61e787f10e7a2d8c00188f311ee09d455f919d1ede2d043468a6716b2512c0de4275864209d4a4388c4835711f40c485bd079606ac5898b0f0bc20f7c996831b155906ae1ab8189079e)) (q (ReplayFast.packedGroup 6 0x4db476a8edb1f8a043c0868183068e0b1c0c0869b0d3a0b52163c05307de4d8c490418382f638c49b68ed500a600a405e89391db63f1408783e703020fbc21087bb127d06060bd8e3126da3b540bb8ed700a600a476d846f1da20e449788e0108e637240688579091e127c4d98ed2817b05ec71881771dae3b6423980bd03023b6a0bdc18301ae03440bd41839db205dc76b84731b9200a45ed417b858e34720bbc177005224da0bbcedb098a068402981771a3a2a1c0bd81831d96001c90e83e682ef3b6476d8053030238c460781771d96001ca9c8ed508da31ec2218e01241635ec76d802900a614541cb890511d6123c28585090cfa0fbc1e7878f07722fea0c0c0531f8a243c0878dc903023b2c00383e78cbe0f9a020c3b900810bbe3928b8083c7123c0f14041869201020bdcd1d1caa02f4543818325ea3b2a09ac4050811022602980891daa03cc422408980a6211409a8dc902f60cdc76381431d9a13a4718841b006a053c029807b01ca03ac24c8d7b01123474381819d0e0a24e449983b9077a10a42128ed1127e011484185f510ba153439b417b89d238c47658ecd05de04d46e4817b1e9a25aa274c1351b92053c02995451a3a21140728d7b09d23b1c15a83371f123adc1278ecb047e06144ad44e9829e014caa28d1d108a039489c80db21f6551c09a8dc90596015401a8c7b1db64bc42748ed71d2a2174248c397092113a614b8a0689330fbc4908edb267612cca79405380a63b620f2c45b0d45014e02984eb1dad014e0298e01009e13140f280ba80a73b640298ed50a423b6a029c4e91dae0e5c2768d7b093239540148ed90a2602ec0298ed3092a48244dc44e989d211cc76c44ed809a13a424c8ed908e602ea274c4991caa037c09d80290a26372427480bd035b1c940d644e989d23b5c76c84eb8a3e3b6a274cdc90932395406f80291db213141cb920b017635ec0298ed31242239a267c397137112ae1509280810302040f5837d06922b7a24cced903cb148c76d415187720ef43a68d1c82830ff48834029986e3b6c24c8ed7095638c401485151daa4dfc0a8402989323b5c014848f09663b4c09a8dc9006a133c1c6804b0282079415d44cf81be035c0688ed51a3a365c6bd41e583ca130e2678ec683cb0ad475b81f31db904d663d8442818b03ec968402980523b540a8840526ca45a4288402f869a4702014c4c3026a12640178029018a05466bd81971d99031676b83970a2a054476393a300ee050406283ef08163b4c02581e5099f07fc76e41e581be372401a93bd20920ee43db80bc805f130c09a8077009e3b340c881971c6235ec04c938521da079401744c3820e38c4255c1911d9912667668191080f38c49788eda828331ec0a481470276050476b8ec71c02101c6e442c7a41635ea145c0f9058e0a2c9b54491851622aa243c1b50366020a1e5c5d30bea421c1e590bc858b13bc27382e1009e014416240af832e08f405744658c0617f47d841bb833e06ec97741cd94a20732231c4e909ca219a228c0bb0a6510fe25593c887ff13b427588668023148c28f80108457172c13e873f04550f9e231867d0d02142a1e9c3f70f1a529a1e4c419000108064208689230250ac13982d7274608021d5c64f0ce216521d4cb7d200a428c1f34383a2ea110c420437f8cb620fc1b3c00123a50cce197830f11ba1f2c3f487fb1ec10bde80d8b5285e70cac1988974855740a44d1925d134a0b3c155894f0b820bdca1486dd29b2261c4cf895b0aea14ec179947a85ef0b3c2ba85df129e0aac35782f7107e46048b485ff12b626144b0865304e2226c24887d085ef0fbc1678575129e17042ef853b055646048b4859b12b609748528fbf118e1834179c7cd204e0af2167c65b134d0af6852897885573f044b542a7984a106214ec64908da3e6a005c2d70015031e06382f684fb172c35d403184fa13dc33286c50b363da485290c12472139c3648327230200c414e89fd15c229545858b0f155a2c4c19787ae853b13dc86090a50cca3da4362827d0d920c9c91c859b230200c40b5829d176a131427384f7218242943328f690d8a09f436483272472166c8c0803102d60a74a5689d91492298c52f832f27290a769c693c917f64614608403196be28645788b0d14c22ae40188b4c84fb13dc33286c50b36460427389a71356430491c84c5134a468c4d04275853a267433a89d084df18c4321848684c31784396425f8bea497a0e6c1cd119d094e1e983c905bd003606a83f1001908d605d84db034508a65818af68347068c8e981ef8a3e02ea0dec2cf1c99068e0f780bb0a5613140d184f508e211cc23281bd04520e0c3468a191436495c50b4229845205ac13041ef83de02ec28f81a309ea11cc15585c3045309f44d541ef817614ac0dec4e909ca187a0d5d20b1f9d06960fc8e9e8347139c05d41938bca08d2099d1d1134502ee27b8010807b2e141664011802200f429091d280eb50143e6403d807a26a427a80bb02661bd403a803d0022148450e8b610326112c22481ab0452062c726419396222ca41d685eb08b6106c5ae94390ffe1a3c12f40bb802204cc20d803d00ea1bd421e83ef091e492c50e8b6116222d745ab85bf0aea519c3e68f4b017504ce37a8075007a004429084f516c22c4450e81331652064c22584490df6) (ReplayFast.packedGroup 6 0x1ba47bf85c51026132c181410d932a08bc32f845b130e004c1d685bf1046207c4cf810d08a21e147a587f10eb10c8e19180791f690c8e4d38987083e08bc1d685e30b7e44fc3f8878d0f660fcc30483690aea440c4d1422f9352004e155865b134e0c8c9718987075a107c009891708a5004e20f8987133e11344c3899f045e4f943e68f4b29f2267422d85bf075a107c3c385e30afa004c1f984c506d20dc2226c3ad0bc616fc4df882b105e19c4a7c85570d321ffc14084d109a603743c2878d0f66204c1f9922d0aa6161c87943238cca107c1dc860506461134155850d1e65114e3ff94f913550c8e20f83230d86054430283b91e66222482880ba86470c2432d8987075a178c20f82ab06460c9c878846d090625244af845312d9120e1d685e30b7e120c49b85e3065e47fc2c88a9d0229120e357895912d226fc10785390b322c72236c97112aa2aec4e889bb0d5e083ca08875f286a24da231c59712b5107e20f898688c3175c2094403a3a2546211bc43f080608da22fc4a90d0654ea229c6530afa07242a444518e8e10a42df85e10f4a1f3428b851b0c1e18241cd814901ba07f48c9442f8a5e02ea212c57d15150a0e22f828305a9108615f841da1f60b02209c3af082501362be804d24590de6a1a832f06f1101e1bf82aa87ff10743ec84530a2d0fb60fc880687d70b5ca1582bf0d1e4e8a1f4c35b0be2112430a4201a9b208021f3c5bb0afa19c4139883528710f8e344942a87a70bb4197816502d638fa1e0c6530ce2443217dc5ab0b4603a417d410d877210a41e084fd292d007e00f810c82a3007c0a843cf803e0ffa1e4c01f08c507be00f81ee878f007c228439d803e121a05ec01f0179071e00f81c68023007c0084235803e08d20d1c01f034502ee00f80ba82db007c0b64391803e126a1adc01f17310d1e00f89e685ef007ca2242f3803e1bea177c01f085d0ba600f83ec8597007c43e42c7803e4b7a151c01f10e90a6600f84608517007c4364289803e1f0210ec01f10cd020e00f808280db007c1744069878e0742033c3e302d1003e1e5800e809b19443e8403d8d6a106200fc01f108d008e01e8886803f01a4033801f036e0872010c06d0a15007e10e804d003e00840b48022809f067c6f8404d8a4601340278cba850317844f0426da86e0bda11cc8f90ffd008e026804f004638640cc8e4c844f00a4127823912b50876844804d009e08ea109c5cb091a256a0b3c5e328d50436086828102cd070e139839c837717b47e941838bd602e41e9417f800239320a8c52303dd04563af87ff0c5103b63018fca80db054427d806d0cb603b4155899f0a1a269c4d289ab28721ffc3d98979245a15d48b389a281db1ac432d83c8812f025c737406d8f7601b41fe88a880db116c33286b1022a084c2e8845b0cca18fc363806d1fee0ce489c821d210621ec14c406d8d62174407686650a0a01b413983eb02fe00040e1826712b60bcc0c0ce6f186638fa0bfc50500da05ee000893682a319941ad845b0cca1ac40a891012262498c2ec85d502f50546914815107d6137c01d800716b622bc4e6893f093a254a0bdc54108864d3a0bbc0e5086105463328687292a1b1208ac68f05a90326257843a817b1ac42e883e88113116c143407989be0442036d15f0a1501ae317848280a326c408b4023804601a4036806b00ce2b42011c0891ad233640348021004601ac05e81251a9205fc40a80511b060a340e78d6e80a301e46bf80511aea013c6ab83351b16032401440bd80f20b5c6bf408999b201e46bf8051004202246a490e505420a7c6b78d83044e0cec014824f04722132044c0791afe014419b833b1b0600a412781850472204203cc04f05962382029c04921cd00a60148e550112380402280531c62066c76640539db63b640148e5501123804022805326fe01e2029c0291caa022470081151b9204e4029816b017a3b4c76a838b02a20394905934d24e650fc68e840d228a08547638c3b04a20a2c9408e9482a300a472a80891c0201e40224115817a3b4c0148e55011238040ee839508fa11cc76a8ed11dae24840a888a0817b01140148e550112380442580799af6067c7664045805239540448e01017a3b5c09f804700a601e46e4815514e210c48468d1d019a3b540198397008a3b2c19b8ec7022a049407b8176822b0a14151826c808b014c0148e5500f237245388d1d061201140be95411c61011602980291caa01e46e48a711a3a10c40728d7b010e02f476b8155211a3b541cb80330112380409f89391252011408a82a1098504560148e5500a6055489c889880f300a472a8053017a3b5c0448e0102f63b2c03c8d1d030a24e44948115050a0a24763943f1f1203340728d7b010e06ec9408eb6822b044c49681150e3613244a0407982f63b2c0148e5500a6022470086cd1d8e03e442980790e3105ee0148e550112380407c80bd1dae0cdc763817798963b7205ec0291caa0224700805302ba3b6405e8ec7211a06dc76a80e501d635ec68e84731b9203e4429871d0e124c341638eda817b014c0148e551db211cc6e4815d011238047fb86cd066e3474765818505c22baa014ced9017a38040bb80291dad02f60bb8ed702f6101a014c4731b92060468e80d7017a00a41774181a4163b646bd817b1c6205dc76b81a118f6)))) (q (q (q (ReplayFast.packedGroup 6 0x381c0438e3b01ae033407880e501d600a46c18d29033229f477d813f072e042c1f783f11dee441c77a81090e321c7481e870909264b9412d892e8213021c71d80d7002e03946c18a7d1df600b4703813f0211042e01689251c0d035e00b80d71df9042607e81990251035e2168efe815f06947804087810e005a01fc017007e021ea44810103a1017e297908c807f3bfc00b80871c76035c77b8efd096200b470380fd00be3bd453e8efb072604fc247801702aa323c14d80af0cda00fc1728721052a1e4c56084d681af38ec02f8ef5069600b470380fd14fa3bec1c9813f091e02bc01f81830e321c84398879306ba135c2b88f00815f005c0168e07033210c40728d82810f148c77e4017802e29f477d4017802e3bd402fc47d1df9005e7328eff075a005c1818edf1e0207e40f98e9f09563aea00bc4c5002e042477f805f215254e477e405f805a381c01c805f14263bdc9988828802f39946948efd08e611f477d8ef50726021c71d80af0052005c0fe8f00802f00b400b8e06815f02bc77e8473021642a477d847d1dea0e4c7328d2901ae042477f802d1c0e04ec02380f5025e125477b83fd073e0df417b844f1e020d2476f83b903fe2b7a097c0af010e074c4ca40af9a52021c71d8e65005a381c0c681d301ae04ec0f140879dfa11cc08590a908fa3bd477d847f1a52042477f802d1c0e399409d8c8f02020e546c18829010e04bc0a181411de602bc76580f500ca3bdc1cf82e51f1e1f5422785d30c220ec417e843a828700b47038c1920524e240328ef6825f00b470383fd269204ba0a0ceff1dfa11cc23f8109191e050477b82e5123a424c0fb4141805a0da4a88868103ed04be1f783fd261a1bfc77b410b821200b4085810903a6267a085c3951052284a084ceff03de3bf207dc1411de9031606f80c51df1037606b834d1a51031606b80d1018a34a46c184350f6d031664780dd01ae03447658d291b061edc95283cd07b6091a016c02d1dfd014e62f8e3a809754e462f402d991e014c0a7810b018a3b7c0cb819101f6149c45892d51bae00b407b81090286473477b804b025e3be41c58323029234a407588448293036c957412f894654ec22f8c7481f7014c07d81491a52033c06d80d91b063be47658405025e14a4aa4414980a6052477e40fb9df6323c11f8d290886065c71d8dd701f6031476f814b032209fc77b804b071a0bfa13fc1971c7603ec0628edf02960644998827f00aa0c0c957423f818a3b7c77d814b032e064471d8053029e08fc77b84b304fe4cec9d1802d01ee375c8e08ef9044a0ef477a82ad05ff0c8c957423f818a3b7c77d814b071a00cc025823f201e1c4c0cb8e3b191e470c2218dd6847f03141914197820e11040b540c5991e10ac31b80c50322041c0b591bd05fd06460298c8f0886375c71d8ca718be05260758842818b03146c180531de60ad475d823f12b60cec12740c580a603944218efc80a739941c780530682539c71d8057926e064477940539cca0eb424784a309663bdc02b80531df60e340258e6502923b7c6eb80351df63c0456081ff2325014e02980c5194238ea062c19700ae375c2518efb09663bdc1c6848f071e03120cbcc8f085619b4029805709463bec2598ef7071a012c7328149075a0e3c8548d971dfa360c1ec936d1c76023c0cb836b0051065e7808dd712de0fb474f40539a52128c1c783c52152014c1e18ef280a7015c6eb803509463bec2598ef7071a39940a483ad26fe3bcc15a8d831d76065c04392ef0e0e014c78043c5871e128c77e80bb133d0f0e7328e3b032224da02bcc8f00ae10ac23f8efc875b037c06b80d11df234a46cb8d8280af3b7c2518efb09663bdc1c6848f06063b7c02b8f00871f323c22182cd194232d21c1c691050a000213fc39704fe470477c436b815e3bca102c39b1e01019609f84951dea3c041c78033008e0dac76583ad0aa64a1c3b687690eea08140f685590ab615ec1f78ebb070601921d6c0471e023bd424a813f06d63b2c262838f00660eb43ba879709ae2b042c186e701ae0cec73243ad86d63b2c1c78033040a07b42ac855b0ae215cc1f78ebb23260e0e95d80cf1b050dae1c7803301b207f437786e723261cc43ba85530ae2081209bc137027a020c16e8ede869b03449058d8286473b7c181c1ff1e010ab60258055257a3bda140cc8f01b6033c77c81351b0509fe1c683931dee0d3477a422f8a5e3bf2112cbad2385060e11891f3092a0812086c6b304fe0e0c00040c18d0a504a009c41f130e004c19180c1135218142f185bf021a274432790c70fe21ecc304840312b6534c4ac410d883e261c00980c11352269c086895b03060ab42ba81328307060c4d3410d930e03044d3810d03071f347a594f8821b534c4a740c18dea0c8c4c383ad0bc6107c117810d098a137c1128281132e24e485d862b03061ffc4d780c112b50a067bf862120c9089635583ad0bc616fc4da899d07fe08948328517138e0da431187a90cfe3d243df878d0f66118a086c323021a26aa112c3ad0bc616fc1f987890f0e1e0c37487cd078a1afc307822512b104361178987075a178c20f810d217618ac3ff878d07e60da41408939135e060c33f8f4912b50a062df8679050242ec3ff87b3055a07f41d685e30f1a0fdc06983f306d6012c3c283c30ff6) (ReplayFast.packedGroup 6 0x5a019c671065a2e746b04005a4160012016c18b1439001672580051e0d008e524816513b100161af8bf3198a34fc0be800500460a1414f8443067228fa011c17d000a00cc0aa80e51f6604942188e17004a03dc19c8337008e066c06180451dda07ec06c813d10a61c74807838708460e7200bc023002a037473240158046005400b8c8f005a360c06a80cf01a63be46948ecb1dfe14a401c88ff090900e621f8611046d00b690580231a52036c77c8c8f1dfe10142948ff70811008e01c8513005a381c00b8dd701f204e4011811702320a1477f8001007e123c3954023802a3bec0168e0700463be41cb80171bae04e401a80470e26403c191802d1c0e011c00b8dd7006a04e400a8efb00463be41cb8713201e00e404390a8807f00b470380171bae1c340168e07002e375c09c80f9002a3bec01c851300463be41cb8eff022e046414280010d22018c26b40239dfe00fc0168e07002e375c020882900462b22020c0390a26014c0208ef7073e005477d802d1c0e005c6eb8139008e03cc22783b900a2123c263910706fa3bd41a4808100962b7a028c0390a2603cc00a8efb005a381c00b8dd701f204e4023805b00ae50fc191404180a600fc01c8513002a3bec0168e07002e375c07c8139008e0e3424a8eff00ae019407980411dea014403783b9082e048439882850f32000434884d680df03cc7fb844e80a3005477d802d1c0e12541c680171bae03e409c904f00a2160c7804065802e375c0168e071052008c5744053807e00b400a8efb1c0e014c77b849507de360c00b8dd700ca26cc41480f31dfe00e428980f90272011c02b80411dea07b43bb87750e1e1e5c08b81190706135a02bc03523261a4402b4065802a3bec1c68ef700a70ff477f403f807e3bfa020c3a300a500fe02d8039002a00fc77b804100ca42a200fc09924e605ac7f3801f21c5019600a8efb005a381c24a80171bae04e401a8f01118601c4191405383d6012e191815b0105010600a8efb005a381c2898c8f080a46dc09a8d290746019201fc039002a005c6eb802d1c0e00fc020804b1cca42a49bf8e3b031a2ba2025c039007e102c2898c8f01ca4cc4425940f259e34a48b68e3b0136012c1cf8134809700b470380171bae03e409c8047191e3be477e804b08ca0b7c1ee85410a9a02bc957404b805a381c00b8dd702723bd41de8224808300fc2058513002a3bec0168e07002e375c07c8139091e4af477a81170e261c043b880411df242a4998940f1a52021498b404181d20e7c9998041089d00fe00a804b00a642a201cc0151df6005c0168e070072023c77f84951dee00fc029920b00dd014e00b8dd72662212c029404ba6fe012a01fc02d1b06381c01f801700723bfc0628a1302a2329c9a28b88818b005c0168829110e07bc509408f80b6005477d802d1c0e005c6eb813909aa018e096879680b700541028efa8073016c00a8efb005a381c00b8dd701f204e4023848f1dfe125477b81170e2600e49738cdb01f63be201cc02d1c0e005c6eb80f90272045c38a8793002a3bec03184d90072399456080879e0201c60fe833b1d9500fe0cf8ef2807300b470380171bae03e401c92be802b00b470380171bae04e40068513002a3994062803f035a003400a8017110e054477f403f802a399401cc02d011e381a00ac00d0a4e3bfa006ceff007e0054006815d2a8a3bf40b58f5109fa11bc0388f62801b00b47038e65011e00fc77c8015002e00e4037920b1b0600340b5850b0a1217fca1087e10cfa095488d4015805a381c00b8dd71c7600540438e64802b38ec00b8dd702ba005401c954518bd005601680151c0d023e0ca8ef2810f0b345824057806a4abc80780010e264c92006c02d1c0e005c6eb80f90272123c24f812b1dee1c741c5800c807f00fc56b8e64807f00fc71d8057009738ec00b8dd70096329a02dc02d1c0e005c4a28dd6807f005c01f8ad7004500fe77f937f005a31944148039802e375c0168ac91c0d005e00b80871df2077477f4005805a381c002801583363bca002c02d1c0e03f400b80871df203cc0028015074e04dc0944015802e021c77c80f3007e05540168e071df608c477f8ef70a520e7c9c483fd02f2113c2e9835a800b1c7c3aa80051df6005c0438ef901e605541d3808303d600b47038137007e4c14348806d05a63b7a002c719005a381c09f80051b06005477a83930e421e4c39880fd010e3be401c839f1e023bdc24a81830aa615c426b4039805a381c09f80051b06005477a8393011e00e438e8017010e3be40798155008e020c02d81eb201d023e0438ef9045e005a02dc05b241634a202dc2811dfd00560438ef9002e323c1d18eff0a5204d2002c02d1c0e03f400b80871df2023c002805b019e034c6948ecb002a3bd41ea9184802b021c77c80171e021c7c3aa8719005a381c00a8ebb01ae3bdc1cf828926f63b7a06bc55b0305005600b80871df203cc0aa802d1c0e011c6478bc504060e7c77b834b030600542ac81b903d2092c122831b27190016047802d1c0e04fc38e87090e3203f400b80871df203cc0aa8047125e08cc06b8ecb1e020aa474f820701060e8c1cf8ef51dee00e41a58183000a00542ac8ebb037207a206bc02d1c0e04fc0438ef9008e3c041cd81fd19b6124c77a88ff1a51021e01f8017005a)) (q (ReplayFast.packedGroup 6 0xb8400581cd008a4b8c846800118cd037697181cc81b30cdc00b40bda1b2319c5ad409b9856061461a40879f224394081830080cf49f4a1e4043802a002c02180bd079207da021c09b04d209ac00a800b017a07dc29b8613088a11249c686110596010c17b834104d2002c00a80bd03ee026c29b82cb0c2611149c686110086019c08e8321010e2fca021c00b008625ec19a886102c2041c02c80c880cf002c00a80bd03ee026c29b844904d60bdc1a082690016005405e81f7013614dc165811f24721844222938d0c260ca435a806717e502f679f809b817a026c005801501b2170a06dc4e109ba087205ec00b002a03649ba88d90137026c00584730176284c00a80d911aa002c00a80d9017a54e46a08e4d02ea3a0a05ec861001611cc05d809b1426002c00a80d908e6235430986110202019a04dc09b04ce4dcc005801501b2202204dc00b002a036414880db0016005406c826704d6030c7af8027004a026c05e84fd179e0f7a06dc00b079202ea06cc15103ed035e00a834481a7149c79f406d858a033c225844900d9033e05d85368183038406c8d3680f313dc054407392e20c4c4e7400f801e26a403c82ab1355003e03c89ab0d6601cc4d3800f134a253c060899508b61a1c06787f10f6a070c4b18b1d01a62682067cf650386258a060c0c1019e036c4ad40cf929e003c4d28073134e01e44d580d706260c64067896a81af0974106864f0456109406b40db80f245a44d540c1801e269403989a70c9e01e44d5894f0bca177c2f1895b1346261c8648503133e03743ef86e91eca09f44b18313018225aa03cc00f134a253c03989a7214a26a432785e10ce2170436892650ffe171c06d4073801e26944a78079135601cc86280f722be50dc4ca40798cbe003c4d2867d00f21a7a039c98700e61bd44cf4073a14a26a432f85c1218a2684a3f80f913460c4c18c867f12d6258c330807326a103e632d89a90caa178c32f94c3132a137c7db40f79342253c32d89a90caa17843ff87fb0dd23d9483f8963061220b41398b910ade3e742fd89a2801f031c07b93fd001e26ac07c89a7206e0f2a007c00f01ed03e607b8437018e0ebc86789a1104a0da407c837b1346406c7f287c681f303dc12f86cf018e142c84740f7818e03dc5fb89a881ef253c2e5898724ba26ac2f580f712c60c647b287e91e9642ec4ca915f265a269a07bd25d130e174c06380f7134e005437a82e71f7a424c4d181c1132a141c80140f7930e49744d585eb129e172c996831329c625aa063c0c71356497407b400f8d661b74814800e81ef253c27d89a909ea267c83089a70c9e45243f787a30fe21ecc06389ab134a03744ca80f70dba261a07bd3e501b5037610b80dba18a2682069c66906ca3d9c0b78672819f50544b140c7818e197c06980cf12d6253c1478209132a0a8c33c80db0fca224c2f589a527ee261a06dc309007d031e069894f01b6256c4d3864f22921fa47a591d1018d036e2f689a70c9e247ca4840d7838a3d9c4d040d389f626a2067c4fb1352253c189919f0fd2237449b40c7a036268a007c5d3001d02fe14c84be81530ee433380a90342031c05481a1017e2fca063d3ad18d63052062c0310a6d02a605480bf014e392c7a88022817f05cc91440a9877202a474040af98f23c5c1c48f2080a70ca4029408f85c2016a046c7f90f9d021e430843a80831034020408588d21292040c159090101ce234847a80e3054427e406f8b660bea035c6b50505018e295842e80b70cfc00583408083039c223403f8cbe0bba00ac2e10d060f3a005c339002a002c078833b00c600fc657880b057e01ac218893722e60104345824900b60732020c33b0672018c657806b02d500fe078800b086228d489c80630672005419d880b057e45cc0358fb700de0bac85986c700b64f240228693008202341b7803f030a35246f58da3033e289a037c00b01e20cec0318339086245cc89c806b14a20052035d27d1ea601ca032c32f06622a0a031c0f10016211202dc3390d8e082a02bcee11e0a1a54785403982d6329a005c03906724b8c00581cd0029014e0e68016809718bc05f4039807206cc19c833b04f60c04025820b281a1074657404b86723d8c2d1827b060249f401c81b3067609a41f4804b282e0b02025d0fb0d1a4ec201fcd2f030a3772005c33b067200fc025866d007206cc078801907d6081c33d88a5037e1394346800b08864e8c321910106ee054425c405194360594579404b8cda3e6c32488a30a5a122201fc0f1036600fc0258bc507d5012e01f833906c600647ce83ea807f0ce419d82a5174e075c1b1839c807306cc19c833b0516098c01f804b007211f41b1827680730ce401f93a5009605ac19d829d007224dc0d9828b09ca19b4133848900320fac7ce86930d16110c2cf90d28097012c19c803f274a099c029803900a200544668a7903660a2c272866d04c603c419d80572202121403593a32695015e3f5825917060d8c2b58305111e0dd2029c201007d00e60d9828b00960ce401f93a5067600e427a9185002e05ac27286a7018e0dbc0be8e451c661a54727403980720ce401f93a50096014406381b30516139419d824c80a306cc14584e524d9012e19c92e2807f0ce4971803e808b201440b4041861a2aea01fc33900723d4c0e640398672) (ReplayFast.packedGroup 6 0x186030809102d502bea6c8111015e033c027800b020902be02794d9022214a403094d920524e24077949d111a02bc29481510a2624dc0188f071e72392c70b88f5159d0186a6c8111009e018405d8537126e4ee4a004061a9b2044405d804f20524e8c487816b0d124ecc49b88c905f20182027d4d902225274008811b01b221540b594d929ce1a24814804f0dd9046e08e91d30a52002c61340918d1240a4a6c93b304f602448bf4011802245b405d410593c600a4079c25d13b103c6740949f1e0d03568638f650151034e003899e810b38547918f3680f7034c03d8155010a06d4279408588e6034c07580f308ee0f9423c80f10d0602144918cc508ce041400b87111296291c18a80d481a7046c0698a3482ff0d7c662844280a7007c04340198032014a039c01900e500b600c802c82fb00640e6417980320c12046c019011905d600c8b6e82e7006449d416f80321faa0adc019120d056600c8a2e82af0064554414b803225720a4c019139d050e00c8b208283006459a413f80322d2209ec019135104e600c8956826f00644cd41358032264a097c019130504b600c89ca825700645b0412980322872092c01913a5048600c8b8c823f00645ba411980322cc2085c0191715042600c8b5c81fb006419440f78032290a06ac01914b1034600c8a38818b006453540b5803226f2038c019018e01c2050c01909fa136c05d40939b160354781404b803213f201ac10102d1004685f916d0a6d001600c84ff0022144c0028861006a02d429485270096024c65084151711024e06280b4809702d47f3804b0126328419b81da809705ac17c80b5269a0154430848f018a12b425a841501420b5400f800b00963bb401492811e7203040fd803702962abc79840c5a69a32ea05ac0b508aa50041ca8854816b46dc6508854806b140427f8a1f140a00d404dd061143500d600c8a1d07662e7a002c019013600d40088e17016a0064247809b002200d470b8e4b01fa00146cc85131d020344907813b264102d672580fd091e144c29485271e62133c79c409b803200d400880050ea500d600c8011006214a40058029094612d4256848f0a26026c7d9801f1e62038479c8eed000a379c0fd814b00aa00d4557409b998a0ae2018ccc50135006601880188167000426040a9801e252a03cc50b1d05017e9cc8169020e12ea028c153015101360008f08806300c402f84f7018900c60188f5100f20134059805114920f4c4ec4051809a01e4028805f218202d407b810913d21e2c50a4109a1820f4c576878b154103de07b9239143103de03c8065065e2bc42e89004816b01340d9816b01ee015c02840b3864e0252054c68308ad01d62f080750c11017e03192392182199c0288f51009a02a48528b0d16162ab44fe8a5500be2b82056c331047206ea053d389019d025616b805a8123551c030407d927a3a0a027d18d00fa462a013c1b113ae013c6ad4023806a04e43a54021821200667a88019009a05ac32d80011c9a4294011802111b23a0c5fd81751a8100860059139230a00a42bb8c9502aa226200cc0790d9e0064475816b0042393200cc09128f2009c16b832700321ac43468915053a15a2013c051099201e48b1826d10021bac19380190d96025405980b5004e2c5a04ac32722ea0b5c00c804d0cce11cc28c81a1012a50f4946833c8123014403c86b108320c9c8b182eb16760f9c59b404d857a3d44026916312c6181408c404d809a267c1dc807900a225ac08589a50b7e10a449b832f294a024440085750dd6268c8b394591329013686080a7015a0c9c4cf807900a2047c4d085bf0ce2013208fd163134902b67a880ad12c6046602880790ce226944b5926106120904a2a895a815b014403c80a7133e02b44d040a780f20144a72923912c626944d0878b129d0136139804c80f3047c4d5811900f2029c08f8b4a804305ac01040a7864a029c8b1865b0a2605ac08f822902fd029e053811f14cd029e08c80a9023e0c940538121085208a40b58e432a72340a090cb5f023f046408f80a90555047e155837f023b05448e941198232101c8108fbe80bf059402f4119a14a2c4a02fc271163a083c185942c80a3429432d89a71ea2196c02881190002017a08cc65b0232044e579831114c5014632d86c929ca13dc01890c115760b3c054811d02d601445728b19052607240898e2d17ae117208ec65b0152295a08cc327002d045e2a2899e821725e400989a48213031c27e41039e0e08f46cc4025804a4c6207dc00b0051020e16c82db01050376905823a810f037416b8963066e021c9718052810f005c16e82d71ec6021c48480f99bba0a3475140dd85ae24dc19b801701ba3d4c7a887570119037600b82d701b903661c281808137110c60a405f82d60144726401f82b6007a022c007126d007e07b9345003e002ca8e80f7066e055a00fc2e101ee522419b801f000205445c4401f81ee05ac022801f01ee522419b8f511ec64dc400b81af1712017ca7e404581b203cc07b9489066e002c04d80f9066e011400b40f9866e03e47b185a3002e491453b40f9866e036407980f72912002c04dc09b002d036616e80f7001606dc041839f29120cdc06c809b25c629da00fc0f7066e007a071c24f01c6094207bc337002e0cdc7a680f724c2073207bc3371e9a))) (q (q (ReplayFast.packedGroup 6 0x14419a800b04b20c247708e6f022a46543d987fb0eb601cc03385e10092017406c8f0502c61a5417a858f117501263028ee1028e327412c869300823af42dc804903e2183c30593cf01be0e640ef80570dee00ec373850f23922392033c30904b2002c1978e6f00e646543fd86e9193a019c31280791eb61aec0b185b901b20106020835480f304b4133814a80e70cbc08a874104223dec0c78c9e80cf46543fd875b0ce20c240e5858d05e2164c107932d025a099c068402d805601cc0168045065e002c737807300ce01e40d3813880f3019c03980c480cf002c19a80d7061201141978115193239bc770807300a209641078067027e069c0d4807880cf083c19781150e7a50d41bc909d0ec61784401806680f31ecc39e86ad06120b443a8903d025a17842e09469275e022c055406780ce197408f407380e6011419783091eb6059406a87630c521fec374918f015101ce022832f06121a843fd807280ef179c5b34045808a026a038d1470a15011601586910089014601580510d22001c49b925d22d2460c7af9181001600ac0288691000e0174038899e80a345a492e805120c2286c5ad8265230201c60159061000e1acc005859b0b5616a42ff842701b24dd4010950901ea209c235405d90aa4bc406c4051a0c22d1a016c007029100ae8e9802b008624dc00581bd12ee2022015c02b00ba4e8c016800b199a01c49ba92e1231a3cfc46a805100ee22f403f8809075e0f5c9c283f480e34e8c00581bd00f50176005802b00f2002c016805d00e201f403dc8d9126d01c646f807d1e7e2354a9c89371a8231fc1b08e4c80bb0cd4405800b00fa017446f8fb700e10176005807d126e002c9ba85c280a3170c49b402d8016284c0de821f00f900ae005802d005606f4509402d866a002c12c805100f600ec6668f09010e1374016805d06424ecc04889ed27221a3c0408c70810f138403dc05100163cfc46a953900f6021c45e807f07ae104c0b5802101fa048c5e6408780f6002c46a8f3f05160e7c050845b08660dc203dc3350d4e09640488071a1b2286a028c04300423cfa015c00b0056087c509402b801601f4509400d8072002c0ae908d0c3a003401c8051227205740db80e50056423426f803b098a06845ad807100f6129c20894fd165a2ccc08c86710c9e1e9a03dc00d00a21a3c7dd8fa701f901c601c800d0016014489c815d036e039426f80eb211a00ec18484c50342128c250849f000e267c09680dd00e225fc57d91fb192500aea149253205200aa033cb531fe2042a028c067001e1ad403d865f00a101ee03d8067001e00e4005815d04aa4774a9d83a50916021c06383e511464d1462c40878016012c61389a480cf00e41df80390c5a019c32f86b500a30144493406782d6019a041cf091b36067c70c4067807205740db80eb00f615da01cc5270a5a3cfa006c00d0a5a06d419b806100a6021c171808309c60e9403d8039222a49f416483ba801b2b5c170862d02260cdc0ae91650c3a0b7434782d7003e3fdc17982c701ca258c49b895b0236003411382b505621a2c93d886100ce54545f281cf051a045c754411ba2ce089ca0b801880cb01940ab4113866e0b5c7a98018806306f462781510061044602d8053068503e607c8016821b24dc93c8105821a1b8a077c3f9069e0eda06ec5c90edd03563fa88031ec1003e007899481732fcc01880dc815b003c4ca822902d60a9a052c05b010e0d0a007c13d0172029424780ad20c209d44b589ab0c9e003c1a8848d24ca256c2f38132817341844d340ad815a144c2479422815f195c06a406d89ce01b2056c061133d0296052828502f9029e3de87b30abe4f3c0ec8259003501d6338864f00ea02b40538594815b0bb40bc40a5814a258a03acb150aea16f42f086710c9e3f0c3d1855f27d6158434b93ef03e20e3405680a70756002403a830f01c2203445540ad8aea16f43388c6f014f0cbc49b40a586120252039c629203e3d82008c605152a097403980111436029400281510052002c47d80a710aa4dcc62740a7a31a00c2052ca1b152a0974048c029001606f49b98808802301cc008809102420c7454a825d0c0a2d1c00b8029000e064c00588bf11f6106c46a803b09e502460398a950b82024408980a5091a04aa052caf3012301cc54a94e314360cc40268a9500e6538c50d833101222cf40028f088123181450d8331157608342f2825d0b8202b433c8fd32736013463786d90ffe05040ec873d2392512c0ba8ffd028501ce54a801113a2286c0a4891327362aeca71897080232a5434480110122504c089807281232aec18c80a6802340a404885e504ba00445a385c11576029c5ec87f10e7a1ecc116889b02ce183ca3480a508361a2400880af1f5a00044478981004232f2057c3671321029e00883670291024634486b305ae4d2ca1588a508862f72030d1690021013e18a8936805b0a2c1a24011a4ba004450c801120525364a4e804f023a2cec5498b5306da02e48e9806122da0244016406180c20e8405340619b2239cc3d890e10e51013e008949d164900b65788a1915262c9419580b91b09004602794d9022224dc0308011078e02ec0578bf2802345fc027800b00525274a6c8111002240a44f18bc703b203bc0168a1702060ed40a8914f143503be71f823d1ab9) (ReplayFast.packedGroup 6 0x471c6f380bd05424bd41428eaf002e088418f40b3a6fe14a40a880f1006502bea0088610066110c42a405780ae1aea055c083006502260448018812305ac013407180ae1ae2030c401073e1022015c3070b4616ac10a84b6804f02446668443004e00ac9058576805702bc72640279e12009c030806f1c9a00cc038802b015501c60388032812339340198f0903363862038c96b065e2c0a015d017005501be0de8032804f01bc666802700e21332037c06f199a003c20c801880df01c4019829100e2009c666844324160dcc4cf80211fc2405c1a380c300de2b8c2f7407180e23d3401391391fee21ec005800d066e00b2038c027029e333400c866d00e218f422d845680e300643368027199a0acc20c8090804f01c40598033004e016c072943e80e302cc0388033001a009c0bb920b0aee003c010863480e31ad40198fe1202e168c2d580b3096e009a001c00300e10246020809119660102048c0330156551c726408b82a64634870810718a64dcc25380c302e2054c8c684a71ec6136c01d808b0121030e2d585b5019601bc20740bd9f2252241a240b7873a0d12052c02f014902d639d85e88167312401940af806602ae784819d1b35026e28680050a21013e15f824910a900ce0198061009e00ce0198a1e809f013c4f4809b025201cc6018a1b07c607641da409b813628142ff810c813704a40398c031436193c90d87f10f66013c50985bd02ce03cc4f48a1703ce278a027c12900e6300c50d864f1426013c502809b24361fc43d98cb10aea285a04dc285180605ec889404f850a300c0bd924e806702aca7189f5025202bc02789e30066026a027c04f025102be094804f20c202bc92081292332286a057c0ab03ce285a055c12913d202ac05789f50a6247444f140af942e02ac09489e90cae05cc92140ab93d202ac50285eb025227642e58319265a026a055c12913d224dc8a187e91e9602ac8b3901b142d02ae09489e9126e450c3f48f4b1422406c7ef85ed06a502a6830800080271814009403faa3a00fa036c06d007d029e30280bc8093012401f409d86b200fa04bc3a9007d00be017803e812352cc01f408d84f200fa045c5a1007d021e5be803e810318149b3407f8c0a056203dd31b007d01e6162803e803b007401f40778c0a1a4a039d25d007d01c6302921080d317dc01f40678b9e00fa032c43d007d016630e803e80af193c32b8aba80a34974009d16920c20184009895b00a24a2c0594051a2d2004c4ad906100c21a2437086b5000e000433680688027300c02b868900a25054030803f0d121b84000801300b200a412e80a880b300549ce40578dba08cc34480610dbe1b840e385ab00023d8c8bf801500424384081802880a3415ca104049805e5142022c313042500fe01f845b021201145af804915e20a3ca89803d06ae2d6c5a68ab90c9a2984338831904fa1fc43f487b51e965064a0d944e80932d7c0848a1922522692022c9a5021200fc22d82871572195c6018b5b00c21a3c8a18001143204143f887ef23b2444c2ee87bd0f4611d45a98af124a2412ca898b4c807f042459d803f134a538c57883150092300c143806110822d6c22c8b45024e19d426480450fde1e5424b404996be00fc4d2810929c62bc48948a18807f042455c8657007e2d6c53085cb063201445af80490fd23d2c59d810904da507460b4051807e01841b389a4807f2ae459d810918062d7c33c803f15e20ccc50c403f96be042455c8657007e298418487e500ee17b45a9825715250126084907f171e1aea022c10920fe463c5e0404382a25002017c2690016011419a80150792033c3098611059600bc06780630a6611140218161090a09bc08380ef0191010e091810100ae03f2017c045002a09a400583c9019e0b2c21e86110c26010c133802f0246053407e86b5013a08ec49b402f84ce010c0058045002a0f24067861104d20b2c0318533066a058424291e31ff200bc2b38049001e08645bb404982620582022c00b008a036c028805900924d7404a82671e9a005c0ad817301b206f40329365012d016622480ce80a3014410e81310089014602480430016313c49b4049808a4d740058341012a010c133896312b63e4400b8019011a49f49c880f9066224da022c26b00164974022804911de033c02d844905e50126021800b01760082022c043001e002c1a0816d062e3d8a020c05b002a0d12016c61d0d4e02f2015c0e5280e030a00ac02d06421ad400a804500a200ac0059061000e27444b1812512b202bc2e587f10092039c020859b0b463f844bb9373259627347d180a7138d012601080f0805b00ac0168007002a014419a80fd001e0a5c4308229184900b6028802b066a424c2854015802a03f4016805100e200aa016c015005a00ac003896a802b011419a800b04b20c24190804900860054133896312b617b419891710ffe1fec39e87410dd202bc0a481390ce2083436c909d048645040ec80b5016e04d415f85cf01b217d4083805780b212ba024c321008a00ac12c830920c2001c069896300920cc44ad80570bc205bc09e8657265a499433b82571385015e5ad812d12a619c432982570b96517c932404980922d6c096895320564652024d4a50bc21ffc3fd87b30dd251a4057812f018e3c1a016c02b005a1a440038045065e)) (q (ReplayFast.packedGroup 6 0xea71827b0002003c9a29489029e002400f8421250200dc001801729d603ec783898d00c6004a00bd4e32502002400f814f000232cc0db908d019a004e00680fb1d463c1402a8ddd1dc23c0c0fa8490801f328435a8443001200047e74003820e1102000c03320c20004009880929c6003c01e400180023d8c2d1901100061ad41f0801306850006009800f0012418400380430012003c83080070066004c40494eb0012003c190801304323f84037821b07220002009c00f0026005c19b808f29c600f200bc013001e016c19080a90011004ea718013003e0022009c003004e00cc93980830016016c013934505f2000c939800f2272053caa381071f52281c160950f0066462c8b38a5b201a28da007c003001e004c00b803900360cdc83080fb21b2311200dc00b00a2538c0884017801e0f1c00780270026000c01988090066314c0459373180e065460d4013801e000c0178027002e0c8405e801b068a016402493b918a6004a00dc00f004e00cc00181b324e6006c8c680828037005c1908039005e003c01380bd1fce0164024806303c9005e0178051022200fc88a4013806600243998de50142539a007c00f000605448b78009006602e4059853700264a245e4400f8a52148c005800e802305fc345400f984e0162001c051228a09ec80b800900060044002800f001600e402994892a8e108c1618017016d00460018f53202e0074019914500421a3ca958029002208d400d402980421a3c0018215228a54ac80b800b036a4edc0f0839d01fe00748a2800320c23d4c184901700421a3c10a803900be026404385bd00ae1fcc391805501f6002c0da93b703c20e741c3952b268a4a0401b805100a60684247851302c600240608187028a544c15782bb195100860019017006645140288021001600e40da80532a8e108c041839d219a10e401640218006007480b80330346006c9ba80351011006e00490170d6a00a401a8de50886006a001d0171fce4ecc00482571ea6451435a80150042000c034808720c2027ca758169021e00ec0278ff7003e00349a6838100f6012c86c8085167900ee004868f03b60ba425e801f08e20102001d0171ea600249d98021002a00cc83080030d1e00ec02f8099015620240a78045211a029a001d145202e3d4c00a9061017a00249d980210066013c00f800d2a8e000c041404fa28a405c7a98015017a00249d980210052170a010d14500a2000404d80210a15000e00191450012007c7fb82150d6a00040558027269a180c027805d08c20204016405d80fe094c016404f801245140008027012e3f9c0464003a69a180c016934d1fee1ad41fd806100061212020c00900661ccc90583951bc900d604c8009006a379201ec001001100863018681002a137c076809f29d6102c05f401da28a014480b8009001e002c00f9489268a0074a75814f21f620dc0768a070136543c63880f6803b3d4c830800d202e4514a448009003e002c13d82c3003a000444f91e300960f44016401da28a002413d9017003e0b0c2118f53001a5224005839d002f18f4405889f116a0e8c0a8802c801f45147a99017001e008400b400f803a0104004800f0d22451400e8001202e3d4c0198011008a01f200ed0171ea600cc0088029003a00f40218045a9d62b2a021c07d006500f60218008805300249058ca10035007680b8f5300660d14008c009002a0cd49ba804f280253ac0a88808801f45149d9800f004200449c8801c80434514004901724f6243c08080bb02d20264057401da28a0024007906115763d4c80b8011066a4dd4a00815118e1004610a8009202e004400e824f01c64edc0748c288023002400790170022006c905809902d200846f280bb068a0adc238806a804300249058042803700cc02880ed013602d2008c2b50689003e00791451ea6405c5a380170021003e8a28f53202e144c0078017802a02f2007c513228a002400780119ea60054004901700a2249c65094eb01da026c2e1400f80662d1c00090f6801304f40078009008a1b3c01088ee801f00440078079129e172c01e8309008a269c99685e7002e268a007c009001e00f41908011005e00cc02e895b00d2025c043801b00ce482c1a280a3129e0ad4014950f0162313a02ec011008a0024007803d0642258c01780330bda0cc41a2806d129e0f044d3403d8022011436780a4802f00cc004800f008a005c190896327360622004c045006601744cf803d12d6031419789870bd600244a7403d80ba267c00886f5129e01144d38671006600f44b18f650fd23d2c8bb941b12b6261c032809c80bb0174a89805d007a258c83080450066057c03889bb14be4e6c18c895b265a095c2f389b680e30174830803d0a26258c13d8033008a269c4a7802127664e6ca8b81c903aa256c2b88eab1036268a02ed061008a00cc4b5832f134e46543fd86a1129d011600880731355004e02e80ce8023004c0229061002204dc3a38b3c802304f400994370ff61ba4022800f02de1d1c03891450021004e022800f002626aa022d061008a004c03a80c312c501d601e8045827a00644b58089015a269c03a81e7008a253a062c4ff012100460088954818705bc4d5813d134e09844a740b182a202cc29b92f11c2e136c00782ed1d0204ec12c8513068a02c4393870f0df2) (q (ReplayFast.packedGroup 3 0xc8400080908007000c07e4001802200340008fb5000d00060098011066e002c0a880050066000400c8285147e496c012817e802700cc000816a80230044019800102a205ac05c4011802a418c003400f8032000e0198001a9c600040138009015200047f0821b001209ec018802702a2002435a802b26320042000c003124e538c0008009009a000ca718051001e014c7c88009000206ac42a400f80060afc007801310aa01dc1a24013805e0d12007c001001e14bc783400fa9c652249a2800b00060afc9408001001e49cc11981e101f60e747068ea30446377478180e1070e011c0fa8022801f00dc02d80930025) (ReplayFast.packedGroup 0 0x2400780950006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29631 : (runProg 6 (evenMask 217) (s29631,get4 s29631 0) p29631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4998 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2010,Z6214,Z2010,Z2010⟩,⟨(R u117 Z2847 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4258,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R (R Z5200 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2182 106),Z6510,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3028 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u95 95),Z5585,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2433,(R Z6777 u116 116),Z2433,Z2433⟩,⟨Z3376,(R (R (R Z7768 u64 64) u116 116) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z664,(R Z4846 u78 78),Z664,Z664⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨Z2679,(R Z6999 u116 116),Z2679,Z2679⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4018 u45 45) u78 78) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,(R Z5038 u79 79),Z1087,Z1087⟩,⟨Z2038,(R Z6286 u116 116),Z2038,Z2038⟩,⟨(R u57 Z2914 57),Z7301,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4394,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1328,(R (R Z5332 u45 45) u109 109),Z1328,Z1328⟩,⟨Z2221,(R Z6622 u116 116),Z2221,Z2221⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7533 u95 95),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u106 Z476 106),Z4699,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1527 96),Z5705,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2482,(R (R Z6838 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3430,(R (R Z7826 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z758,(R (R (R Z4877 u45 45) u78 78) u109 109),Z758,Z758⟩,⟨(R u68 Z1853 68),Z5990,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7042,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4058 u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,(R Z5084 u86 86),Z1151,Z1151⟩,⟨Z2066,(R Z6342 u116 116),Z2066,Z2066⟩,⟨(R u121 Z2939 121),(R (R Z7376 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z323,Z4530,Z323,Z323⟩,⟨(R (R u91 Z1389 91) u95 95),Z5399,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2240,(R (R Z6694 u46 46) u116 116),Z2240,Z2240⟩,⟨Z3203,(R (R (R Z7632 u64 64) u116 116) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4748 u78 78) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5795 u45 45) u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z843 65),(R Z4894 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),Z6054,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2757 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4174 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5168 u45 45) u86 86) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R Z7450 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4624 u45 45) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5524 u45 45) u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2272 106),Z6736,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (R Z7704 u64 64) u95 95) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z595,(R Z4788 u78 78),Z595,Z595⟩,⟨(R u106 Z1749 106),(R (R Z5835 u45 45) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,(R Z6937 u95 95),Z2639,Z2639⟩,Z3595⟩,⟨⟨(R u91 Z948 91),(R Z4921 u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1970,(R Z6134 u95 95),Z1970,Z1970⟩,⟨(R u53 Z2808 53),(R Z7161 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3967,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z5007 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2020,(R (R Z6230 u64 64) u128 128),Z2020,Z2020⟩,⟨(R Z2880 u64 64),(R (R Z7261 u46 46) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4282 u45 45) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1300,(R (R Z5250 u45 45) u109 109),Z1300,Z1300⟩,⟨(R u106 Z2186 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7500 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4678,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R (R Z5672 u45 45) u109 109),Z1500,Z1500⟩,⟨(R (R Z2449 u79 79) u109 109),Z6787,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3386,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R Z676 u46 46),(R Z4852 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1822 4),Z5869,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R (R Z7007 u95 95) u116 116),Z2690,Z2690⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4023 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1097,(R Z5043 u79 79),Z1097,Z1097⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨(R u57 Z2922 57),(R Z7305 u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z249,Z4478,Z249,Z249⟩,⟨Z1337,Z5339,Z1337,Z1337⟩,⟨Z2225,(R Z6642 u47 47),Z2225,Z2225⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R Z7556 u64 64) u128 128),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4733 u78 78) u79 79) u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5730 u45 45) u109 109),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2489,(R (R Z6847 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3471,(R (R (R Z7832 u64 64) u116 116) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z767,(R (R (R Z4881 u45 45) u78 78) u109 109),Z767,Z767⟩,⟨(R Z1865 u116 116),Z6010,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2744 117),Z7058,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4106 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1161,Z1161⟩,⟨Z2073,Z6354,Z2073,Z2073⟩,⟨(R u121 Z2944 121),(R (R Z7393 u46 46) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4546,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5405,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2248,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3207 u128 128),(R Z7650 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4754 u78 78) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R (R Z5821 u45 45) u109 109),Z1659,Z1659⟩,⟨Z2582,(R (R Z6900 u64 64) u128 128),Z2582,Z2582⟩,Z3548⟩,⟨⟨Z882,(R Z4898 u78 78),Z882,Z882⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨(R u53 Z2761 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4190,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1226 96),(R Z5174 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2166 106),(R Z6458 u95 95),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7456 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4634 u45 45) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1438 96),Z5535,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2281 106),(R Z6744 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3331,(R (R Z7726 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4798 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R (R Z6945 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3613⟩,⟨⟨Z966,(R (R (R Z4944 u45 45) u79 79) u109 109),Z966,Z966⟩,⟨Z1974,(R Z6154 u46 46),Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5021 u45 45) u79 79) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2025,Z6254,Z2025,Z2025⟩,⟨Z2895,(R (R Z7282 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z202 65),Z4294,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,(R (R Z5286 u45 45) u109 109),Z1310,Z1310⟩,⟨Z2191,(R Z6577 u95 95),Z2191,Z2191⟩,⟨Z3052,(R Z7508 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z436,Z4683,Z436,Z436⟩,⟨Z1508,(R (R Z5685 u45 45) u109 109),Z1508,Z1508⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6792 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3415,(R Z7806 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z708,(R Z4856 u78 78),Z708,Z708⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4028 u78 78),Z35,Z35⟩,⟨Z1102,(R Z5052 u79 79),Z1102,Z1102⟩,⟨Z2056,(R Z6314 u95 95),Z2056,Z2056⟩,⟨(R u121 Z2931 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4494,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u91 Z1369 91),Z5359,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2232,(R Z6662 u47 47),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4739 u78 78) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1573,Z5748,Z1573,Z1573⟩,⟨Z2498,(R Z6860 u47 47),Z2498,Z2498⟩,⟨Z3498,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z784 u32 32),(R Z4885 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1907 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1177 u95 95),(R Z5113 u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2079,Z6370,Z2079,Z2079⟩,⟨(R u57 Z2948 57),(R Z7409 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4600,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5411,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2259,Z6716,Z2259,Z2259⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4763 u78 78) u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),(R (R Z5827 u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),(R Z6908 u95 95),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3582⟩,⟨⟨(R Z913 u86 86),(R Z4902 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1961,Z6102,Z1961,Z1961⟩,⟨(R u117 Z2781 117),(R Z7133 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4222 u45 45) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),(R Z5183 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),Z6474,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3000 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4643 u45 45) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1469,(R (R Z5562 u45 45) u109 109),Z1469,Z1469⟩,⟨Z2287,Z6749,Z2287,Z2287⟩,⟨Z3352,(R (R (R Z7732 u64 64) u116 116) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4823 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1788,Z5856,Z1788,Z1788⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,Z3637⟩,⟨⟨(R u4 Z978 4),(R Z4950 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R (R Z6168 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R Z7185 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5032 u45 45) u79 79) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,Z6274,Z2029,Z2029⟩,⟨(R Z2908 u116 116),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z212 65),Z4306,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1320,(R (R Z5291 u45 45) u109 109),Z1320,Z1320⟩,⟨(R Z2215 u47 47),(R (R (R Z6597 u64 64) u95 95) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7518 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4694,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1518,Z5695,Z1518,Z1518⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6825 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z716,(R Z4873 u78 78),Z716,Z716⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4039 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R Z5071 u86 86),Z1134,Z1134⟩,⟨Z2061,Z6330,Z2061,Z2061⟩,⟨(R u121 Z2935 121),(R Z7360 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z301,Z4510,Z301,Z301⟩,⟨(R u91 Z1377 91),(R (R Z5393 u45 45) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2236,(R Z6674 u46 46),Z2236,Z2236⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7587 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4744 u78 78) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1646 96),(R (R Z5791 u45 45) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z811,(R Z4890 u78 78),Z811,Z811⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨Z2753,Z7077,Z2753,Z2753⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R Z5136 u86 86),Z1182,Z1182⟩,⟨Z2083,(R Z6390 u47 47),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z7442 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4610,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1422 91),Z5415,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2268 u42 42),(R (R Z6730 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3237 u47 47),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4767 u78 78) u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1734 u42 42),(R (R Z5831 u45 45) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,(R Z6923 u95 95),Z2613,Z2613⟩,Z3589⟩,⟨⟨Z917,(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),Z917,Z917⟩,⟨Z1965,Z6118,Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z7139 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4238,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),(R Z5189 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2178 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3011 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4649,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,Z5570,Z1479,Z1479⟩,⟨Z2388,Z6769,Z2388,Z2388⟩,⟨Z3359,(R (R Z7758 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z657,(R (R (R Z4841 u45 45) u78 78) u109 109),Z657,Z657⟩,⟨Z1802,Z5860,Z1802,Z1802⟩,⟨Z2673,(R Z6980 u116 116),Z2673,Z2673⟩,Z3645⟩,⟨⟨(R u4 Z986 4),(R Z4977 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2005,Z6182,Z2005,Z2005⟩,⟨(R u117 Z2843 117),(R Z7198 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R Z4999 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2011,(R Z6218 u46 46),Z2011,Z2011⟩,⟨(R u117 Z2848 117),Z7242,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4266,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R (R Z5227 u45 45) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2183 106),Z6514,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u95 95),Z5586,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2435,(R (R Z6778 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3382,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z666,(R Z4847 u78 78),Z666,Z666⟩,⟨Z1816,Z5866,Z1816,Z1816⟩,⟨Z2681,(R (R Z7000 u64 64) u128 128),Z2681,Z2681⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4019 u45 45) u78 78) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5040 u79 79),Z1088,Z1088⟩,⟨Z2040,(R (R Z6290 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u57 Z2916 57),Z7302,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z225,Z4398,Z225,Z225⟩,⟨Z1331,Z5333,Z1331,Z1331⟩,⟨Z2222,(R (R Z6626 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3101 u128 128),(R (R (R Z7538 u64 64) u95 95) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u106 Z482 106),Z4714,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1530 96),(R (R Z5727 u45 45) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2484,Z6843,Z2484,Z2484⟩,⟨Z3456,(R (R Z7827 u46 46) u47 47),Z3456,Z3456⟩⟩,⟨⟨Z759,(R (R (R Z4878 u45 45) u78 78) u109 109),Z759,Z759⟩,⟨(R u68 Z1857 68),(R Z5994 u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R Z4074 u79 79),Z88,Z88⟩,⟨Z1153,(R Z5086 u86 86),Z1153,Z1153⟩,⟨Z2068,(R (R Z6346 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u121 Z2940 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4534,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5401,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2241,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2241,Z2241⟩,⟨Z3204,(R Z7639 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4749 u78 78) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5814,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3545,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R Z4895 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1947,Z6074,Z1947,Z1947⟩,⟨(R u53 Z2758 53),(R Z7093 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4178 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z5169 u45 45) u86 86) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2125 121),(R Z6442 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R Z7451 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4626 u45 45) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1431 96),Z5525,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2273,Z6738,Z2273,Z2273⟩,⟨(R (R Z3261 u95 95) u128 128),Z7706,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4791 u45 45) u78 78) u109 109),Z599,Z599⟩,⟨(R u106 Z1752 106),(R (R Z5836 u45 45) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,Z6940,Z2658,Z2658⟩,Z3596⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4929 u45 45) u79 79) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1971,Z6142,Z1971,Z1971⟩,⟨(R u53 Z2809 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3976 u78 78) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z5008 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2021,(R (R Z6232 u64 64) u128 128),Z2021,Z2021⟩,⟨(R Z2881 u64 64),(R (R Z7262 u47 47) u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z4286,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1302,Z5251,Z1302,Z1302⟩,⟨(R u106 Z2187 106),(R Z6562 u116 116),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3039 121),Z7501,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4680,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R (R Z5681 u45 45) u109 109),Z1505,Z1505⟩,⟨(R (R Z2450 u79 79) u109 109),Z6788,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3390,(R (R (R (R Z7796 u64 64) u95 95) u116 116) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),(R Z4853 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1825 4),Z5871,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2692,Z2692⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4025 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R Z5044 u79 79),Z1098,Z1098⟩,⟨Z2046,Z6302,Z2046,Z2046⟩,⟨(R u57 Z2927 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z250,(R (R Z4482 u45 45) u109 109),Z250,Z250⟩,⟨Z1338,Z5352,Z1338,Z1338⟩,⟨Z2226,(R Z6646 u116 116),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7561 u46 46) u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z515,(R (R Z4734 u78 78) u79 79),Z515,Z515⟩,⟨Z1567,(R (R Z5731 u45 45) u109 109),Z1567,Z1567⟩,⟨Z2491,(R Z6850 u95 95),Z2491,Z2491⟩,⟨Z3472,(R Z7835 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4882 u45 45) u78 78) u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,(R Z6014 u46 46),Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7062,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4122 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1162,(R Z5108 u86 86),Z1162,Z1162⟩,⟨Z2076,Z6358,Z2076,Z2076⟩,⟨(R u121 Z2945 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4589 u45 45) u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1394,Z5407,Z1394,Z1394⟩,⟨Z2249,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2249,Z2249⟩,⟨(R Z3208 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4756 u78 78) u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R (R Z5822 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6901,Z2585,Z2585⟩,Z3550⟩,⟨⟨Z885,(R Z4899 u78 78),Z885,Z885⟩,⟨Z1952,(R Z6094 u116 116),Z1952,Z1952⟩,⟨(R u53 Z2762 53),Z7122,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4206,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1228 96),(R Z5176 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2167 106),Z6469,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2981 121),(R (R Z7457 u46 46) u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4638 u45 45) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1439 96),(R (R Z5559 u45 45) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2282 106),(R Z6745 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,(R (R Z7728 u46 46) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4818 u45 45) u78 78) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1770,Z5848,Z1770,Z1770⟩,⟨(R Z2662 u116 116),Z6953,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3620⟩,⟨⟨Z970,(R Z4946 u79 79),Z970,Z970⟩,⟨Z1975,(R Z6158 u47 47),Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3986 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z5029 u45 45) u79 79) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R Z6258 u95 95),Z2026,Z2026⟩,⟨Z2901,(R (R Z7286 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z206 65),Z4298,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1313,(R (R Z5288 u45 45) u109 109),Z1313,Z1313⟩,⟨Z2197,(R Z6582 u95 95),Z2197,Z2197⟩,⟨Z3066,(R Z7510 u116 116),Z3066,Z3066⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨Z1509,(R (R Z5686 u45 45) u109 109),Z1509,Z1509⟩,⟨Z2454,Z6796,Z2454,Z2454⟩,⟨Z3417,(R (R Z7807 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z710,(R Z4857 u78 78),Z710,Z710⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z7024 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R Z5053 u79 79),Z1129,Z1129⟩,⟨Z2057,Z6318,Z2057,Z2057⟩,⟨(R u121 Z2932 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4498,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1370 91),Z5366,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2233,(R Z6666 u116 116),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7566 u64 64) u116 116) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4740 u78 78) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5749,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R Z2503 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u96 Z803 96),(R Z4886 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1909 117),(R (R Z6028 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),Z7071,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4142 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1179 u95 95),(R Z5114 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2080,Z6374,Z2080,Z2080⟩,⟨(R u57 Z2950 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4604,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5412,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2261,Z6719,Z2261,Z2261⟩,⟨(R Z3233 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4764 u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),(R (R Z5828 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2609 u116 116),(R Z6913 u46 46),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3583⟩,⟨⟨Z914,(R Z4903 u78 78),Z914,Z914⟩,⟨Z1962,Z6106,Z1962,Z1962⟩,⟨(R u117 Z2782 117),(R Z7134 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4230,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5184 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2175 106),(R Z6478 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3001 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4645 u45 45) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1470,(R (R Z5563 u45 45) u109 109),Z1470,Z1470⟩,⟨Z2293,(R (R Z6763 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3353,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z653,(R Z4824 u78 78),Z653,Z653⟩,⟨Z1789,Z5857,Z1789,Z1789⟩,⟨Z2670,(R Z6969 u116 116),Z2670,Z2670⟩,Z3641⟩,⟨⟨(R u4 Z980 4),(R Z4951 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1998 u47 47),Z6170,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2834 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5033 u45 45) u79 79) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R Z2909 u128 128),(R (R (R Z7292 u64 64) u116 116) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4310,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1322,Z5294,Z1322,Z1322⟩,⟨Z2216,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2216,Z2216⟩,⟨Z3088,(R Z7520 u116 116),Z3088,Z3088⟩⟩,⟨⟨(R Z466 u42 42),Z4696,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1519,Z5697,Z1519,Z1519⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6827 u116 116),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3425,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z717,(R Z4874 u78 78),Z717,Z717⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5077 u86 86),Z1135,Z1135⟩,⟨Z2062,(R Z6334 u46 46),Z2062,Z2062⟩,⟨(R u121 Z2936 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z302,Z4518,Z302,Z302⟩,⟨(R u91 Z1381 91),(R (R Z5394 u45 45) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,(R Z6678 u47 47),Z2237,Z2237⟩,⟨(R Z3180 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4745 u78 78) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1649 96),(R (R Z5792 u45 45) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6878 u46 46) u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z4891 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R u53 Z2754 53),(R Z7078 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4162 u86 86),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1183,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1183,Z1183⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6394 u116 116),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2973 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4612,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1423 91),Z5416,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2269 106),Z6732,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3254,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1735,(R (R Z5832 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2623,(R Z6929 u47 47),Z2623,Z2623⟩,Z3591⟩,⟨⟨(R Z938 u27 27),(R (R Z4917 u79 79) u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1966,Z6122,Z1966,Z1966⟩,⟨(R Z2805 u86 86),(R Z7140 u95 95),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4242,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5190 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2179 106),(R (R Z6492 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3013 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4650,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z5582,Z1481,Z1481⟩,⟨(R u106 Z2391 106),Z6773,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3372,(R (R Z7762 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z658,(R Z4842 u78 78),Z658,Z658⟩,⟨Z1808,Z5861,Z1808,Z1808⟩,⟨Z2675,(R (R Z6981 u64 64) u128 128),Z2675,Z2675⟩,Z3647⟩,⟨⟨(R u4 Z987 4),(R Z4991 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2007,Z6190,Z2007,Z2007⟩,⟨(R u117 Z2844 117),(R Z7199 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5004 u45 45) u79 79) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2012,(R Z6222 u47 47),Z2012,Z2012⟩,⟨Z2859,(R (R Z7247 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z175,Z4270,Z175,Z175⟩,⟨Z1288,Z5231,Z1288,Z1288⟩,⟨(R u106 Z2184 106),(R Z6526 u116 116),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3036 121),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,Z5660,Z1498,Z1498⟩,⟨Z2444,Z6781,Z2444,Z2444⟩,⟨Z3384,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z669,(R Z4850 u78 78),Z669,Z669⟩,⟨Z1817,Z5867,Z1817,Z1817⟩,⟨Z2683,(R (R Z7005 u46 46) u95 95),Z2683,Z2683⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,(R Z5041 u79 79),Z1090,Z1090⟩,⟨Z2041,(R (R Z6292 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u57 Z2918 57),(R Z7303 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z228,Z4406,Z228,Z228⟩,⟨Z1335,Z5336,Z1335,Z1335⟩,⟨Z2223,Z6630,Z2223,Z2223⟩,⟨(R Z3102 u116 116),(R (R Z7545 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R Z487 u78 78),Z4718,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1533,(R (R Z5728 u45 45) u109 109),Z1533,Z1533⟩,⟨Z2485,(R Z6844 u46 46),Z2485,Z2485⟩,⟨Z3469,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z760,(R (R (R Z4879 u45 45) u78 78) u109 109),Z760,Z760⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z7053,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4090 u45 45) u79 79) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R Z5087 u86 86),Z1156,Z1156⟩,⟨Z2070,(R (R Z6348 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2942 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4538,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1391 91),Z5403,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3205 u128 128),(R Z7641 u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4750 u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5819 u45 45) u109 109),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,Z3546⟩,⟨⟨Z864,(R Z4896 u78 78),Z864,Z864⟩,⟨(R Z1948 u46 46),Z6077,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4182 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1216 96),(R (R (R Z5170 u45 45) u86 86) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2163 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7452 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4629 u45 45) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1432 96),Z5529,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2279 106),Z6740,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3263 u95 95),(R Z7721 u116 116),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z602,(R Z4795 u78 78),Z602,Z602⟩,⟨(R u106 Z1755 106),(R (R Z5837 u45 45) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,(R Z6942 u46 46),Z2659,Z2659⟩,Z3599⟩,⟨⟨(R u91 Z954 91),(R Z4933 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1972,Z6146,Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3977 u78 78) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R Z5009 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2023,Z6234,Z2023,Z2023⟩,⟨Z2882,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z182 1),Z4290,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1305,(R (R Z5260 u45 45) u109 109),Z1305,Z1305⟩,⟨(R u106 Z2188 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7502,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4681,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1506,(R (R Z5683 u45 45) u109 109),Z1506,Z1506⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6789 u46 46),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3412,(R (R Z7802 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z706,(R Z4854 u78 78),Z706,Z706⟩,⟨(R u4 Z1827 4),Z5872,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z7010,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,(R Z5047 u79 79),Z1100,Z1100⟩,⟨Z2052,Z6306,Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R Z7316 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z251,Z4489,Z251,Z251⟩,⟨Z1339,(R (R Z5355 u45 45) u109 109),Z1339,Z1339⟩,⟨Z2228,(R (R Z6650 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7562 u46 46) u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4735 u78 78) u79 79),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1568,Z5734,Z1568,Z1568⟩,⟨Z2493,(R Z6851 u95 95),Z2493,Z2493⟩,⟨Z3491,(R (R Z7836 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z780,(R Z4883 u78 78),Z780,Z780⟩,⟨(R u53 Z1874 53),(R Z6018 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7064 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4124 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R Z5111 u86 86),Z1165,Z1165⟩,⟨Z2077,Z6362,Z2077,Z2077⟩,⟨Z2946,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z334,(R (R Z4590 u45 45) u109 109),Z334,Z334⟩,⟨Z1410,Z5408,Z1410,Z1410⟩,⟨Z2250,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2250,Z2250⟩,⟨Z3209,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4757 u78 78) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),(R (R Z5824 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6902,Z2605,Z2605⟩,Z3563⟩,⟨⟨Z888,(R Z4900 u78 78),Z888,Z888⟩,⟨Z1954,(R (R Z6098 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z7123,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4210,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u86 86),(R Z5179 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2169 106),Z6470,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7458 u47 47) u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4641 u45 45) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1447,(R (R Z5560 u45 45) u109 109),Z1447,Z1447⟩,⟨(R u106 Z2284 106),(R Z6746 u116 116),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3341,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4820 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1782,Z5854,Z1782,Z1782⟩,⟨Z2665,(R Z6957 u116 116),Z2665,Z2665⟩,Z3632⟩,⟨⟨(R u4 Z973 4),(R Z4948 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,(R Z6162 u116 116),Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7173,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3988 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5030 u45 45) u79 79) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7287 u46 46) u47 47),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4302,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1317,(R (R Z5289 u45 45) u109 109),Z1317,Z1317⟩,⟨Z2198,(R (R Z6592 u47 47) u95 95),Z2198,Z2198⟩,⟨Z3072,(R (R Z7511 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z461,Z4690,Z461,Z461⟩,⟨Z1510,Z5692,Z1510,Z1510⟩,⟨Z2472,(R (R Z6805 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3420,(R Z7810 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z711,(R (R (R Z4868 u45 45) u78 78) u109 109),Z711,Z711⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4034 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1130,(R Z5057 u86 86),Z1130,Z1130⟩,⟨Z2058,Z6322,Z2058,Z2058⟩,⟨(R u121 Z2933 121),Z7357,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4502,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1375 91),Z5369,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2234,(R (R Z6669 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7576 u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4742 u78 78) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1643 96),Z5750,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2505 u128 128),(R Z6872 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3503,(R (R (R Z7842 u64 64) u116 116) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u96 Z804 96),(R Z4888 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1913 117),Z6030,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),Z7072,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4146 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1180 u95 95),(R (R (R Z5130 u45 45) u86 86) u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2081,Z6378,Z2081,Z2081⟩,⟨(R u57 Z2951 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4606,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1420 u32 32),Z5413,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2264 u42 42),(R Z6722 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4765 u78 78) u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1706,(R (R Z5829 u45 45) u109 109),Z1706,Z1706⟩,⟨(R Z2610 u116 116),(R Z6914 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3586⟩,⟨⟨(R Z915 u86 86),(R (R Z4905 u79 79) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1963,Z6110,Z1963,Z1963⟩,⟨(R u117 Z2784 117),(R Z7135 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4234,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),(R Z5186 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2176 106),(R Z6482 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3002 57),(R Z7475 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4646 u45 45) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1471,(R (R Z5564 u45 45) u109 109),Z1471,Z1471⟩,⟨(R u106 Z2385 106),Z6764,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3355,(R (R Z7747 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z4825 u78 78),Z654,Z654⟩,⟨Z1790,Z5858,Z1790,Z1790⟩,⟨Z2671,(R (R Z6970 u64 64) u128 128),Z2671,Z2671⟩,Z3642⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4971 u45 45) u79 79) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2000,Z6174,Z2000,Z2000⟩,⟨(R u117 Z2835 117),Z7191,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5034 u45 45) u79 79) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,(R Z6282 u47 47),Z2032,Z2032⟩,⟨(R (R Z2910 u116 116) u128 128),Z7297,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4374,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1325,Z5309,Z1325,Z1325⟩,⟨Z2219,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2219,Z2219⟩,⟨Z3094,(R (R Z7521 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z469,Z4697,Z469,Z469⟩,⟨Z1520,Z5698,Z1520,Z1520⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3427,(R (R (R Z7817 u64 64) u116 116) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z719,(R Z4875 u78 78),Z719,Z719⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R (R (R Z5080 u45 45) u86 86) u109 109),Z1137,Z1137⟩,⟨Z2064,(R Z6338 u47 47),Z2064,Z2064⟩,⟨(R u121 Z2937 121),(R (R Z7367 u47 47) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z303,(R (R Z4522 u45 45) u109 109),Z303,Z303⟩,⟨(R u91 Z1387 91),(R (R Z5395 u45 45) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2238,(R Z6682 u116 116),Z2238,Z2238⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7604 u64 64) u95 95) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4746 u78 78) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5793 u45 45) u109 109),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6879 u46 46) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R (R (R Z7848 u64 64) u116 116) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z825 1),(R Z4892 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z7079 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4166 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,(R Z5146 u86 86),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2974 121),Z7448,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4614,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5417,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2270 106),Z6733,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3258 u128 128),(R (R (R Z7687 u64 64) u116 116) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4782 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1736 u42 42),(R (R Z5833 u45 45) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,(R (R Z6931 u64 64) u128 128),Z2634,Z2634⟩,Z3593⟩,⟨⟨(R Z941 u27 27),(R (R Z4918 u79 79) u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1967,Z6126,Z1967,Z1967⟩,⟨Z2806,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2806,Z2806⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4246,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5191 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2180 106),(R Z6498 u95 95),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3026 121),(R (R Z7483 u46 46) u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4652,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,Z5583,Z1490,Z1490⟩,⟨(R (R Z2398 u78 78) u109 109),Z6774,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3373,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z660,(R Z4843 u78 78),Z660,Z660⟩,⟨Z1813,Z5862,Z1813,Z1813⟩,⟨Z2677,(R Z6990 u116 116),Z2677,Z2677⟩,Z3649⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4994 u45 45) u79 79) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2008,Z6206,Z2008,Z2008⟩,⟨(R u117 Z2845 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),(R Z5005 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2018,(R Z6226 u116 116),Z2018,Z2018⟩,⟨Z2878,(R (R Z7256 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z176 1),Z4278,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1299,Z5247,Z1299,Z1299⟩,⟨(R u106 Z2185 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3037 121),(R Z7499 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4676,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u95 95),Z5662,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2448 u109 109),Z6783,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3385,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨Z2684,(R (R Z7006 u47 47) u95 95),Z2684,Z2684⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R Z5042 u79 79),Z1093,Z1093⟩,⟨Z2042,Z6294,Z2042,Z2042⟩,⟨(R u57 Z2920 57),(R Z7304 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z248,Z4414,Z248,Z248⟩,⟨Z1336,Z5338,Z1336,Z1336⟩,⟨Z2224,Z6634,Z2224,Z2224⟩,⟨(R (R Z3103 u116 116) u128 128),(R Z7555 u116 116),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4730,Z493,Z493⟩,⟨(R u96 Z1539 96),(R (R Z5729 u45 45) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2487,(R Z6845 u47 47),Z2487,Z2487⟩,⟨Z3470,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z762,(R (R (R Z4880 u45 45) u78 78) u109 109),Z762,Z762⟩,⟨(R u68 Z1862 68),Z6006,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z7056,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4092 u45 45) u79 79) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z5103 u86 86),Z1158,Z1158⟩,⟨Z2072,Z6350,Z2072,Z2072⟩,⟨(R u121 Z2943 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z330,Z4542,Z330,Z330⟩,⟨(R (R u91 Z1392 91) u95 95),Z5404,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2247,(R (R Z6702 u47 47) u116 116),Z2247,Z2247⟩,⟨(R Z3206 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4752 u78 78) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5820 u45 45) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2576,(R Z6899 u116 116),Z2576,Z2576⟩,Z3547⟩,⟨⟨Z877,(R Z4897 u78 78),Z877,Z877⟩,⟨(R Z1949 u46 46),Z6078,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2760 53),Z7112,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4186 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z5171 u45 45) u86 86) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2164 106),Z6450,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2979 121),(R Z7455 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4630 u45 45) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1433 96),(R (R Z5534 u45 45) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2280 106),Z6742,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3319,(R (R Z7722 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4797 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1761,Z5838,Z1761,Z1761⟩,⟨(R Z2660 u116 116),(R Z6943 u47 47),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3610⟩,⟨⟨(R u91 Z961 91),(R Z4938 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1973,Z6150,Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u78 78) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z5010 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2024,Z6250,Z2024,Z2024⟩,⟨(R Z2883 u64 64),(R (R Z7277 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4291,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1308,Z5261,Z1308,Z1308⟩,⟨Z2189,(R (R Z6568 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7506,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1507,(R (R Z5684 u45 45) u109 109),Z1507,Z1507⟩,⟨(R Z2452 u79 79),(R Z6790 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3413,Z7803,Z3413,Z3413⟩⟩,⟨⟨Z707,(R Z4855 u78 78),Z707,Z707⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4027 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R Z5048 u79 79),Z1101,Z1101⟩,⟨Z2055,Z6310,Z2055,Z2055⟩,⟨(R u121 Z2930 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4490,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1340,Z5356,Z1340,Z1340⟩,⟨Z2230,Z6654,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4737 u78 78) u79 79),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1569,Z5737,Z1569,Z1569⟩,⟨Z2495,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2495,Z2495⟩,⟨Z3496,(R (R Z7837 u46 46) u47 47),Z3496,Z3496⟩⟩,⟨⟨(R Z783 u32 32),(R Z4884 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u117 Z1900 117),(R Z6022 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R Z7066 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4126 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1176 u95 95),(R Z5112 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2078,(R Z6366 u95 95),Z2078,Z2078⟩,⟨(R u57 Z2947 57),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4598,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5409,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2252,(R (R (R Z6710 u64 64) u116 116) u128 128),Z2252,Z2252⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),(R (R Z5826 u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z6907,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3568⟩,⟨⟨(R Z911 u86 86),(R Z4901 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1959,(R (R Z6100 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u117 Z2780 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4218,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R Z5182 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z6471,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2999,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4642 u45 45) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1450,(R (R Z5561 u45 45) u109 109),Z1450,Z1450⟩,⟨Z2285,(R (R Z6747 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3351,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4822 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨Z2667,(R (R Z6958 u64 64) u128 128),Z2667,Z2667⟩,Z3633⟩,⟨⟨(R u4 Z976 4),(R Z4949 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,(R (R Z6166 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z7179 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3994 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5031 u45 45) u79 79) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4303,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1319,(R (R Z5290 u45 45) u109 109),Z1319,Z1319⟩,⟨(R Z2212 u47 47),(R (R Z6594 u95 95) u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3073 u64 64),Z7516,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4692,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1517,Z5693,Z1517,Z1517⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6823,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3422,(R (R Z7811 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z713,(R Z4869 u78 78),Z713,Z713⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1132,Z1132⟩,⟨Z2059,Z6326,Z2059,Z2059⟩,⟨(R u121 Z2934 121),(R Z7358 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨(R u91 Z1376 91),Z5371,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2235,(R (R Z6670 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3158,(R (R Z7577 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z546,(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),Z546,Z546⟩,⟨(R u96 Z1644 96),(R (R Z5790 u45 45) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2506 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,(R (R Z7843 u46 46) u47 47),Z3505,Z3505⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4889 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1919 u109 109),Z6034,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2752 117),Z7076,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4154 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1181 u95 95),(R Z5135 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2082,Z6382,Z2082,Z2082⟩,⟨(R u57 Z2953 57),Z7439,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4608,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5414,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2266 u42 42),Z6725,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4766 u78 78) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,(R (R Z5830 u45 45) u109 109),Z1712,Z1712⟩,⟨Z2611,(R (R Z6916 u64 64) u128 128),Z2611,Z2611⟩,Z3587⟩,⟨⟨(R Z916 u86 86),(R (R Z4907 u79 79) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1964,Z6114,Z1964,Z1964⟩,⟨(R u117 Z2785 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4237,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R Z5188 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2177 106),(R Z6486 u116 116),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3010 57),(R Z7477 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,(R (R Z4647 u45 45) u109 109),Z387,Z387⟩,⟨Z1472,(R (R Z5565 u45 45) u109 109),Z1472,Z1472⟩,⟨(R u106 Z2386 106),Z6767,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3357,(R (R Z7753 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z655,(R Z4838 u78 78),Z655,Z655⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨Z2672,Z6976,Z2672,Z2672⟩,Z3644⟩,⟨⟨(R u4 Z984 4),(R Z4975 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),Z6178,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2836 117),(R Z7193 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4017 u45 45) u78 78) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R (R (R Z5035 u45 45) u79 79) u109 109),Z1082,Z1082⟩,⟨Z2033,(R Z6284 u47 47),Z2033,Z2033⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z7298 u95 95),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4390 u45 45) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1326,Z5310,Z1326,Z1326⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u106 Z470 106),Z4698,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1521 u32 32),Z5699,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2481,Z6833,Z2481,Z2481⟩,⟨Z3428,(R (R Z7822 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z722,(R (R (R Z4876 u45 45) u78 78) u109 109),Z722,Z722⟩,⟨(R u68 Z1851 68),Z5986,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z7038,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R Z5081 u86 86),Z1146,Z1146⟩,⟨Z2065,(R Z6340 u47 47),Z2065,Z2065⟩,⟨(R u121 Z2938 121),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,Z4529,Z304,Z304⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5396 u45 45) u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2239,(R (R Z6686 u64 64) u128 128),Z2239,Z2239⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7622 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4747 u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5794 u45 45) u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R Z4893 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨(R u53 Z2756 53),(R Z7080 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4170 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5166 u45 45) u86 86) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6422,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7449 u46 46),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4622 u45 45) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5521,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2271 106),Z6734,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7696 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4785 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1743 106),(R (R Z5834 u45 45) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6934,Z2635,Z2635⟩,Z3594⟩,⟨⟨(R Z942 u27 27),(R (R Z4919 u79 79) u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4250,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5192 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2181 106),Z6506,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z3027 121),(R (R Z7484 u46 46) u116 116),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4658,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u95 95),Z5584,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2432,(R Z6775 u46 46),Z2432,Z2432⟩,⟨Z3375,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4845 u78 78),Z663,Z663⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨Z2678,(R (R Z6991 u64 64) u128 128),Z2678,Z2678⟩,Z3651⟩,⟨⟨(R u4 Z990 4),(R Z4995 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u117 Z2846 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29631 ok29631)
