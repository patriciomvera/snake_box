import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s14521 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 101166210285606) (lf 155659) (lf 155659)) (lf 9002857885867424759972) (lf 57731139018789) (lf 3506557)) (node (node (lf 1543675923) (lf 14764720220) (lf 1543675923) (lf 1543675923)) (lf 14161584323) (lf 925805) (lf 102266258800686)) (node (lf 12819095695) (lf 100949364644900102929465414) (lf 1108019663920054450) (lf 1022413883174158368)) (node (lf 12550791339) (lf 1108004270018969750) (lf 3211569) (lf 96766553096206))) (node (node (node (lf 109962438312080) (lf 855785090578890808) (lf 109962438312080) (lf 109962438312080)) (lf 12416614552) (lf 13208364209366475784230) (lf 1409068)) (node (lf 10256777031044749778962) (lf 118211393151171) (lf 8523751535) (lf 138550948364346)) (node (lf 8338730055520019054755) (lf 7583965263) (lf 2072701) (lf 1022435873809694758)) (node (lf 34637904994343) (lf 1810643) (lf 3244369) (lf 7231952420594004721684))) (node (node (node (lf 1171471) (lf 114361826410556) (lf 1171471) (lf 1171471)) (lf 68723570860085) (lf 132506789404901) (lf 2080894)) (node (lf 10805780629) (lf 5973352521) (lf 17114718415) (lf 138553901154406)) (node (lf 1035923583082487970) (lf 1761491) (lf 140204310388927) (lf 12617474108)) (node (lf 8781505959783715651726) (lf 52232641437727) (lf 3391845) (lf 7969822184643240591382))) (node (node (node (lf 3288473613) (lf 118760409858116) (lf 3288473613) (lf 3288473613)) (lf 69823216705583) (lf 614443) (lf 113260301500446)) (node (lf 34636831121431) (lf 13893197963) (lf 1085498367919390896) (lf 1022413881966198798)) (node (lf 11879653541) (lf 52232775720983) (lf 3244303) (lf 7674566187574735667212)) (node (lf 483379) (lf 123709890961617) (lf 3391859) (lf 828750298675085344)))) (node (node (node (node (lf 1335443) (lf 103365904662576) (lf 1335443) (lf 1335443)) (lf 9002857885867424645268) (lf 134706081112293) (lf 3441023)) (node (lf 12013723795) (lf 6778593349) (lf 1024109) (lf 139649654702126)) (node (lf 10625756950164884619280) (lf 114912858300559) (lf 138554908639412) (lf 1022425977802244128)) (node (lf 24741897609229) (lf 729175) (lf 3359035) (lf 846754801579950094))) (node (node (node (lf 11476770955) (lf 7969885253729721565240) (lf 11476770955) (lf 11476770955)) (lf 1531963) (lf 9076870068535266394310) (lf 138550545711156)) (node (lf 117658348617879) (lf 963883583378350274) (lf 7449927759) (lf 126457662455886)) (node (lf 125906229436579) (lf 132506252353737) (lf 14020088513050138345532) (lf 1022431476434206768)) (node (lf 91277957943850287122169894) (lf 794717) (lf 3490133) (lf 855765299369590804))) (node (node (node (lf 113811198713999) (lf 127555966140476) (lf 113811198713999) (lf 113811198713999)) (lf 139100906021045) (lf 1080992019110461608) (lf 131955757547606)) (node (lf 14563942553) (lf 14027399367) (lf 62129454063665) (lf 8486529212276024311894)) (node (lf 2751782949) (lf 1728659) (lf 17114710206) (lf 1022435876628267088)) (node (lf 62125695688749) (lf 12913288357932668928030) (lf 3408231) (lf 103364159832086))) (node (node (node (lf 5436219409) (lf 8560226107782356140102) (lf 5436219409) (lf 5436219409)) (lf 8523341855) (lf 1941707) (lf 138549069316126)) (node (lf 52231030448159) (lf 5436383245) (lf 679987) (lf 1022413882368851988)) (node (lf 15637815465) (lf 12617996333166656897094) (lf 3162391) (lf 103363488743436)) (node (lf 12550824099) (lf 123709823844560) (lf 3252619) (lf 882793494203629600)))) (node (node (node (node (lf 598033) (lf 114361021104176) (lf 598033) (lf 598033)) (lf 4228177943) (lf 9003074085041039229124) (lf 102265185058846)) (node (lf 1220629) (lf 125357748953282) (lf 16980517101) (lf 125356405981236)) (node (lf 1008894837821472912) (lf 131405532684431) (lf 139654554501334) (lf 124805307940896)) (node (lf 103915728511117) (lf 123709622509769) (lf 3350935) (lf 108861181181966))) (node (node (node (lf 13624270987) (lf 114361557975096) (lf 13624270987) (lf 13624270987)) (lf 12819341499) (lf 1908841) (lf 139650460008506)) (node (lf 2214797333) (lf 1646665) (lf 7449731119) (lf 131955757547606)) (node (lf 810742502202319010) (lf 1080978823360086160) (lf 139104597409980) (lf 11812167728)) (node (lf 97318524477583) (lf 16913268957) (lf 3162463) (lf 120956211920916))) (node (node (node (lf 927837190414786698) (lf 972881979425620030) (lf 927837190414786698) (lf 927837190414786698)) (lf 138551150198964) (lf 1080992018976014504) (lf 131956697071716)) (node (lf 12550660235) (lf 14564270277) (lf 132507192074417) (lf 1022408384273760268)) (node (lf 7046766629) (lf 6241853461) (lf 3514795) (lf 14496325720)) (node (lf 132503030849705) (lf 53332690018385) (lf 3457387) (lf 120956346138646))) (node (node (node (lf 14026940559) (lf 8117540284307098763344) (lf 14026940559) (lf 14026940559)) (lf 140200551768223) (lf 1958059) (lf 98967589650476)) (node (lf 52231030431759) (lf 12249124497688330010636) (lf 2007251) (lf 1022405086409916438)) (node (lf 3959791659) (lf 119311441748167) (lf 3326231) (lf 120955675049996)) (node (lf 31339638464533) (lf 123709555343520) (lf 3449251) (lf 120957017227296)))) (node (node (node (node (lf 1646737) (lf 127555160834096) (lf 1646737) (lf 1646737)) (lf 466997) (lf 9003074083391570215076) (lf 126454441230366)) (node (lf 12080816274) (lf 56630687948871) (lf 16980484269) (lf 113262180548666)) (node (lf 123156108083344) (lf 1071971074416623758) (lf 25233653816) (lf 1022413883442593828)) (node (lf 8707655931444491223180) (lf 123159866687640) (lf 3342663) (lf 127552879132686))) (node (node (node (lf 1206988890464952330) (lf 127555697705016) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 12819325099) (lf 7047258185) (lf 1867876)) (node (lf 10268893333) (lf 7047028807) (lf 16175194287) (lf 126459138850916)) (node (lf 96218610196643) (lf 1728595) (lf 2089087) (lf 972878682836893752)) (node (lf 105015105872015) (lf 69825498701903) (lf 3473761) (lf 91269531746326))) (node (node (node (lf 1140973581) (lf 127556100358206) (lf 1140973581) (lf 1140973581)) (lf 1564735) (lf 909411) (lf 139654083887216)) (node (lf 1532043) (lf 15638143177) (lf 132506789224625) (lf 124803965763596)) (node (lf 11342766245) (lf 1531274456747098132) (lf 3260681) (lf 1859678)) (node (lf 1080961229026295952) (lf 53332555800609) (lf 3441009) (lf 96767761055776))) (node (node (node (lf 11879587985) (lf 127557308317776) (lf 11879587985) (lf 11879587985)) (lf 1597507) (lf 1071986468854513834) (lf 126455380754476)) (node (lf 88521357582479) (lf 52232238784583) (lf 2023603) (lf 1022438071759241238)) (node (lf 11745468587) (lf 135804250415255) (lf 3277089) (lf 82472901722126)) (node (lf 103916265447589) (lf 1876195) (lf 3391869) (lf 6789194543922755797030))))) (node (node (node (node (node (lf 548875) (lf 104464745218086) (lf 548875) (lf 548875)) (lf 9002857885867424759956) (lf 13134568226422340206660) (lf 3359103)) (node (node (lf 10134659219) (lf 127558113624156) (lf 10134659219) (lf 10134659219)) (lf 14161633475) (lf 7584194605) (lf 113261375242286)) (node (lf 855771900802154638) (lf 100949364644900102929465358) (lf 16980549861) (lf 1022418281220735008)) (node (lf 12550758563) (lf 1108003719927611542) (lf 3375413) (lf 7010591488410552565774))) (node (node (node (lf 1006739467) (lf 104465953177656) (lf 1006739467) (lf 1006739467)) (lf 101716906541208) (lf 131407277777095) (lf 1425454)) (node (lf 118208171548823) (lf 127007486173379) (lf 7584211023) (lf 139650460008506)) (node (lf 1351717) (lf 7584096337) (lf 1711436586065690716) (lf 15235072038)) (node (lf 26941189316623) (lf 1810635) (lf 3260753) (lf 7969822183543728963604))) (node (node (node (lf 43433863667727) (lf 118759872987196) (lf 43433863667727) (lf 43433863667727)) (lf 68723570860077) (lf 132506789404841) (lf 123159127523406)) (node (lf 12416393365) (lf 7047094345) (lf 17114718383) (lf 138554572243056)) (node (lf 126455112851618) (lf 14430134467) (lf 17114775790) (lf 1022431477373730878)) (node (lf 8781505959783715618958) (lf 69825364418591) (lf 3424613) (lf 828744801116946454))) (node (node (node (lf 5435957261) (lf 120959433146436) (lf 5435957261) (lf 5435957261)) (lf 69823216705567) (lf 109412288176133264657432618) (lf 117658348077086)) (node (lf 52229017165847) (lf 1663171) (lf 1085498367650955440) (lf 1022418280012775438)) (node (lf 12416524453) (lf 48934106488855) (lf 3260687) (lf 87970325725196)) (node (lf 12550840499) (lf 123709890961569) (lf 3424627) (lf 101165807632416)))) (node (node (node (node (lf 1597587) (lf 104465416306736) (lf 1597587) (lf 1597587)) (lf 4228325415) (lf 128108474179749) (lf 3473791)) (node (lf 14161207443) (lf 6778593349) (lf 8389500973) (lf 8855401021365870575662)) (node (lf 10625756950164884619280) (lf 114912858267791) (lf 17114783975) (lf 1022431475360464928)) (node (lf 103915728511147) (lf 6510288983) (lf 3391803) (lf 103363622961166))) (node (node (node (lf 13624254603) (lf 891813887597920312) (lf 13624254603) (lf 13624254603)) (lf 94905178124558541550665770) (lf 9076870068535266394278) (lf 139650057355316)) (node (lf 117658348609682) (lf 1035941177416278210) (lf 7449927727) (lf 131955220676686)) (node (lf 99517413531813) (lf 132506252353681) (lf 139104664395965) (lf 1022435874480783408)) (node (lf 91277957943849737030778894) (lf 8389402717) (lf 3408215) (lf 107762072190996))) (node (node (node (lf 113811198828687) (lf 882809986878046270) (lf 113811198828687) (lf 113811198828687)) (lf 139100906021037) (lf 8855486620552901755048) (lf 138552827412566)) (node (lf 14564139161) (lf 14564270279) (lf 13577312605488510992464) (lf 1022395190134030348)) (node (lf 3288670247) (lf 5973368901) (lf 140204243271870) (lf 13959454800)) (node (lf 62125695688721) (lf 1843297) (lf 3424615) (lf 104463671476246))) (node (node (node (lf 9731956877) (lf 114362497499206) (lf 9731956877) (lf 9731956877)) (lf 105015911243935) (lf 1941675) (lf 139648580960286)) (node (lf 34636696838159) (lf 6241787917) (lf 1666398938913718322) (lf 1022431474555158548)) (node (lf 15637881001) (lf 12617996333166656897046) (lf 3211543) (lf 104463000387596)) (node (lf 1482805) (lf 1013430876934635680) (lf 3375481) (lf 107762877497376)))) (node (node (node (node (lf 1188989886728962064) (lf 118759067680816) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1396149972701069334) (lf 9003074085041039229092) (lf 1294366)) (node (lf 1243022086067363858) (lf 15302435010) (lf 16175177901) (lf 126455917625396)) (node (lf 123156108132504) (lf 1071971074416656582) (lf 7047159865) (lf 1044959918857977888)) (node (lf 130304812884133) (lf 123709622509721) (lf 3547567) (lf 114358739402766))) (node (node (node (lf 1400971) (lf 8117540271112959230008) (lf 1400971) (lf 1400971)) (lf 12685107379) (lf 7047274597) (lf 1687630)) (node (lf 3825410069) (lf 4899528773) (lf 16175194343) (lf 138552827412566)) (node (lf 1026915284316102818) (lf 1080987069898670224) (lf 139104597278908) (lf 1022421581366280248)) (node (lf 105015240155279) (lf 53332690001999) (lf 3277151) (lf 127553281785876))) (node (node (node (lf 927837191354318991) (lf 118760007204926) (lf 927837191354318991) (lf 927837191354318991)) (lf 138551150198956) (lf 909421) (lf 139653278580836)) (node (lf 1302667) (lf 15638012101) (lf 132507191877809) (lf 1022413881831981068)) (node (lf 3825606697) (lf 5973254165) (lf 3178761) (lf 15235481688)) (node (lf 132503030849681) (lf 53332690018337) (lf 3285391) (lf 10067099670))) (node (node (node (lf 10805715085) (lf 118761215164496) (lf 10805715085) (lf 10805715085)) (lf 105015844126878) (lf 1859787) (lf 102266124582956)) (node (lf 10805829783) (lf 12249124504285802479628) (lf 2007219) (lf 1022418280549646358)) (node (lf 3959808043) (lf 119311441748119) (lf 3178785) (lf 127552744914956)) (node (lf 11363464596172608782372) (lf 1013430876934635680) (lf 3187075) (lf 10738188320)))) (node (node (node (node (lf 1384601) (lf 103366441533496) (lf 1384601) (lf 1384601)) (lf 466985) (lf 57731273252903) (lf 131951999451166)) (node (lf 12080840853) (lf 12027664488512367419458) (lf 1135039063399366828) (lf 117660227125306)) (node (lf 2617548835) (lf 1071970524325265550) (lf 1024123) (lf 15235055652)) (node (lf 8707709976289488486540) (lf 119311374549144) (lf 3457357) (lf 82473304375316))) (node (node (node (lf 9664831626) (lf 104466221613116) (lf 9664831626) (lf 9664831626)) (lf 855787295844221098) (lf 7047258153) (lf 1884262)) (node (lf 10805780631) (lf 5436416069) (lf 17114718439) (lf 131956697071716)) (node (lf 127005338443943) (lf 712787) (lf 1720444884832075870) (lf 12348842040)) (node (lf 7010555477762724118670) (lf 53332689936415) (lf 3490145) (lf 96767089967126))) (node (node (node (lf 2214731791) (lf 8560181070686570725444) (lf 2214731791) (lf 2214731791)) (lf 4228341807) (lf 909387) (lf 94568603549726)) (node (lf 102265185779850) (lf 647243) (lf 1085498367919587536) (lf 1044959917515800588)) (node (lf 11879653543) (lf 1531274456746983444) (lf 3195149) (lf 15571116136)) (node (lf 1080961228892078224) (lf 53332555735073) (lf 3457393) (lf 7010591498306157215776))) (node (node (node (lf 14027071633) (lf 120960775323736) (lf 14027071633) (lf 14027071633)) (lf 4765294659) (lf 1941613) (lf 138550008840236)) (node (lf 105014166282383) (lf 44535523106831) (lf 1859795) (lf 15234940950)) (node (lf 11611234467) (lf 1108004270019068102) (lf 3195173) (lf 6789122473134578204686)) (node (lf 134702591025301) (lf 1892579) (lf 3416479) (lf 8560081975002093977638))))) (node (node (node (node (node (lf 1161964990027153418) (lf 8560118009296671146032) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 9002839869819446395028) (lf 13134568226422340206628) (lf 3383707)) (node (node (lf 1220755) (lf 15570108510) (lf 1220755) (lf 1220755)) (lf 8338874188302428700867) (lf 8389501029) (lf 131953073193006)) (node (lf 1318945) (lf 100949364644899552838074382) (lf 16980549813) (lf 1022421579755667488)) (node (lf 12550758539) (lf 1777753) (lf 3424565) (lf 828740403070435342))) (node (node (node (lf 9597722763) (lf 7969876246530466807864) (lf 9597722763) (lf 9597722763)) (lf 12416516248) (lf 135805324288199) (lf 1474612)) (node (lf 86871620378770) (lf 127008023044291) (lf 7584210991) (lf 8855401027962940342330)) (node (lf 10773132750418941878306) (lf 101553901350691461298454544) (lf 1711436586065690684) (lf 1022418282294476848)) (node (lf 34637904994319) (lf 14765670602) (lf 3375445) (lf 8117396136133673811988))) (node (node (node (lf 9961593097067841052682) (lf 120958896275516) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 68723570810925) (lf 132506789388457) (lf 139651802185806)) (node (lf 14563877013) (lf 7047159881) (lf 16040714415) (lf 9298122896727891165262)) (node (lf 126455515512999) (lf 14430134419) (lf 140204243271870) (lf 15235317828)) (node (lf 8781505959233624260750) (lf 69825364353055) (lf 3457381) (lf 101165136543766))) (node (node (node (lf 3288604689) (lf 13154107460) (lf 3288604689) (lf 3288604689)) (lf 4228243487) (lf 1958125) (lf 123155906297886)) (node (lf 34636831121423) (lf 1663115) (lf 1085497268139327664) (lf 1022431474152505358)) (node (lf 15637749925) (lf 52232641470487) (lf 3195157) (lf 7674638245168773726220)) (node (lf 12148170915) (lf 123709890896033) (lf 3506547) (lf 103364830920736)))) (node (node (node (node (lf 1597603) (lf 107763951239216) (lf 1597603) (lf 1597603)) (lf 4228325399) (lf 134706081079461) (lf 3506559)) (node (lf 1466515) (lf 827461) (lf 892973) (lf 102266661453876)) (node (lf 1297089471455625232) (lf 131405666967695) (lf 17114783959) (lf 1022435873407041568)) (node (lf 103915460059301) (lf 794713) (lf 3440955) (lf 104463134605326))) (node (node (node (lf 1171595) (lf 7969930289725995352120) (lf 1171595) (lf 1171595)) (lf 11585104751533025091634) (lf 8781695141208057757862) (lf 1523770)) (node (lf 1677910037) (lf 1035945575462789314) (lf 8523735119) (lf 138552290541646)) (node (lf 125906229469349) (lf 1080987069898670280) (lf 139104127525053) (lf 11811971120)) (node (lf 97318524510351) (lf 1024093) (lf 3424599) (lf 114359142055956))) (node (node (node (lf 783713206245908618) (lf 107764890763326) (lf 783713206245908618) (lf 783713206245908618)) (lf 139100905971885) (lf 1049465172316979368) (lf 139652339056726)) (node (lf 12550660243) (lf 15638012103) (lf 13577312605488510992432) (lf 1022398488668962828)) (node (lf 3825541159) (lf 5973368853) (lf 3162371) (lf 15235416144)) (node (lf 11215841098488869093392) (lf 53332690051161) (lf 3457383) (lf 882787996645490710))) (node (node (node (lf 10805715087) (lf 13288325190) (lf 10805715087) (lf 10805715087)) (lf 140200551866543) (lf 1958115) (lf 8855464062964560855070)) (node (lf 52228882882575) (lf 6241689613) (lf 2023669) (lf 9932922900)) (node (lf 1400875) (lf 12617969311018801217558) (lf 3227927) (lf 107761535320076)) (node (lf 31339638579221) (lf 123709823844512) (lf 3408249) (lf 114359947362336)))) (node (node (node (node (lf 1253521) (lf 120958090969136) (lf 1253521) (lf 1253521)) (lf 1515577) (lf 8707908163813707907236) (lf 113260301500446)) (node (lf 10201768082) (lf 15302459589) (lf 16980484325) (lf 138550545711156)) (node (lf 123156108132496) (lf 936862535504150670) (lf 25233784920) (lf 10738229280)) (node (lf 6936768500368374268044) (lf 123159866687688) (lf 3162439) (lf 120955809267726))) (node (node (node (lf 1663115) (lf 972878680890736696) (lf 1663115) (lf 1663115)) (lf 12685107371) (lf 7584161895) (lf 1753174)) (node (lf 3825475609) (lf 5436416071) (lf 17114734831) (lf 138553498501216)) (node (lf 1026919682362613922) (lf 8855446076609906933904) (lf 139104060407996) (lf 972878681226281016)) (node (lf 131403519221903) (lf 69825498701911) (lf 3342687) (lf 6789122477532624715798))) (node (node (node (lf 927837191354310794) (lf 120959030493246) (lf 927837191354310794) (lf 927837191354310794)) (lf 1135011022429913260) (lf 893027) (lf 131956831289446)) (node (lf 1532063) (lf 14564335817) (lf 132507057856689) (lf 1022425976460066828)) (node (lf 7046832169) (lf 6241689621) (lf 3211529) (lf 14764761180)) (node (lf 132503030833321) (lf 53332689952801) (lf 3375473) (lf 127553416003606))) (node (node (node (lf 11879456909) (lf 120960238452816) (lf 11879456909) (lf 11879456909)) (lf 139650796044446) (lf 1859755) (lf 113261241024556)) (node (lf 10805829775) (lf 12249124504285399777292) (lf 2023651) (lf 1022431474689376278)) (node (lf 3959775267) (lf 135804250415303) (lf 3211553) (lf 6789077437138304417806)) (node (lf 11363464596172608782356) (lf 827491) (lf 3219847) (lf 127554087092256)))) (node (node (node (node (lf 1646745) (lf 7231979461982978293816) (lf 1646745) (lf 1646745)) (lf 466969) (lf 13208364209916567371846) (lf 138549069316126)) (node (lf 1237015) (lf 12027736550504451858498) (lf 1957999) (lf 126456320278586)) (node (lf 11208532131) (lf 1712209) (lf 1040507) (lf 1022418281623388198)) (node (lf 8707709976289488437388) (lf 1008925627905540248) (lf 3440975) (lf 96766955749396))) (node (node (node (lf 11543879818) (lf 107764756545596) (lf 11543879818) (lf 11543879818)) (lf 1548349) (lf 7584161865) (lf 1966192)) (node (lf 12416393367) (lf 5973286981) (lf 16040911055) (lf 138553766936676)) (node (lf 127005338427555) (lf 680003) (lf 1720444884832075838) (lf 15235219512)) (node (lf 8781505959783715651750) (lf 69825498701855) (lf 3514795) (lf 7010591492808599076886))) (node (node (node (lf 5435957263) (lf 8560226106682844512324) (lf 5435957263) (lf 5435957263)) (lf 4228341791) (lf 909355) (lf 95668115193886)) (node (lf 1302559) (lf 13893198019) (lf 1085498367919587504) (lf 15234859020)) (node (lf 12416524455) (lf 1761367) (lf 3162383) (lf 78074720927756)) (node (lf 434227) (lf 53332287299617) (lf 3482023) (lf 7674674284960909033504))) (node (node (node (lf 14027202705) (lf 14496284760) (lf 14027202705) (lf 14027202705)) (lf 13356277955) (lf 7584194661) (lf 139649520484396)) (node (lf 10671546511) (lf 52232238784527) (lf 1859763) (lf 1022407286104293408)) (node (lf 12550774955) (lf 972895731106496662) (lf 3359023) (lf 87970459942926)) (node (lf 134702859460773) (lf 1859779) (lf 3441021) (lf 96768163708966))))) (node (node (node (node (node (lf 1597579) (lf 101166881374256) (lf 1597579) (lf 1597579)) (lf 9002857884217955877012) (lf 13134568224772871192612) (lf 3408255)) (node (lf 1237139) (lf 1613893) (lf 893029) (lf 138550143057966)) (node (lf 1297054836638023696) (lf 114912858300615) (lf 16443547829) (lf 1022424878290599968)) (node (lf 1417261) (lf 6510288983) (lf 3473719) (lf 101164599672846))) (node (node (node (lf 1155211) (lf 8117450199120411656248) (lf 1155211) (lf 1155211)) (lf 101716906541208) (lf 128108608413863) (lf 125356405981236)) (node (lf 117657945956498) (lf 127008023109831) (lf 8523735143) (lf 117661569302606)) (node (lf 99517413499043) (lf 132506252353743) (lf 1711436586065559612) (lf 1022424879364341808)) (node (lf 34637770711055) (lf 1810525) (lf 3424597) (lf 103364025614356))) (node (node (node (lf 9961593105864873607183) (lf 12617236540) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 103916399665325) (lf 1080992019110461640) (lf 126458199326806)) (node (lf 12416458905) (lf 13490512069) (lf 1974385) (lf 9298239990318203011150)) (node (lf 1384489) (lf 1728707) (lf 17114775742) (lf 15235334214)) (node (lf 1450033) (lf 12913153249393488019486) (lf 3359079) (lf 846759199626461206))) (node (node (node (lf 5436088337) (lf 127556503011396) (lf 5436088337) (lf 5436088337)) (lf 8523341871) (lf 1941731) (lf 126454441230366)) (node (lf 52229017165839) (lf 6241787973) (lf 811059) (lf 1022399588717477908)) (node (lf 12416589993) (lf 52232641372183) (lf 3227925) (lf 96766418878476)) (node (lf 12148170899) (lf 123709622460577) (lf 3539315) (lf 104464342564896)))) (node (node (node (node (lf 106663500726410) (lf 108863462883376) (lf 106663500726410) (lf 106663500726410)) (lf 3825524759) (lf 130307497435301) (lf 3539327)) (node (lf 1728659) (lf 13423386818) (lf 16175177957) (lf 113261777895476)) (node (lf 88521290481808) (lf 113813078204559) (lf 16577781975) (lf 1022438072430329888)) (node (lf 103915728511141) (lf 729113) (lf 3522875) (lf 107761669537806))) (node (node (node (lf 11476787339) (lf 936849883871707192) (lf 11476787339) (lf 11476787339)) (lf 11585104751532957909034) (lf 9076870067985174806694) (lf 131953878499386)) (node (lf 2214797335) (lf 1035945575865450695) (lf 8523735087) (lf 139651802185806)) (node (lf 125906229502117) (lf 1008921229322158224) (lf 139104597410012) (lf 15235153968)) (node (lf 105015240155303) (lf 16980386013) (lf 3473751) (lf 118757188632596))) (node (node (node (lf 927828394321764490) (lf 114361960628286) (lf 927828394321764490) (lf 927828394321764490)) (lf 103916332548268) (lf 1080992019110232232) (lf 131956428636256)) (node (lf 1302675) (lf 14027399365) (lf 13577312605488510795824) (lf 1022399588180606988)) (node (lf 7046766631) (lf 6241853509) (lf 3416479) (lf 1022438076188426328)) (node (lf 132503030849709) (lf 53332690051105) (lf 3391851) (lf 114359276273686))) (node (node (node (lf 11879456911) (lf 127556637229126) (lf 11879456911) (lf 11879456911)) (lf 140200551866527) (lf 1958091) (lf 95669054717996)) (node (lf 52231030431767) (lf 12249124504285802479684) (lf 2007267) (lf 15234924564)) (node (lf 3154485291) (lf 12617996332616565440534) (lf 3277079) (lf 114358605185036)) (node (lf 33538930286613) (lf 123709823778976) (lf 3424633) (lf 118757993938976)))) (node (node (node (node (lf 1384593) (lf 11811930160) (lf 1384593) (lf 1384593)) (lf 3825639465) (lf 9003056068993060733092) (lf 117658348077086)) (node (lf 98966248267922) (lf 1630279) (lf 15906676909) (lf 8855364995867386429492)) (node (lf 1008894837821472912) (lf 1071971074416656526) (lf 25233784888) (lf 15235022880)) (node (lf 8707709976289488486564) (lf 1008925627905540248) (lf 3260743) (lf 9530228750))) (node (node (node (lf 1155085) (lf 12348801080) (lf 1155085) (lf 1155085)) (lf 12819325107) (lf 7584161893) (lf 1835104)) (node (lf 5973155865) (lf 5973286983) (lf 16175194319) (lf 139653010145376)) (node (lf 6912598055) (lf 1080987069898621072) (lf 1139544861982818492) (lf 1022435875017654328)) (node (lf 105015105904783) (lf 53332690001951) (lf 3375457) (lf 87970996813846))) (node (node (node (lf 1187857) (lf 12751454270) (lf 1187857) (lf 1187857)) (lf 138551150149804) (lf 892971) (lf 139653412798566)) (node (lf 1532051) (lf 15638077641) (lf 132507057660081) (lf 1022431474018287628)) (node (lf 7046897705) (lf 1531274456747098180) (lf 3227913) (lf 15235514460)) (node (lf 797232803100295312) (lf 53332555800657) (lf 3408241) (lf 7674638256163890004000))) (node (node (node (lf 14026940557) (lf 13959413840) (lf 14026940557) (lf 14026940557)) (lf 139650795946142) (lf 1663147) (lf 117659287601196)) (node (lf 12819112095) (lf 1695823) (lf 2023635) (lf 1022435872735952918)) (node (lf 3959775243) (lf 119311441649815) (lf 3244321) (lf 6936651389728249266190)) (node (lf 101716973740181) (lf 843875) (lf 3375485) (lf 114360215797796)))) (node (node (node (node (lf 1646761) (lf 8117423177522647384120) (lf 1646761) (lf 1646761)) (lf 12416614568) (lf 13208364209916567371814) (lf 139648580960286)) (node (lf 5838725143) (lf 118211393167559) (lf 7584211047) (lf 131953878499386)) (node (lf 12013838499) (lf 6510223439) (lf 1007675) (lf 1022431475763118118)) (node (lf 1433647) (lf 123159866572952) (lf 3457359) (lf 7010591491709087449108))) (node (node (node (lf 11543904397) (lf 108864268189756) (lf 11543904397) (lf 11543904397)) (lf 33539064504365) (lf 7584161833) (lf 2064508)) (node (lf 14563877015) (lf 7047028805) (lf 16040911023) (lf 131956831289446)) (node (lf 95668787273890) (lf 679955) (lf 1720444884831944766) (lf 12617277500)) (node (lf 8781442908838841073806) (lf 69825364418639) (lf 3375461) (lf 7305739397988488773654))) (node (node (node (lf 2214731789) (lf 114362363281476) (lf 2214731789) (lf 2214731789)) (lf 8523341883) (lf 811051) (lf 102265185058846)) (node (lf 18144022421519) (lf 1695947) (lf 8892402629997261095088) (lf 1022405085873045518)) (node (lf 15637749927) (lf 52232775721031) (lf 3211535) (lf 6493974566855176880140)) (node (lf 3959857203) (lf 12986944728738600517712) (lf 3359091) (lf 7969822190140798730272))) (node (node (node (lf 7674638256168252850316) (lf 127557845188696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 13624713411) (lf 8389533805) (lf 98967723868206)) (node (lf 12819095703) (lf 52232104501263) (lf 1728691) (lf 1022408385615937568)) (node (lf 11745452195) (lf 1108004270019068054) (lf 3457327) (lf 91268994875406)) (node (lf 6936804533563976614036) (lf 1859747) (lf 3473789) (lf 8560118003799113007142))))))
set_option maxRecDepth 524288 in
private def p14521 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x168227fc4f909fe0dfa4b4c0150449172616385c8863f0c7c3554967818a026a4b2c073007d258e05d80a892c301b4029495f8aca15aa4aec487080d256e00a81d892b312f428782a7082914fe134853e92af1414298495582f2066a4a9c17908f1101e1468406825f04bc10348fb8a0e23ea4a8c5230c0614fa49dc5470a9213e449d494f8a1e140248dc4bd1235253605c80a4882704bc209494b8a1e10624a4c3f711bd251e2e18518928b15342fb48c7918e041a4a1c01b073d0dae04f833b06d5250623b819a927f0784116493d817e02a249dc471047524e60638224926f005419b493583c6080a499c50d0a95064e0c98478926302ec052492f825e125c018492d849214da495c4c508f124a619d8356924f08c413a492583c614021acc18104ed07b62d385c311be0d640f685189247181c2a7852292431214291491f82fa22a248ec127032d246e153831285030a0414749198a1612ec2a14917886224561c285149227180c292411f823e04c2300c5a90c010a7e00e829f0722179c1be4911892a140c29748c991921454487c5bd0bd523de24a88f6921b00b4026490b8a9e17b2484c1630449241e0438905817a0292481c0cb073d2406219851691ff060411d4055805a015247ec4330bbf121c2ef48fb825e080247cc495082123de281841091eb00b402748a7874a11a42974893810e036a443c4c30b75181626185488bf7122429145d3863e174a2f9c2df075e0e922f8c07100a517be26085ba8bd31df40708778889705a422545e7810e02922f2c3410749177e14684028b5b05a4227459d8982150a1b4c59d0b5a0da218ac46f0629172613e82ac844308842e445dd871214522edc3f911e905be0e4816e8667097c19945d38952221a2e3c3f7112516861fb85a0827305fc09c440387ea100a20ec3f7083914fe28e853e883f0fdc20f45c18bf617022a6c6050a9916f630285c68ac7174c2b145a38ba6168a2cbc5d30b2d15b62f4856c8acf17a42b345a98b7a16a2231c5dd08c517462ee85da8b8717c42f745858be216122d3c5f10b4d16d62f885c28b2316442da45998b221662002c5f3000916c62f985b089d7179c27545538bca13aa2a6c5df09d5004e2a980128457147c115422f8a3e08ba116c51f0459148e28d85228a53146c294440587ea1012203c3f5080d07060bc81c0885f130c2e843bf895a0efa216c159114d04861ff8120850b0ff4142442b87f610ba209c3f90825105e1fc841688530fec216441987f610aa20ac3fb08510d161fc841480630fe420c40058a9a0012017c04d005e00c423c418588ea06140c1850106860d140074893894e107a184c071061223da183c307112523de018804e91eb0ffc23a8135033123ce3c681a3100523c606481188b7f04542df48ef87ee12ac09b841e91db1214292c51b0a49149e28d852691d712dc19384e091d312cc26e459f8bba167a1b8c3710a01178e2f883390bc5172e2e585f10b3917162ee85c491cf09a432f45a1894e10722abc5e90aae004a2aac3250b42004a092c0130aaa049246ec5c30be217f2346c377020515a62f985688bc317ec2f084ea8ce31a3433982410ce11a3612182450d1917d646e856c8acb17d42b2410d8aee0432472c0810141238e05f80a491c30cac01048df8be2178e2f184ea8abb17cc2ae48dd8bd215da46dc25f0d41156e2fa855a8af7032403c80208aab15ec2aa45a18aae17a42d048d980e2008246bc0cb004107060e784b90381235627b83a49177130c45d45458a1612ec2a248d38a3e097c29f48d180f2045a2d6c5f10b59164e03e80208b1f164c2c745cd8bba1732457c51f04be22ba467c51f03c2097411548cd8b1217da465c01f03b522c61fb88b08427027c10948c985321072463c5790ab3156400945d184da1522231c5d108c5231625a854291870ebc29985f989e20e922ddc50d0a85153e2a785f88aa3060423c404b80960c5a1ccc4b50a910e562a885ba8703021c055436b870e0daa0e2c395003a0e6209cc13903890df61c084f706f914f6257851d04ce14f2170c2e105ba003a460c51d0a46180c45fc51d094e14f2210c3f7084122f61fd84bd054e143c21748bb84da15120a0c3fb07fe050245cc03501ae0b8c0074283806a0a0c047800e916f06a430445d587fa0ffc00743bf877e14ea2cdc5dd0b3515f626685f90bf6175a241c1150ba905be241816f099a15f430285d4916b1284459c51d0a7922b61fc8503092a104a301c8ad0c0506a62f885ca82df05bc0e481a88443088423148b185321082457c1e1045514ee28e853a915b18142fb457f8bba15fa2acc5d30ab108260ac811d026907fe0ff84f3041122ae2b285f50ae922a60f1823a914f047409948a582fa11e2451c273098609d2450c143001a0ab244fc0c7021d1fd63fa84c90fd915ee2fa857a913b056408e81428b2b17cc2ca489b892a140c298489985ae00821cbc015072d225e262831a912b033c069800e91270b8c15545898c0a1622199c51d03c208bc444853c865b0cb400c83329123078c103441187f21042447c56d0bd215822dbc1150b6d22361a0888b85be0e92444c6070b1717ec2c545cf863e0f7a110c5fb0b9d087e110801b043d045630286028227044c00a8114910f0ecc16d82990601112600a801b03b5111e223801f0891) (q (ReplayFast.packedGroup 6 0x25e60938120919f149446688ce832f05f40cb492392f222d2477c43311dd230e29a8469118500f6013803c9227244c45948e186522382061c47f1245025e0618096858b0b14519494d81062532273c45909cd05be252816e9487078452149e9892627a2088c0c1022108fe11f8624947b0ef429f4245848a18824fdc0bf1479102e0b2840a930703244fd406b80d6260a522c2d1051d274628688ba935311f44d448e5815a2392163c2c713a10a461688290925f141c497430785920c1a307c25f0c1e22ba521c17104be08aa3c2c0df01c61e12491c9231165288e0f38a2292ab073c4aa4957849a255a22bc45308ae2222520c2d9073d235e0b388d6885312fc2144a3f82d2114251ec379014d004e1608069002501de03b803e88170b4c2054a3b898a243251cc009014d28de2348316946b059c4ad82249467055c518c0b70aad01d603a803e945f01bc4864a2d88ca11c40cb4a2b84fe0a3a514c07b11e1289e0388050913305a444c4a25806a00cc23c4a2383ca003a4c7c11d131d0cbe038832e9443035c0074971898625c20d6c1ad00de00ba494c3ad1251287e16d82ee943b0b2415541c38182043a0ddc1c308e206ea4eac49513a924fe303858b127d286e03688f4943303044c54a17800e002c06d48c9871223224ccc2bb04f60be44cc4a1594120c52509c28f141209fc189499180ce0432047c08f1321276600d89d8940f09ec5034a1185f2281a507c01b002e043a2acc2cb00410c662ac85790211067603b803a832b0654235819c853b0c6414e430f81920c3a205c40b0899283606582248beb17d40854a0b81960b641cd407380e600ea455c0931156041a504c27d058e0a3a503c2b50535281607980a89407008c02c804494030b2c15449ff810e029a4ccc3670535260e4c1826b13311526260854893f70b541f3839c83f702144fd40018ab600020fbc01500320e7a04bc09703ee07ec280402b81c6189a014c029005611e24e5c15913950c46080890c861f01cc010427184e204fa0dac30f062211e20d6c1ad036a11e24fec01b003a109c22749fb818a02521cbc019072d226603e8898857b0af42ac4135893213bc09a853093f300b42ea48e791ce1a8c12e866a91cf097c47349f780b61b924fac3f907f61aec21a86b892ff0fe41ff897e93e703141cf49f1812a080a4f6c0b9010602524b8c2710a95049610f89710449046e08d812493d7030c4c546d780be019c36b40018aca00024f0c167044926660128050928715bc0504227802e0054113473d803a007c1134135826a13bc24c8707875e14ba04dc0c10135026604280988ddf0a3431c45db859e0a420eac3f907fe278209ac63707f20fec0ea85db05aa04d44a1844c8cab10043834627815e028209ac1d50bb60b5412683f907fe12641cf89670036032c09a875b07f2195439e86ef0e3627ac0f8c1f10c4d176e1c6875283ab09341fc83fb093207544cc85db11e2046400e801b089a1d6c3a985130e79075624c89ed03aa0fec1fc84470caa1d6a0eac46d07f20fec26d84e103aa0b64226465593e20fe41fd86518caa10cc32849f187f20fec4f7c435086e1ae2148c3f907fa0a424f6c7530e9a0f7438b49eb88da0fe41fe84db09ba1d6c0c7871b08021d14167829093d307540b584dc93cf083c37849e58c0e162c11649e380ee0cda067c0d3019d27860b1813493bf01dc4c440cf819e17524ccc5db133127760e784dc93b7009c2ea45db802e01e403985da93b3005c08c49d785ae136403e833493ab140c29b44138a0e104a4c6c0bf1319274e05f8377139d274613e8290939f0b2c1cd49cd85be0c5a4e5c11d026108ee0f481830475272601881650821271e06a80a489af01b448644d389ae134c23c44e5892209244ab44e389ca1194271490b8a46242c28a49c5883a145414b838506f5232625183f7086a23224e1c0bd015116f62de85f6938317fc2e884ca937f049c2eb49bd854e143c1bd410d8aae04324ddc4970335183e2c7860f116526e616f83128b0305840eb41cd80c2073401c855b0b01269e4d385148b0b1454487841c869b22cc22e822a83eb16142e188df03ea0d3428c49b78a1e10524dac4b50b7526ce0ee854c93630b4c14849af8862071c26645d783c6175a4d6c0d70baf224410080c3012917062e085d692f325e430449ab886e10144d38516935310dc20149a78b8217b24d2c1151165268e12085248907120c29d4413892e104a4d0c32d066e01c418d411180f60f9c088408b81160224280499f804a01ac01d459980da03d40874571891e113218cc5990ae10c5618a8318933b0f7443e499b80fa0cda4adc01b12b526660638118932b03244ca80190231265e26182710a912656064839c910b13244424993810e238a2bec47f0af9076600f81d893230234280498f82b204fa000c093000200e24c6c377014d262e04280949313009c01d498785562616287837e8abf156c2af495f8126257c0504983804a01ac02749818a3e139c231860b1165139e273888991662224115497f82c204d22bec57d0a4525f60b181328cf71a5433d823f0d4125ee1a0837e92f3170c28b497788a622ca4bac54d0bd525ce25b831692e3030c103496f803a007c1124969802e25a24b6c0bd044925ae2458524916f242c29345918b2215c22d0c8bf116e) (ReplayFast.packedGroup 6 0x132a178c4ad08c5098e29185f7022a1624131427f8bda17ac2a7811512ed098e54c88b2845f132c52a82f083331414299417784be078428f822f06660e942c684590bc505d63048219128d05c605188e082db12644ab40cf875e230a014c2a7153d0016067823d0a4a097c0f084eb069a115c273833f067a170c34a816d00521b0c25088b51522183c30586bd02ee05d42e88005082500a611e8525019e097c0f0816d069a170c4448687097200a431b838d0a2a10c424989dc8053033c11e852503c2222434384b904be139c34a834d0b6a05b42498179039e09fc35e85df12ba23f421881230d82137c0cc83fb065600a20b6c22904a5033e131816d047a097c0f084eb11120d3419c833b0b8617cc31b838d0a2a10c41ca824d111614b4253860f02e219bc26280ce894f128425388af0d610e5611e81e104c6139c44489a9119a19fa131c16d047a097c0f08263049a196c31b838d09d60ce434b83a7072a1aa625084ad0d551a5e28288a68cb7141412f81e1075e13ac19c833b0d5212b449f88b284c705b411e825f03c2139c4f2869682db1c1c4db824d047a1414248825f03c214bc1d78637071a13ac1a6833b0b86145421886210c6a05c44ac860f094e18ea067c2df03c2183c131816d02e2196c06784788e0f26dc28287070c6e0e34126823d13751aa633a86a702e2183c1d284a708e60b94171894f0d5126ee28284910a5e0e9c1ca860d895a18ca1cac25f0c1e22cc0b8860d0cea0e542e7c3b90b9d1c1e2488706936f08f42738624935308a412748cf854e0e0a457c9590d7d1a5e45a88b3095a1a5a292c1e104be115c29288af119d268e234846f09b9254e28784bf0831154e1fa828d0aa5253e511894e924705f44dd49138c16171444a48cf88ae244a457c5f708ba1624457416f886a04dc0b748cd85be13144a945f987f6253a294c4bf136d13362fc852e81130224055445f919a14a2009c4b31351001621880051246145426584cd043a086c00941f58a36086412089a3119e17f422f81f492d711fc28d8523128a17fc2fe85c50b8625aa554c3c312a12a9e2838a5c954b0a942154aa388fe148a4d6c1e3135925161fa894512412a86150828494bb0e2452e490f8432243a4a7c341129d139e10c825f03c2147c1a684e703e92a4654888b48a2f10d40d485c3083e082c28b4a9b817e2902547c341153516be1fb8a8e884310842d749af82fe26ba54fc50f06820e0c1bd84150146290254ec99f03312a3e21a8a689353123c547458f895a163a061c4a1018525ae21b89a8845705c4121896b119a08aa231c2db08c52a6e28782a7137a264c1c14a9988ba08ba54bc137083d2a56303854f150529a619d8a6894bf0fec223875a80e70cec52f4027804e01ca52ec54d0b4a17ac52e488984c212bc0b988889527289406d426384c627944594a91886e0fd428e860b0c1217142e189a911bd2a3e22084dc951b11c40cd4a8b891e10424bbc9770a452a261c48852950f12b41e2853a8b8f10cc2e3491792b2245c4de4a858926066a4b5c24312d52a0e1d685fa94fb14344b88a7c9503179423785ba8123121c0484a7f80ee01d427045918b220f1a53eca71114616ea53dc4910a5d29e61678312880f130c4994091842a0a342da85a7080e177c091851303fe02441ad49a58f6221ec1a9886289d71474275458f934a17da1a6c58d069913ae27384eb11be163c1a6c6090699139e22f84e680a3040c016805094ef1e2c07387e48aa312e42a84a75908620f41a987a694e70b441cf4a718a1a151a0ecc01903b129be11a84789207092448141178192045a3edca4105b21f6a536c26d11fd29ae25d841494d325d42ee4953893204d44a94a6785a20a52532c50d12e1298e24a803094c30e344d3c895086e269a481c26d13851cf639e890294bf0e2452ec5dd14aa0d5a52dc4b904ed29665118500935f04f44d74a57898a0c5a52ac431050e10424d4c515069626a20fac1dd03e9107e24f8435083d16a61908a1e80970b7c025455386ae16a42a94a53868214024bcc4a30f4924be26282df08f1225614689a8904b131418947db803611423e3ca4711291e9619084ca8b83128c21b847d051a0c844d485c1099505ee0f2817a8f4312ec28584188f131e243d087a482f705ec4bc42d382f209fe1fc8497125e09fc16947b5827a0482169c92f08260b4c147412f8a0e04ba246c0e70fb5089e113889e88c7123423147a382ce075a3c4c7a506a20d5441247778f121f1c07387768f13038c06f87888f0b1e143da47a18f420d3c3d147b58fc21ed4076877a8f0b1e143e180e70ee9247e123891e921f04dc4874a51913e005c49c49ab92b6209a01dc47d135500a6014803a84ff09fc23c429384fe0a4a527c26b138529365048416949700644f8c01d021d20ce1c48518854b0a940074829803e0e6a0dec1bd0376131447a482780f2043a3e0c8350f820d9c41447a590661e941a988269393282420882cd12f9238e471838292fb27242278410921f127c21a841f121e145a448c06f03b510862e684208097131402545d783c6175c042889112fa080a2ebc1e30bae04cc00d816313e1292624984e08aff15fc2c3491d82f624724d7c4bf037a26bc20c49c3830222a2054c9c3015202e41014405890a1012523c34705c60e92519c1250401))) (q (ReplayFast.packedGroup 6 0x25520c4c507058e299c178417981ea286a025c04b0c8102ce21b84a5039215f2025c18908fe0a341d68a830bfa169c2e180b30bfe17142ef843b087217dc08a859b0a9e12140258179077a0f140e0845b04d222ca0e0c2f505de018c2aa40b3871e1464059835a8313012c23f84f102f20f141e185050382062435686b300521b020e0c26902f1062620a88be82f307f40bc84f111160e9c23f8189124217fc2e281c111fa18ea0e0c47f09e2062406a8029000a162c34d418981aa1414292417983fa14140fa847f02f2035400286a10d32163c490417981aa096423f828d090e14140fa85390a3a0fd446d89210a9e17fc2e2895d0246099c0bc84170312001434c4179800a1a0434f81c102f2073c2498a9c805325644de83b5153600a20fec27f04b2149c23f850509e60014133858d0cbe197447f818103fa035c06c87b5054a108213fc5a10a4e012c23f84df0b5e0c9431b83ab04fd0c96242835d07960f1c2d9828d15060eb42a785a30bfe17dc2e2859b022a177c459843908b60bd41778063064916be26f84ad152a22ca26fc5050cd109fe13f84df0cc1149e29385a188fe14142c6c6690b16198a293c47f0a0a13cc29382590cd20014133865d0cce197c2c688ff047a23b22c6c5ff0bfa17342e185c704162402293c66708fe10cc27884ed0a4d162e1c48589851a2a0c30089288b0b10cc2c245538a0a1aca2a7c89511ba2a0a29fc4370f49149e2d088bf052e18241bd85c31229149600286a0882b16fc47e404b8096001428286a101aa1052025c005082a11fc24283ad051a2a0c4a885ff0bee099c2cd81150a76116c25682ef063a035434c804b0d0114461c68636882b144423f8505082a149448986c2882b1054292c5110a0a14fc3344415882a182c2e2851108fe141447e86c0882b13b4259860b0b8a11fc283828d0bbe10c420a451188fe147c242851112a1147e13486128a2b0a8418945118a0a07d2178c4f109da0dea115c2df045506262cd82db03120bc2275c44d09c5108627884ed11c60dea1b7c42106dd105620a82c710c9139e05888aa89bf13c448b4451859a059422844bb89aa11e2253c2d7089911fe283863888f711fc21a890a883f11fc20f85bd0a4506260c482f488c71304189445d805a224a22cc2cb0559115e03c81da88ab1e5c06f87d288a707742f04305851a219a153c2a7139105262cf83048237052408d44178cfa097c3394413832201d2203c8130f3a0d4c406439584ee22a21b6c2a30a210ce60c0892a85a7035413b427187f2297a115c32712e5088e1d782230a5e1334276846f0a85088e232846911aa150a10ec4650b75078627688c482df142c535412d83c2147c0b7812d043a101c111821904560eb4314422b825a0e9c488822a84470e2419d82228457101c19d821d03c2147c10f833904e21a441fa8a69086608aa111c8330bda178439d8751019620a41114271843220cc39d8974843b04b41d68005025a19040b781e10a3e0e9c31f850514f6246431a863b0b5e18f210dc5431146151a0bbc01d072904b6096833b080d04b610d812d0672078428f821d0bfa2524169838902ee08aa10ec5270482189210dc1e1025a05bc10d8637038a0e343a88270843704b40b781e1079609c41fb84550a4617f42d385c30eaa0b4c1c488330bba1d441ab821d04360f8c1f082bf0e2a26443a542d3867205bc48c864684e3147c4a288df0bfa148c23d8635154e18e2115c9190d2504b6096833902de08ac31b81c5071a1d42115c3f70eaa24641d786c0825b078428f85e10bda0db428c8219080e104c096869505a61a42096c413080e078428f854d0b4a0db41ab82870bc217b428a8431025a08ac138850511f218e2096c413080e078428f854d0b4a0ce41b68357050e17842f68515086216bc20b812d0d79105e28288f912321ae2115c6c30d761414115412d825a1b02209c51f03c20db42a9440782de18d21b6c16f071218d2138c6bd091e2a9a096c5070672142c25d81e10a3e17842a68a690b561694218835714d610641438297082e0db4094812d013e1514138866885a7140c115c49514b908a61d7891082df0ce40b783a7150107d61d6863e82df0ce44da8339123205bc0fa863d0c76188c54185bd152d07d60f0816f0672101c12c822b14ca18f423f896b0452184c0fa86248453130c31082d30c7105be19c850d118a05bc19c822914fa246431e86250c46243c31d416f88260ce4114845314fa29c448c863d0c42188c12c816f0c75114e4da8338882705b431f434f869e1eaa1dac34105be22344de83e112350e5600a8330867300143204263924216f447740a58116029211fc287086223da0bbc219048222dc28c40918102257a014c50f119d001611f800511a6097c459849d08ba024416f8177075e18dc1da8263005218d2131c00504be22fc31d423f800a097c459845308ba078431f823f04c60e9c0bb423f85be0242014c029151d024612f80050c1a22ca002c339047e141404883af067200142994091867208fc28286090b86001431b8533071a0e9c28c80910672001444d434d937a18ea19fc4910a6908fe19f86070b16188411f8a42867f0ce424c8957067d02460488638867f0ce424c8005067e18dc1d78534867f18242e1838d0a320cf610c862486732a5431f43338942) (q (ReplayFast.packedGroup 6 0xbbe21a89c4847f12042e8859b05de08fc265421387f2125c23c41ab8a4207d20a4c0430962084c0d5858708c205222afc059083900ae040802a8aab275c1c988988a9f012c496415f82be0082163c2c714f20a52191c99d10ed0c7e191831e8a87193c19086428a7f0f541e988728a7712dc4e642e383ca04ca13fc2e304fd146610c85188883007449b442d885a110444e453982ca05ac102444188822a2a0b1c16702c606520a0c3b902811496133854e808f0bf4023451d84de24ea284c161040113f64478a0289f712d452d447d85aa164a0fec5e901d603943db418388fa07f2019c0330305024e0568092861701c4185434386862a8226bc04b126912b602589248403012c10042078096081a101c04b04051296025850888eb03d426b445f8096175a054c04b0151116e02589ac889712042d4444385b205a42bd40938102024a20ec0ed015a02041b380031285106e20d866b07761aba20dc3bd077219820c1c18314410ffe12982570466081602582048537110c4744245848a1892001c5630b2e0114001829a87fb039c084430b8616013a13cc279051d0aae18384d2853b006400b844e84f7128c14c8435083a172c180424185760b0c42d422d80f6070a0efc0ff120d062609b818883ab12dc19389b88363180c551419d8ee6219c17488788283173c2db840281f714344bd405785560e0a012c1df075a1224120845f0459004600880571311004636e81410022018402c86e10a7201841bd82870949004636e80590022015c012853b01f61bc436f86ff0422155438240fb818e2782012c141004a1b7402c80110a7614940ce80fb0df6083c39140fb8a761b8c07d853e833b14ec060819d06f61bdc1a986e6833b144439b820f0e41050636e80630e9a015c01288f10dba018402c80110dbe1c040ea8011033a050428e87130e121bc416a805706f60a1c27a84fb07f20fec388838306ce1b2425688d702c213f40628432804b1b74008837b004a06c41f383e105da1c3a0d8c0630e99009627a84fb06fe1b74008837b004a06c414e827b0de20f9417686f8853b0dec38683e505da1d3a13dc06100b200441bd83f907f609ec36f87010e1206740a083630a3a0a34364427b86f60f9417687568363009436e805900c6004423684730e161b9407a831300ae23d2012c6dd00b2018c1bd81b10dca1d2429c83530dd50046008805f00b600941fe86d70d9606740a086db0da2075436a841b07fe1b3c1bd81d50daa09ec29c86cd0db2038c1b3829d11c90ffe02f83fd00b6116c36543fd80ce277c01285a102821c7c02b855f0dea08442aa874283ab0c2c1fd83fd1439067616b844a804b019403385430b461ca4012819c8337051c0aa815702a21c9423a83f908ce0ffc38c819b03a916be037855483b7131c0ed45a380ca017c36945a180ce27da29fc71d0a7e1cca1bdc7450b460a4427a846d08e613ec1fc82c706f60c4c3a3874d0ea61d6417c85a08b47176c3a24091815a0242225c3f907f6112a15bc2b71461112e26c844a890f1d6c243874c8b430d7c353458f87ce28a22c6c0bb1409157e04389da8073157c01c44df8596137a2bfc2d513e50a2e00d898a83630fec1fe828a8283056c0d881408afb008c01c455583660c422a9c0c7104d13f627e84ef090a080c4bf40fb81f623422a7c25f0d01150e02d80650dc114fe10886f28a770fec1ff815b0285149629287028a730ffc1fe802d010a003a29bc23104a1149e07f894c820f15cc083452593ce1bfa28ec7090dfe106c3894507844a007c1cf45058eb61d14200871a894b129439541f984b61a8a0cdc13303f2066a279c0f3021d137e1fd83fd06ee0ab226ec0bb021d12b632a86fc894b1ba41a98726890f1324397448587f20ffc0c7847f82c204ca22dc08713f1115e0fb82d506691146235847109b910ee02f84398162041a21bc2d511c20e7a219c2d511b110ae3f8887b07ba21d220bc465146d0f6e1ed83d910e510562448435138217ea202c79305fe21aa17dc87710da0bec3cb42e585be0b92201c4ad0a750fd6165898d06ee002c15443b582c2115a1c7c5d5009614041a389bf001d0d6e24c85368357084c2bf81aa864b03fc4c94029868200a2178c21f10450b96260831a85170b24156427f809611cc1728a5884c7097c45a413f8096263c09f815d0401072e02582070406058c49c4189895222c2097c24703c604bc4f588fa816710ac22884188097062402584ed0b3a02cc1c4804b08fe141427689a70b122314363418981660e2423f85890096078423f85050b821b0a08dc12d0d3102ce059850505e202cc1da804b136a11fc2a782f481670fd40c4847f090a24842ff85c504fe012c1da89b5051607ac27685431232127419284050246098c059857d038e072c08d835b0cf1046e20f847b071e046a131c2630d7d0c9621b84330d7d062602583b5136a0c94025891908fe10dc2e0818887eb0e9c0258a81076b13b402588c50aa611fc2a786b086b7091c51643258a0a1b0a182c12d0d350a2e02584ed118a0a2c02584ed060a1a2c45d812d0d490c16342804b09da22ec53e42f5825a1a7a145c04b0a0a0a2c34382f113a21aca178c12d0d410a2e2a7847e8313012c276859d08fe141c28286c5136a0624223830484ff0a2c21c840283fb128c29f41c18926) (ReplayFast.packedGroup 6 0xdec14384c704e214144fa403181be018400884c702aa00c406f8011098e14b408f8153031624ba0c7c21d0a5d00c606f80610022131c0188155823e064417d403181be131c008811f049a1cf44b3818f0a5a14ac0308031115a299c18f885f0f5a20c43fb8879080207c2018c2d9148201a451f80bf0a1e0a04018415392b607641cf40578832015a08fc44903ee232c1cf40df80c2004420983b109f9018600884c705aa266a008c06101be121c16a89f3098e278c1bd858f023e1d6c38b819b057e1bec00885a9118e038c3ac411f80c2037c24384c705aa11b423984df1341037e030829108ce0fec27784c701bd034e47981a1034a1dfa052c0ef01e21de2030c2e300c20b642638a41003602fc227850f01a60ec4295852d068202941c184231449034e263806105b2290400d844f0a1e02fc3ed82e3076214ac29683410746034c2fc83830502168c211811f0061045e29281f902a50296047823301b5018603082d5098e07dc19b406183ee029406e8989022e27b40a7833101e6063423d80610162055431b411781ba07dc19888f10baa176c1ae847b03f6063401585690ae610ea052c2e3022e02fc1bc83b10a5602920aac3d51022055443c411783ee0cc44c485db06ba07dc08b847b00c2038c0fd845903190d0e06e81128587005c4c4415585860554463404d8d1a0c52003c007009a1152171c1fb06860b8c1d6888d063d0b8e1a18911098e299c3ed839d05c617321a1c4c7111a115a002c61f000a184202ec05b07f9011e02e804685bb0b741a1422f890208ba20ac49f0829158e2878aa48abf175c427453f8042288c29c42338466294a283c0cb0a0d14ce0b2812085030a04504838289fb17942df82e685f70bec17344f58ee21ec43ca87d109fa2392241c80b0f760834403446186f2040a22cc8e50ad215cc21c44058c8218cc1dc8636873b219c2ef880c866321dc442881685f7244453342e386aa0632128c4610405090611b82748437120c267414b82961fc20d5c0711219052e3b182ed0fd50436338867a800307ec00040df85b225f4223406985b216b2026c0e701c61de2012c563080a0bea005c05d00d21e02000c00107362622003c7b70fe603b43be4001838a088c26380070b7616dc302842f0002086c50684f90bba080c0124007898e001c1ce8251098e001c16a839b0661001e48c84c70b7a00040d580df038a0b8c48c85bb0736043422c80070016013421780da821b283423d818d0162167427a84c10a920f2c030831308d216fc01781b90482052c08642e38002037c144c39b11e9037e000893d1232131c2de89190a7e06ac00080df05c506ae2f189830192000448c84c7021e209c036829d0baa173448c853f03260004175893d0abd000600084c70736071448c838505120b541f083310b3a06ac27685328513000448c89970b76051426385bd0b6e28340a585e901ba0e140c6806108f602c40d5889b14ce27bc43386390512231a000c4c70736071400082d507c20cc4128c59d09ee222a000c919132e131c2de85b70bd207141e580dd0baa0634030847b016204242ba822301aa094412981eb030e00022f4c39b0b760714064898307c6008416882e6840f081c0658202840f080c4848206873b0b541f0839c8bc70f8c4ca455f85861f3c3b787ad10d621dc2af87928bc3040402a402584b218b431f80250c4916a605880af0f350c861908632820f1ddc3f240df88f6041c06f84c90b5107a60f4800e829309940a445a98b521fb22efc4c910bd17761298251031e283410245db8faa1eec26487ce8baf132442c420f8422083c411420b8f961ee410587c48bab1d9c3b984c90edd173e05f8a38831b06343ce439d88820e720c6c7b309921eb208fc18d023d173643a88150992220a2e5c8150f3a0d5440645c785aa0cda1d6c3ad10e911ee3fa87d8835718fc31d81ab08f50b8e30c86171192185203fc15f037201fa0ffc20305c607fa2e2c6210392188a11dc23b001d0eb61d483ad0d6916fe1688a2a8b77007c2dd439b803200541cd45bd85b2113c2ddc01b073516de0ec895b073516d623489408a871194546431f898e0c7c2a1419385960aba0c6c18d0325118e4ff810282d305a4448443d8d06072433a4063817e27fa030c06300c1090621e824110d20acc42e4065855a118a031c06500c50186031806900c21d8229fc315059614fa120c2b5048116ce227844702ca298a29fc4c1062f0c5c18a82dd0559056e0ad802081bf1f643c080df0f7507f60fe878d0fce037c3e543238a7e0c8a161c2c310f20ae443542c385860ad4437406380c6017c033876480c71d7c03187d68b531e4c06f87ce8b4707940f38a23054a0a122d0c50f113900e601c8a028b2702f44ff41078faa037c3cc4045808a1574083415780e2125a0a9c5250d11053e1658377029b02fc1ce414b829a053c0aa814b0ffd053e0a687f9029e20120a6c14d02ae054c3fd441d85fe10722c3c2b505f210722afc2ff0abd0b9e2c385930ee20b9c3b6459385d20bac431458790be1dbc17688748ac70bec17e82f90f2112c6002865888c304b4230441f892214c20a4c13707820a640a4425f826e107a12ec1e304ba18b212dc25b0c45097612e84f904be096c4b8862284bf097c3204497859e0cda12ec46104ba184a230c1e30c59)))) (q (q (ReplayFast.packedGroup 6 0x2c2c3880f04b2203450c879d04ba20541a8881303be09f412f835d142a280212fca190f3a205c3c080ed03be204417e83cb0b22239212eca190f3a096440681df10220f8c40b8813058209743c0800b083a2824407425d80da03d423a8179098a27c45094259850e286420383e30b95077e1f3881307ca20541a8810594321e7202ec7d9102a096402e82a504be02c4082805d019609cc0f781df0b261eec04985650aea04242dd82ac83bf012c1ae80910f76077c1b983791016097421142a593d61e72082c81510260f6408282a4855b019c02d881108661e02152c3ed0c6d09ce0f5825f843e0176403821904be201c05a881503de0414309810101fe1e043dd881700ba0f3c2ba86370aca0fb4049826383f61e7212fc81503de0414405861304c61894025825d090603f40438817079e18dc1f680bf08c627ec12f42638432201a0f7c1ef0f76038c40b41ef81ba205c07380e90f02202c4a68087120a00b43ce880701b608c426b880903de189212fc373084501761e7805c84b30f3c40b4107820e1f020f0c3dd1069075e1ea83d3105906c60f0841e82eb09dc27d81be815700141f6408b811602aa0abc31b02ae0c4a0a9c00507d5041e1b18361105502a600280a90c2600041cd893d020e01cc21782f4820f24642dd839b07c224f429084b50732054c083842f03ae124c1d1842a820f09cc18a81b3020d02a605481b10c2502a6309800507360e1449e83a700e60e8c0ba8455091e096428f80a90831096632685890ca505d613a825902e9054e0a9836c84b309a4129c8570fce038c3e54221896e0c5a0d2c04b14650626249842a82ef0b8428a800e82e7214442583530f5100161d78004822b246431d40d19316135a002c3f1000a246408a899701a205dc4da83270c4618fc28d86330c5a18ec0b9863482ef001408a899712320e9c0c440d1932e09bc030854907320344513817708c506260d2862282e70fdc254817309120b6c1108188822b07c41f88005085e06ac08a89b5070207b60038612834b18fc31d825f0c79045630983f1000a0e9c08a817704c5045621781ab12320c7419385ef0702001c30e8619082a186a061c2ad05c90016002863e80e72434003400587f200141d3834d0c8100161f88005064e0e9c1df851b0c9a0e2419d858b15061d4432985fd091e169c2e181ed00e6012c315400581860fc41d382530132122429185f7022a17f42e185ff0ba2166c28d831d080205dc1a586a911660fe412c81f9034a09a400241a58d520c7431e826301ae036419981a508620a921a5c6450c56287c28c835306961bb44d942538912148c2fb81150bfa0d0418e804b08020dec35488b304ba17e412980d50a3d094e129819086f70dec0ba850f0891100624485230bee04541a0831d137a0dec1fc863d0a3e22d2131c46d0bce001a061c3a70362190431e80c301aa098a0d8c489074e190406e851f03622aa432441b183621002236c07111e90dee32c84150cad08361bd820c88cf0dec537432386f60c8a22cc37b15250aae1bd82aa86730dec19c41ad86f606b222bc37b14a511561bd8550889b0dec497444986f612b2047c37b011d06d61bd81b4812f0dec04b443b86f6134a045c37b011500be1bd802e88570dec452442786f611e2211c37b0a011066244895088270b7c412440184d222d21b7c4e906dd0fe606a81f0869b0d3454185f7022a184c5438632869b0bdc2448341069a147c46043bf8c6a2a0c2fb8115077e18ca1a6c34d0c65069630e8619154623040d285fc84c70fe4551425384c622d20d2c5170c31041e12981a5020d098e13185170d390a9628789af054a14a21fec2df14ad0fe62fb811504c618b2061c61d0c3e147c06141f1825a18b2054c3c30c69022625781f080b30224054403980b200e21b5c3b706d505fe25f817e871f078c1c7407f835e01fa1bdc37b07f21bba1fdc16504010db625a83da84231094223420d89a212ea105c20b041a0842142c36d0509083e401820f0f950f6e271857109c10f5e259844c879b004400041a7834e21ca1d6c491067e14c41f18334875708c412742118422200211dc0d104750ea610c8694834f132443f40d381a6202c3fe81a70f010dc625b841709c10d6e4c3837c866b13b4278837e86470dd41b842918522109c14e4135826a05f424c85430b6a11e2163c32d10ed0986137854883e305cc130898082ff05fc0f8429385260b1a18fc8430f920d8442343158972073c52442fb84960d6a171c46908de136a16cc55f10150a4616689fd02bd0a064f7865084e3007400a8334849b0934138416989aa05a2126c323049909c619187ee84cf0b3c5154265862628ec18a424d8fe60f443f6424390ae03843e94039804600e2119c3550f5d08760f784e683f3188c13381f8808b016c02241f984ca187a0f8c13d037d076623581be8343068431b414187520e340a041d183a210aa0e9c2450c7d06963168621048618fa0d0c1a1034907461ed87ef07ae1fb20d1c3ab0c7d06860d081a2834b1fc443d83d31101068e3f983d910f906861e683cf0fdd066e234846f09c10646258862e8317054c2754175825a18c20aac77903461ee20a9c2d905aa138a08fc1751479037e10c868e80d307440e9802080c309bc53840318462040a008c4c7002200c41fd848500d2) (q (ReplayFast.packedGroup 6 0xb5400583cb0299017e031800b810e1f94423800b00be210c1e9863680bf02fc00580870fca211c02f83d510820b541cf405f8c6e002e04380ab010e1f9402d83cb13260d7402f80bf010e1f9405a80b11036002c3d3405f81ba017c04387e5108e04242b985b1078d017e05b805f017502de04380ab016d02ee05d80cd05ee211c1bb883f05fe11b43c540cd816e021c055893d016e021c17b884701fa1e2c17e82ff108220fc16482a901560f8452340bb810e02dc17b884710820fc417c80ba816f18dc05b80870fca211c1ea83d31082210c16a814c816f0bdc04387e5108e02dc066884307a6199453b80e9078a20ec2f088870d6d033617b884706ee20fc17c82ff10821e2c16a832e816f021c3f288470c6e0f4c421805f819a03f43c5405b80be016c05b8768819b211c17b82ff01770fd441f40b7933e1e2a044c1e70401010641080ed0f0500de2e2863c8047008c31f8633006e2a545438040806f00dc32040478292027c1e0829906dd00de48c863b0c66008c01b8435094612044bc88c90bb2192c0d485c30a1a0d041774037864200dc1d38414806f18cc01181f50642170416d84a30902291c31f84150bf617fc2cd85d108960bcc26584cf050e00dc21881c70c7218ec28585450f4205bc02385e5068211a413f8537068a16d44e54047800218d41548389059221c2011c6330642008c02385c10c72088c31b82db094627541d3823f0b7214441ef83bb0081011e011863301120ebc4ea80468113008c44d86370c6629840a086528047008c3198503008f170431c40238642131c011832d016e0f34288887280470ebc11e863305b60c8401180471232063c31d827b0c69011e1908633047a008c2638223065a18dc1e683b30776074431a861301e603ea011c64100460f14020c3f90c25008e32082db0946120420180470c16071c044859b0b3e17440cf83030602060c1998041052e18e42188435087e1254456822f0c76008c214817f039a04ec0f881870a9e04c2044c5c50c460bec044862c816f101419084c7058d02be05d84f2814f033411d40a181b20e3a04bc3e50009017602e87df0fba0f443f0408381b20d1c510406b8972270c0f1804b0302124c0c481cf0382065c48e82e1050601ac21185a1037d020648f82f080cf11c42358071005d01760eb81e1105d011e250821a808b02340f480da807317240ab40318096288c2114021825a0984316401f85be08ac25b81ad11d5002e041805d014d000e00587d90006019a005c1ef0c26000e022800b0fb200840ef803100061e0400f84330196120c00181010f0100c600180fd0f01000e00587d901ba011c02d804503f61e7440b80030f7603fc21c86370ae60f542ae881113be1d9c50182f70766101453886348007205c001800b0fb201140fd879d00b6011c040809701960e7c15882cb083a203a001c03106ba002c3ec804503f61e74058805b0082037440b80030f76040c47280910ad615a40f5855b0ae604241ea83ab1022061c4ef857d0ecd000e022803106ba002c3ec81fb0f3a016c06e8047017e0ddc539880f101a0bfc15980030af210e2018c04504b2205c04e80470c6e011400587d903f61e7402080dd07aa00c440889df0ece00e417b82ff07660ee4407864d1232064a01cca03007215840c38567049e07ac04940979012002c3ec805b01ba08744034045902e002c3ec881307a6008602386368017205c08280f50f02008440882fd0016011440980c9012e1eec00f80dd008e02b40408587101e0b2c2ac830f0ece280c2b0856d01420d741cb4021808a204c064801f00f60b540104045808e144200fc047002e006c08c8817003e1f640578813016e01140a3801701ba011c1e9825d01fa1e0402d810b0aee15e42ab82c5057a0b0440c880d102209f44d88445092d097612f828b0f3a02bc00f8813016e037407b80ff02021f643dd88170f020d841e9805b0bea00aa00fc01b003e011c1cf41df83be2042022c045101e005c4c4826304ba1f62131c767102e017c3dd80af028e03741b3825f02021e0417f8a030ac215b415b802b04c6204a12fc0af042a120a022c80f015e005c06e809701fa1f643c08817016a0bfc4c487670046011212ec0af012e085407b848283bf0f5440b40af8586201c0b58819015e0afc15c880d101e09f400f828e815f03740a3825d0fb21d9c02f88c70fb202bc05881df0f75097602389d8812f03cc033c047022501761bc8373012d011e033804700b9077e4f6879c82bf0b5c0af4047808e021c3dd406784be077c40983e30fb2011c3dd89ed0f3a02c41f0881100ce07bc40b83cb021215cc2ca825d07220ddc40782f9140e284413c880c84bf0d7412ec1df1026011c12cc0630f75077e02387bb070a0014043c08701e624c2023c1df00ba011c40883e10009011e02381df063a07ec1f8404783be1f64033805d074e02bc0f783cb0e621cb43ce8081008e1d9c08485730aea15a42b2862701260cec0ee854d0b4a00141c282e906ad011e3ce899f03be205c12c83650fb2019c05781ef07961cc4396878105fa04242b985750aba16c42b280470126114c303853d079109660ef87d900ce02bc0f783cb0bea23920efc259101a077c50c879d04ba20541a8881305a2097c23a8179098a284a12fca190f3a205c0ef88110f02) (ReplayFast.packedGroup 6 0xe8c50c806700a605e41ad800d142e050c020807d040a072c12382350266123c2088455041a190403780d30d0501f632080df00df0f140b9405380660f8c5258a0f0682261449c805300cf113c04440538a76007c25b849301760f6a026c033004e0d042f2888d148e283c525835b072215ec0cd863c8067184c015c2530056090c3f9402b81de03a43db4027804e0e4c1c884c7006611a42f28095075e00ac01181fb08d611a42328029082e284c189829d088e00b416e83750426102429f845700a60354022402b806611a401385e507260e4404a804d0056008c20b85af00de02b446b8092805700cc234802703f617941f18095009a0f2c1ae847b031a176c19880230056038c17b8590804f00cc23284690bca02541d7846b009a0d044c2837f06fa13fc00280671432009c1be8a09066a131c042807d04260ed45264085816e000a033ca1908ca11ac23484c7059a113c14882110a720594109812100a6035c06c8177004500ce02684c7068200cc0138067130a0cd41bf837d00e2025450489c9042201f64f7819c80cf019c0198027009a0d741f181fb07ce22340bc88750f2a22043e882fd01da13d2033c3a700cd01c6523888d068226141be8a1d07d100ce019809500cf2234011403387f2008c01485ef07de0e8c02684c703da00cc2098265145e07e413b829d05b100ce0da82a1006607c2026c06b098e01342f2888d01aa11bc07f89330199013604a80d50746021c07e80ff00ce1a340268025023501ae0438993015501660f2817b024e08040ae81a480a302743e087c306be1efa007c13d001d007600e896f01a1004600881c4805f00bc02881e30012138c0fd82030a722832028c05103f600ba028c1e30406036c506802f8012054c032400981aa184c27280c5005e002402c8007016a11b2017c07b113e08b426b4015861201c422a802e8027078c536800901aa016408081e30a3a08b40e54009936a002402880130876277c5424013801204bc0f1805111520054062846f006a004c26b8201010a04ac035827701fe03d4093898f0ac6129a009c9e90449002600a81e301aa004c0048201034a27840b589a28013035400980c500a200542f380fb115209dc27d81e30096099c21681bf1132036c4f080088027014421d81e31152005406284fb04ee179c21380fb016603e400981a480a303540c0827700a1019e00285e480a30054028822501a1014606a8a0f002a03542f3818100ce041200ac08f017208e405181e300960614287818102fa005405380bd09ae0804060807d00a102f6051850f002a006c02580c7024a1e8c028c45108160b7402840b9811e02e406380bd0302019c0f640b98206023c0c0806709ae02e4060810583fa184a081c359011f03541ca81e30036031425c8a4f034a004c04781050172040a082c08f0972080c05e810381f606fc155837c81f700b4185837c811f12e445e895308da13640df40139152012c0d7811d113a004c2878133011e01aa07ac98f12960c1c1be40b5864e02d2062c1e3040e031421b81e3018a03d407d845102d60fea07dc0fb01aa22a40888325020306ac0f640fb83c603e406280f501aa0b5425c8181037e11b4193839e81f305740ac820081eb11f406dc1670a1101f603e8580819b008c0c840cb818e24e44f08a0f02ba09ac2cc81ba8063112450b8030817f0cec2e98299070e0da2046c20309ae07fc046848f08b102ee0b48088816711940ec40b1804e00ee05880b30076135c27b81350b6a28641d281fb000a0ec201dc92302fa2a140ca8123007502de1ce81a706a60632059c0b1032a05f45428543124602dc05d82090166111c19e88388177065409380ba816f05f454285431246065405b80b30412047405dc083089102de491817d150a0a0201dc63d0c720cf401d40b587620682058c163127205f45428163141a0894055844100cb093431b4019921a01540d5801900c900265458008815b01bc0ad40a981522692020c0410f7902a61a8834e80ef291414782cf07d101d605483ee807f2444248807700ea00fc53f84e30032005c1eb405f833209240f8405384aa017a017c053096e00ba04ec09d020d025e07e845c812b0f8404b40938416083a048c44311320fa2044c82310a6144c42c405f821a002a004c1ff012a002423f808880b701b407c84dc8017016c02f809100160df431a405f80b6017c5048a748123016c005831e80b7002c3e4805f0f4e02b43a0873f01220f2c05887e500b602d405b81090ae615d42b4856511ca024c1ae833b03ba085c4d9881b0b06282c0f98151109102de05a809101621f9402d83cb00161f2402f87a7015a042418c8573016e15a442088e507c2211c422836706aa20fc504883c816f0ad415d883f107a09f452240b5816a02c604883e3108a0f9c42082eb004e1da2048c00b0f92024405b80b10fc902de1a180918122002c3e4805f0f4e02dc16882cb107e02ec4728367108d02ee41e884100161f242b785971332211a05bc0b701920e7a05bc09110821f9431b83d5108d02460e2835d05aa017c3d3800b0f920e7c06480cb103602d404881eb067902d63f2800b0f9202c6071884680bf28643f2884700be0f2c1ea83d3108215fc421405f83f602c2005c0870016017c058c0ab0c6d002e04387e5108e0f4c42183d51082))) (q (q (ReplayFast.packedGroup 6 0x4135803b0c26267c003805f00c9008e123802f03c605f445480db0b5e0194135802300860342032c613000e25b429384d680030004169405187360142030c3bd12a1015619e8080801f2284151800e804301544e684bd0041017e00d85e68003131c0004015802a18f202cc4c71355015e046863c805f00bc31e401f803e18f202ac3710c79014e0c5863c809f075431e404d885a18f2025c22b0c79010e2638a348047131c4ad4021898e113a00cc4b70c79004e249863c8023123c31e400b864e18f2004c4c700410016271863c8007004c46280018002000c13686228007000400184c30c45000e009854a8003035400c800100aa067c30980130a8e0e042f0804c8003015406a80130012012c0458449009e167431e8001033e001402b80030392002c02183490f2e014c1e08676801718f40f1819f0d4e10f41238059013e04fc0aa4009809e004c2ce863d00aa00040cf80d5000a087c00580090f0e010c011400b802209140054011833e18f402a80010156015c00882310161015e31e800101aa26ac0554055802e01842f7819f002629c406b82370bc2044c31b84570c2610840038377138e09c41264053848e0282028c0dd00e501360898006808f1f8c41b80e70b5e1e1a01ec5af007500de42b879701d61f4a012c0ef0661005603d807900da0dc2005c01500150066009859c802318141cc863d14e200042a380530c6a18b412d8a88800b00444b08004802700dc029803d004a0cac137826d002602ac286893d003100de012850d007a014c00980ab000209bc1f0826d009a142c27b86131116011a012c05304de00f4286801300ea00a2009c05304de09b42a0803d009a142c28684f912c600dc5078a4b12720154118847500260f6c1108079055e070c01280510396037a009c0530462142c01e8541006e09bc5078a4b00aa24e42868963009a0c9c00982af067a014202ac3e70af60f6a01bc05304da08c413789ab000602c401b40478d0a1afc02386aa80a710bc28680d50702184c2a4805503fa014c10a850b141e051404940538a92143421780d50702015430981fd14a2208c3c380eb0f8900f631b804d0716143406a81c50079013e06a8612807b00f4309404d8a1a18d201cc0150072002a023c1370956011a01fc0f7123d002600483a8807300240e94035801214da019c00907fd00a6004863e8047002435640218012126a00ec009094900660398612802b002412b40118be225841f9400d834600261fc800d002a18dc0048011003218cc31a80bf0229004600a86370022002400cc641028218ca008c009136a008c31e400d802a18dc30980330012106c1db83bb0d4e1a3c1a0850d0892046a004c035002a0024295852d07f2044c16f800d03ee071400880290032119c0f84019802a07141c2849d096e13142e386bf04ca0a5c0a782a70b0a01cc336400d802a18dc1fc8113049a0064220800d061a179c0f64019896e003601a800905be0fe42968467002a18dc089800d04ea239c00c4009802a0fe408980090c6e02640fd898b00960054298824d09221102004c00900660054312850704a1002600e80330c4a094400a80330c4a25a44b78337001207c200ec01507f2044c032401990a6215c1e987e6801b00840198625098217bc16f8015009600fc124890302da06c448c801d007216cc47b845f001a0064061403f8c2617bc00a8637071a0714182803d876e21f201ac03300be1892019c3f9002a18dc01e8035006617bc011403d843200d401980010c2607ac10f863507160edc41a40358c7a0e340198613002a26d40e28635067607ac10f833d0e721cd422985ab06d500ce3208613002a144408f401584460052013c0a9134a08cc430401587f219040198491075e133401a8027067e291c03b80150922007c1d784cd006a0cac19f889f08da017c1d580af0c26147c19e8040806b0fbc1f4819b05c603240484015807e124402f814b0c26093c00a8035007a0bb43ca80e50756215201ec75d01ca08c43b540358f1e0394118884c806719041fc80330452009c1d7805f0c2618f4011888d05be033c1f684cd075624f423282930c7218d414683c30f9a1fa4070884a8067009c11483af1496017c04d829512ca00cc1f382e68067017c113833d0f11009e1d784990a6a092c0f84017807a005c01380950bca11bc3e380d515020d0401980f3012e03fc0b880ab08c204e42df81fb04fe045c10f833d0f3e20741aa881e80670ca419585e508de11dc2348a47111a0d04038839311c2013401984f9053628741c14027802e0254013863d00d601c400b83930722291c2f28035008a22341a0832b11c2013445c81f0809b11bc23b80331346057c29940338aaa056c0b0805709f2048200bc3f900d60d0401980170be60b7c2f7827504ee090411c80d701b213141fe8413067205dc0dc8121009a054c191840d0949013601980170bde09dc1fe85af098a0a7c014803d141e0f6a01ec0270c79005e013863d006601344da827702a60e441c9806904ea08e427d83ef062a138427183af007a123c03f824101b212940ba804f0bf2005c1ed404d806626d413a827709f6032c5078315009a2864493808d03a6002a026c231075900ce309803304d229c4320403380660d0402683e31496283c5388985066a0df427f89391412) (ReplayFast.packedGroup 4 0x2a004c01707f2184c16f838100120ff444b8007141228641f38095004d002600b83f9000a00b4024800f006a113416f8275124e000401c800908b604a4207808314420a14018400f87f2005c1c08613000a00ac50c85990192003c20980950023291c03b8026801f283c0248a4b005a07c400080d70302076c00781bc8017176c01282d8800b002c1fc800502a6005408783f9002600e400c83f90026002c00281531432006c06381f1002e163400f8011003a013c5048057046200cc0268092800b0fe400b804f001600144e780c907dd0016025801707362434005804f005a0e8400f80110b76007400281b307c6184c4e9802a800b001402984250546011421140138026007a01ac1b70621008e01181f08007000c0f840238072000606a8023000200f401a8055067a087c30980ef0f8900d601e8001067a087c01180350c26016c01d80e90fc500ee000802300a900d63098035010e00ec2468782807703c4074877a806b010407880ef0ee9008e01180d5007e184c0008035043e0cf431b81130f0a264c02e89df008e00ea01fc6130002087c19e803d004601ac3c380ed0f8900f6000833d043e20da017c613015624f402840238462267c01e4001848e000401f80230aa6209c06084d68047091c0588001848e00bc011817d1152)) (q (ReplayFast.packedGroup 2 0x5c00380050c26258c0bc800903e208dc1188007004628640e54009806e02943c680ed0f95001e00b83f9000a001c236828902a5001e1fc8613000e0024031815280130e0404a87c70b9e0fb2002c00300120fe413b800500120fe400b802f00b2163450c84750c26283c525800b012a0f9c008400b8042) (ReplayFast.packedGroup 1 0x52000400286368003000c00681f10002035431086130a3e122c030400380061902002c1f101aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14521 : (runProg 6 (evenMask 217) (s14521,get4 s14521 0) p14521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u38 := (R (R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96) u102 102)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have u60 := (R (R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96) u124 124)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s14521 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7587 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1336,Z2576,Z3878⟩,⟨⟨(R u1 Z389 1),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1694 65),(R u53 (R u38 Z2756 38) 53),(R (R Z5222 u32 32) u96 96)⟩,⟨(R u77 Z745 77),Z1998,(R (R u121 Z2945 121) u125 125),Z6302⟩,⟨(R u117 Z1064 117),(R Z2240 u111 111),Z3546,(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z7702 u111 111),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z2639 u59 59),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R Z515 u3 3),Z1802,(R u53 Z2808 53),(R (R Z5519 u32 32) u96 96)⟩,⟨Z859,(R u38 Z2033 38),Z3158,Z6430⟩,⟨Z1134,(R u109 (R u77 Z2328 77) 109),Z3691,Z7120⟩⟩,⟨⟨⟨Z281,(R (R Z7758 u64 64) u128 128),Z281,Z281⟩,Z1507,Z2693,(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u68 Z583 68),(R u4 Z1836 4),(R u117 Z2846 117),(R (R Z5645 u32 32) u96 96)⟩,⟨(R Z966 u67 67),(R u121 (R u109 Z2121 109) 121),Z3255,(R (R Z6567 u64 64) u128 128)⟩,⟨Z1179,Z2419,Z3776,Z7243⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z7811 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1568,(R u53 Z2735 53),(R (R Z4980 u32 32) u96 96)⟩,⟨Z711,(R u117 Z1913 117),(R Z2909 u128 128),Z6054⟩,⟨(R u68 Z1008 68),Z2196,Z3385,Z6787⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2491,Z3835,(R Z7441 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7651 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1340,Z2597,Z3883⟩,⟨(R u65 Z427 65),(R u38 Z1724 38),(R u53 (R u38 Z2761 38) 53),(R (R Z5246 u32 32) u96 96)⟩,⟨(R Z780 u14 14),Z2007,(R (R Z2998 u106 106) u124 124),Z6322⟩,⟨Z1082,(R u60 (R u42 Z2245 42) 60),Z3589,(R Z6998 u111 111)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7713,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1447,Z2660,(R (R Z4797 u14 14) u78 78)⟩,⟨(R (R Z544 u67 67) u91 91),(R Z1813 u67 67),(R u53 Z2818 53),(R (R Z5603 u32 32) u96 96)⟩,⟨Z899,Z2073,(R Z3182 u64 64),Z6470⟩,⟨Z1151,(R u42 (R u38 Z2359 38) 42),Z3713,(R Z7142 u111 111)⟩⟩,⟨⟨⟨Z317,(R (R Z7768 u64 64) u128 128),Z317,Z317⟩,Z1533,(R Z2714 u124 124),(R (R Z4872 u14 14) u78 78)⟩,⟨(R u68 Z590 68),(R u68 Z1851 68),Z2878,Z5802⟩,⟨(R u4 Z973 4),(R u121 (R u109 Z2128 109) 121),(R (R (R Z3261 u111 111) u125 125) u128 128),Z6654⟩,⟨Z1186,(R Z2425 u45 45),Z3786,(R (R Z7256 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z7821,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u27 Z1572 27),(R u117 Z2740 117),(R (R Z4989 u32 32) u96 96)⟩,⟨Z715,(R u38 Z1937 38),(R u57 Z2928 57),Z6122⟩,⟨(R u68 Z1015 68),(R Z2210 u59 59),Z3422,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u121 Z1279 121),(R (R Z2501 u111 111) u128 128),Z3854,(R Z7465 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z7677 u64 64) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u27 Z1358 27),Z2607,(R (R Z4737 u14 14) u78 78)⟩,⟨Z440,(R (R Z1762 u66 66) u106 106),(R u117 Z2781 117),(R (R Z5346 u32 32) u96 96)⟩,⟨(R Z806 u78 78),Z2022,(R (R Z3050 u91 91) u124 124),(R Z6338 u111 111)⟩,⟨Z1116,Z2273,Z3613,(R (R Z7021 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7722 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u77 Z1476 77),Z2666,(R (R Z4825 u14 14) u78 78)⟩,⟨(R u4 Z557 4),Z1818,(R u53 Z2822 53),(R (R Z5621 u32 32) u96 96)⟩,⟨(R Z911 u66 66),(R Z2079 u102 102),(R (R Z3206 u125 125) u128 128),(R (R Z6491 u64 64) u128 128)⟩,⟨Z1161,(R (R (R Z2400 u78 78) u102 102) u106 106),Z3750,(R (R Z7169 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z7788 u111 111),(R Z330 u67 67),(R Z330 u67 67)⟩,(R (R Z1549 u78 78) u96 96),(R Z2718 u124 124),(R (R Z4890 u14 14) u78 78)⟩,⟨(R u77 Z639 77),(R u68 Z1859 68),Z2892,Z5978⟩,⟨(R u4 Z986 4),(R u42 Z2149 42),Z3337,(R (R Z6685 u64 64) u128 128)⟩,⟨Z1215,Z2459,Z3806,(R (R Z7289 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z367 68),Z7833,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1599,(R u117 Z2745 117),(R (R Z5075 u32 32) u96 96)⟩,⟨Z725,(R u38 Z1947 38),(R u121 Z2933 121),Z6174⟩,⟨(R u53 Z1032 53),Z2217,Z3430,(R (R Z6880 u64 64) u128 128)⟩,⟨Z1302,(R (R Z2505 u111 111) u128 128),Z3861,(R (R Z7485 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z7687 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u60 (R u27 Z1398 27) 60),Z2611,(R (R Z4746 u14 14) u78 78)⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z1782,(R u117 Z2788 117),(R (R Z5510 u32 32) u96 96)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z2028 u111 111),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),Z6354⟩,⟨Z1125,(R (R Z2291 u106 106) u124 124),Z3651,(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z7732 u64 64) u128 128),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,(R u77 Z1487 77),(R u60 Z2680 60),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u68 Z574 68),(R u4 Z1828 4),(R u117 Z2836 117),(R (R Z5638 u32 32) u96 96)⟩,⟨Z944,Z2083,Z3211,Z6515⟩,⟨Z1172,Z2409,Z3761,(R (R Z7226 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z7796 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1553,(R u53 Z2726 53),(R (R Z4900 u14 14) u78 78)⟩,⟨(R u109 (R u77 Z645 77) 109),(R u68 Z1864 68),Z2904,(R Z6018 u111 111)⟩,⟨(R u68 Z999 68),(R (R u42 Z2159 42) u58 58),Z3355,(R (R (R Z6706 u64 64) u111 111) u128 128)⟩,⟨(R Z1233 u96 96),Z2467,Z3828,(R (R Z7433 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z377 68),(R (R Z7842 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1659,(R (R u117 Z2752 117) u125 125),(R (R Z5122 u32 32) u96 96)⟩,⟨Z736,Z1982,(R u121 Z2938 121),Z6218⟩,⟨(R u117 Z1053 117),Z2225,Z3472,(R (R Z6916 u64 64) u128 128)⟩,⟨Z1325,(R u121 (R u117 Z2538 117) 121),Z3874,Z7567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7604 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1337,(R Z2581 u58 58),Z3880⟩,⟨⟨(R u65 Z415 65),(R (R Z7851 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1703 65),(R u53 Z2757 53),(R (R Z5236 u32 32) u96 96)⟩,⟨(R Z756 u111 111),Z2001,(R u121 Z2977 121),Z6306⟩,⟨(R u117 Z1067 117),(R Z2241 u111 111),Z3563,Z6983⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7704 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1444 u91 91) u124 124),Z2645,(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨Z526,Z1803,(R u53 Z2809 53),(R (R Z5520 u32 32) u96 96)⟩,⟨Z864,(R u38 Z2044 38),(R (R Z3179 u58 58) u64 64),(R (R Z6446 u64 64) u128 128)⟩,⟨Z1135,(R u109 (R u77 Z2330 77) 109),Z3692,Z7123⟩⟩,⟨⟨⟨Z301,(R (R Z7762 u64 64) u128 128),Z301,Z301⟩,Z1509,Z2699,(R (R Z4852 u14 14) u78 78)⟩,⟨(R u68 Z586 68),(R u4 Z1837 4),(R u117 Z2847 117),(R (R Z5648 u32 32) u96 96)⟩,⟨(R (R Z967 u67 67) u91 91),(R u121 Z2123 121),(R (R (R Z3258 u111 111) u125 125) u128 128),Z6578⟩,⟨Z1180,Z2420,Z3778,(R Z7245 u111 111)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z7814 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1569,(R u53 Z2736 53),(R (R Z4982 u32 32) u96 96)⟩,⟨Z712,(R u117 (R u109 Z1914 109) 117),(R Z2910 u128 128),Z6058⟩,⟨(R u68 Z1010 68),Z2198,Z3386,(R (R Z6792 u64 64) u128 128)⟩,⟨(R u121 Z1268 121),Z2493,Z3837,(R (R Z7443 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7659 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1346 27),Z2602,Z3884⟩,⟨(R u65 Z428 65),(R u42 Z1726 42),(R u53 Z2762 53),Z5281⟩,⟨(R Z783 u32 32),Z2010,(R u121 Z3036 121),Z6326⟩,⟨Z1104,(R u60 Z2248 60),Z3591,(R (R Z7000 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7715 u111 111),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1469,Z2661,(R (R Z4798 u14 14) u78 78)⟩,⟨(R (R Z545 u67 67) u91 91),(R Z1814 u67 67),(R u53 Z2819 53),(R (R Z5604 u32 32) u96 96)⟩,⟨Z901,Z2076,Z3203,Z6474⟩,⟨Z1155,(R u42 Z2360 42),Z3718,(R (R Z7151 u64 64) u128 128)⟩⟩,⟨⟨⟨Z327,(R Z7773 u111 111),Z327,Z327⟩,Z1535,Z2715,(R (R Z4874 u14 14) u78 78)⟩,⟨(R u68 Z592 68),(R u68 Z1853 68),(R Z2880 u64 64),Z5954⟩,⟨(R u4 Z976 4),(R u42 Z2138 42),(R (R Z3263 u111 111) u125 125),(R (R Z6669 u64 64) u128 128)⟩,⟨Z1192,Z2454,Z3787,(R (R Z7264 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z7822 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1593,(R u117 Z2741 117),(R (R Z4990 u32 32) u96 96)⟩,⟨Z722,(R u38 Z1939 38),(R (R (R u57 Z2929 57) u58 58) u59 59),Z6146⟩,⟨(R u68 Z1016 68),(R Z2212 u59 59),Z3424,(R (R Z6855 u64 64) u128 128)⟩,⟨Z1288,(R Z2502 u111 111),Z3858,(R (R Z7467 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z7681 u64 64) u128 128),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R (R u27 Z1367 27) u59 59),Z2608,(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R (R Z461 u2 2) u14 14),(R (R (R Z1763 u66 66) u102 102) u106 106),(R u117 Z2783 117),(R (R Z5347 u32 32) u96 96)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z2024 u111 111),(R u60 Z3072 60),Z6342⟩,⟨Z1120,Z2275,Z3620,(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z7723,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,(R u77 Z1479 77),(R u60 Z2668 60),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u4 Z560 4),(R u4 Z1822 4),(R u117 Z2833 117),(R (R Z5623 u32 32) u96 96)⟩,⟨(R Z913 u66 66),(R Z2080 u102 102),(R (R Z3207 u125 125) u128 128),Z6498⟩,⟨Z1163,Z2406,Z3754,(R (R Z7172 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z7790 u64 64) u128 128),(R Z332 u67 67),(R Z332 u67 67)⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2721 53),(R (R Z4893 u14 14) u78 78)⟩,⟨(R u109 (R u77 Z640 77) 109),(R u68 Z1860 68),Z2895,Z5982⟩,⟨(R u4 Z987 4),(R u42 Z2151 42),Z3351,(R (R Z6686 u64 64) u128 128)⟩,⟨Z1218,Z2461,Z3823,(R (R (R Z7291 u64 64) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u68 Z371 68),(R (R Z7836 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1600 u91 91) u96 96),(R u117 Z2747 117),(R (R Z5102 u32 32) u96 96)⟩,⟨(R u77 Z732 77),(R u38 Z1948 38),(R u121 Z2934 121),Z6190⟩,⟨(R u53 Z1038 53),Z2219,Z3469,(R (R Z6883 u64 64) u128 128)⟩,⟨(R Z1310 u58 58),(R Z2506 u128 128),Z3866,(R (R (R Z7487 u64 64) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),(R (R Z7696 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u60 (R u27 Z1403 27) 60),Z2623,(R (R Z4747 u14 14) u78 78)⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z1787 u3 3),(R Z2805 u102 102),(R (R Z5512 u32 32) u96 96)⟩,⟨(R u1 Z814 1),(R Z2029 u111 111),(R u57 (R u53 Z3110 53) 57),(R (R Z6398 u64 64) u128 128)⟩,⟨Z1126,(R (R Z2292 u106 106) u124 124),Z3675,(R (R Z7052 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),(R (R Z7740 u64 64) u128 128),(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z276 u66 66) u78 78) u102 102)⟩,(R Z1495 u125 125),(R u60 Z2681 60),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u68 Z577 68),(R u4 Z1831 4),(R u117 Z2843 117),(R (R Z5639 u32 32) u96 96)⟩,⟨Z950,(R u57 (R u42 Z2086 42) 57),(R (R Z3232 u59 59) u64 64),(R (R Z6529 u64 64) u128 128)⟩,⟨Z1176,Z2410,Z3762,(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z7801,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u27 Z1564 27),(R u53 Z2728 53),(R (R Z4908 u32 32) u96 96)⟩,⟨(R (R u77 Z646 77) u78 78),(R u53 (R u38 Z1874 38) 53),(R Z2906 u128 128),Z6022⟩,⟨(R u68 Z1002 68),(R (R u42 Z2162 42) u58 58),Z3373,(R (R Z6710 u64 64) u128 128)⟩,⟨(R Z1234 u96 96),Z2469,Z3829,Z7435⟩⟩,⟨⟨⟨(R u68 Z378 68),(R (R Z7845 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u1 Z1663 1),Z2753,(R (R Z5125 u32 32) u96 96)⟩,⟨Z739,Z1984,(R u121 Z2942 121),(R (R Z6230 u64 64) u128 128)⟩,⟨(R u117 Z1056 117),(R Z2236 u111 111),Z3489,Z6935⟩,⟨Z1330,(R u121 (R u117 Z2544 117) 121),Z3875,Z7576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z7641,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1338,(R Z2582 u58 58),Z3881⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,Z1706,(R u53 Z2758 53),(R (R Z5243 u32 32) u96 96)⟩,⟨Z758,Z2003,(R u121 Z2979 121),Z6314⟩,⟨(R u117 Z1069 117),Z2242,Z3566,(R Z6989 u111 111)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7707,(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2647,(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R (R Z540 u67 67) u91 91),Z1805,(R u53 Z2810 53),Z5555⟩,⟨(R Z885 u2 2),Z2055,(R (R Z3180 u58 58) u64 64),Z6450⟩,⟨Z1137,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3707,Z7124⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z7765 u64 64) u128 128),(R Z303 u3 3),(R Z303 u3 3)⟩,Z1518,Z2705,(R (R Z4858 u14 14) u78 78)⟩,⟨(R u68 Z587 68),(R u4 Z1838 4),(R u117 Z2848 117),Z5723⟩,⟨(R (R Z968 u67 67) u91 91),(R u121 Z2125 121),(R (R Z3259 u125 125) u128 128),(R (R Z6626 u64 64) u128 128)⟩,⟨Z1181,Z2421,Z3780,(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u27 Z1570 27),(R u117 Z2737 117),(R (R Z4984 u32 32) u96 96)⟩,⟨Z713,(R u117 (R u109 Z1917 109) 117),(R Z2911 u128 128),Z6078⟩,⟨(R u68 Z1012 68),Z2202,Z3413,Z6823⟩,⟨(R u121 Z1270 121),Z2495,Z3840,(R (R Z7452 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7666 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1347 27),Z2604,Z3885⟩,⟨(R u77 (R u65 Z430 65) 77),(R u42 (R u38 Z1729 38) 42),(R u53 (R u38 Z2763 38) 53),(R (R Z5327 u32 32) u96 96)⟩,⟨(R (R Z784 u14 14) u32 32),Z2013,(R u121 Z3037 121),Z6330⟩,⟨Z1107,(R u60 (R u42 Z2254 42) 60),Z3593,(R (R Z7008 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z7718,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,(R Z1470 u13 13),Z2662,(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u4 Z548 4),(R Z1815 u67 67),(R u53 Z2820 53),(R (R Z5606 u32 32) u96 96)⟩,⟨Z905,(R Z2077 u102 102),Z3204,(R (R Z6489 u64 64) u128 128)⟩,⟨Z1158,(R u42 (R u38 Z2365 38) 42),Z3719,(R (R Z7162 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z7775 u64 64) u128 128),(R Z328 u67 67),(R Z328 u67 67)⟩,Z1544,(R Z2716 u124 124),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u77 Z637 77),(R u68 Z1854 68),(R Z2881 u64 64),Z5958⟩,⟨(R u4 Z978 4),(R u42 Z2140 42),Z3317,(R (R Z6670 u64 64) u128 128)⟩,⟨(R Z1203 u32 32),Z2455,Z3789,(R Z7269 u111 111)⟩⟩,⟨⟨⟨(R u68 Z365 68),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1594,(R u117 Z2742 117),Z5043⟩,⟨Z723,(R u38 Z1942 38),(R u121 Z2930 121),(R (R Z6165 u64 64) u128 128)⟩,⟨Z1023,(R Z2213 u59 59),Z3425,(R (R Z6862 u64 64) u128 128)⟩,⟨Z1291,(R (R Z2503 u111 111) u128 128),Z3859,(R (R Z7478 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z7684 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1394,Z2609,(R (R Z4740 u14 14) u78 78)⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z1764 u66 66) u102 102) u106 106),(R u117 Z2784 117),(R (R Z5350 u32 32) u96 96)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2025 u111 111),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R (R Z6345 u64 64) u128 128)⟩,⟨Z1123,(R (R Z2289 u106 106) u124 124),Z3642,(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R Z7724 u111 111),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,(R u77 Z1481 77),(R u60 Z2671 60),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u4 Z563 4),(R u4 Z1825 4),(R u117 Z2834 117),(R (R Z5636 u32 32) u96 96)⟩,⟨(R Z914 u66 66),Z2081,(R (R Z3208 u125 125) u128 128),Z6513⟩,⟨Z1165,Z2407,Z3757,Z7191⟩⟩,⟨⟨⟨(R Z333 u67 67),(R (R Z7793 u64 64) u128 128),(R Z333 u67 67),(R Z333 u67 67)⟩,(R Z1551 u78 78),(R u53 Z2722 53),(R (R Z4894 u14 14) u78 78)⟩,⟨(R u109 (R u77 Z641 77) 109),(R u68 Z1862 68),Z2898,Z6002⟩,⟨(R u4 Z989 4),(R u42 Z2154 42),Z3352,(R (R Z6697 u64 64) u128 128)⟩,⟨Z1221,Z2463,Z3826,(R (R Z7292 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z372 68),(R (R Z7839 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1602 u91 91) u96 96),(R u117 Z2748 117),(R (R Z5116 u32 32) u96 96)⟩,⟨(R u77 Z733 77),(R u38 Z1949 38),(R u121 Z2936 121),Z6210⟩,⟨(R u53 Z1041 53),Z2223,Z3470,Z6906⟩,⟨(R Z1311 u58 58),(R u57 (R u53 Z2512 53) 57),Z3868,(R (R Z7488 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z7697,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u60 (R u27 Z1404 27) 60),(R Z2634 u59 59),(R (R Z4749 u14 14) u78 78)⟩,⟨Z493,(R Z1789 u3 3),Z2806,(R (R Z5516 u32 32) u96 96)⟩,⟨(R u65 Z840 65),Z2030,(R u57 (R u53 Z3116 53) 57),Z6406⟩,⟨Z1128,(R Z2293 u124 124),Z3683,(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u102 102),(R (R Z7747 u64 64) u128 128),(R (R (R Z279 u66 66) u78 78) u102 102),(R (R (R Z279 u66 66) u78 78) u102 102)⟩,Z1500,(R u60 Z2683 60),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u68 Z580 68),(R u4 Z1833 4),(R u117 Z2844 117),(R (R Z5641 u32 32) u96 96)⟩,⟨Z956,(R u57 (R u42 Z2091 42) 57),(R (R Z3233 u59 59) u64 64),(R (R Z6530 u64 64) u128 128)⟩,⟨Z1177,Z2411,Z3763,Z7239⟩⟩,⟨⟨⟨(R u4 Z341 4),Z7806,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u27 Z1565 27),(R u53 Z2729 53),(R (R Z4924 u32 32) u96 96)⟩,⟨Z705,(R u117 Z1909 117),(R Z2907 u128 128),(R (R Z6026 u64 64) u128 128)⟩,⟨(R u68 Z1004 68),Z2189,Z3382,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2472,Z3830,Z7438⟩⟩,⟨⟨⟨(R u68 Z379 68),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u65 Z1689 65),(R u53 Z2754 53),(R (R Z5126 u32 32) u96 96)⟩,⟨(R u77 Z742 77),Z1986,(R u121 Z2943 121),Z6294⟩,⟨(R u117 Z1058 117),(R Z2237 u111 111),Z3536,(R (R Z6945 u64 64) u128 128)⟩,⟨Z1332,(R u121 (R u117 Z2550 117) 121),Z3876,(R (R Z7577 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7642 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1339,(R Z2585 u58 58),Z3882⟩,⟨(R u77 (R u65 Z424 65) 77),Z1712,(R u53 (R u38 Z2759 38) 53),(R (R Z5245 u32 32) u96 96)⟩,⟨(R (R Z779 u14 14) u32 32),Z2004,(R u121 Z2981 121),Z6318⟩,⟨Z1076,(R u42 Z2243 42),Z3577,(R (R Z6991 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z7708,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,(R (R Z1446 u96 96) u124 124),Z2649,(R (R Z4793 u14 14) u78 78)⟩,⟨(R (R Z543 u67 67) u91 91),Z1808,(R u53 Z2817 53),(R (R Z5599 u32 32) u96 96)⟩,⟨Z895,Z2064,(R (R Z3181 u58 58) u64 64),Z6462⟩,⟨Z1146,Z2348,Z3710,(R (R Z7136 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z306 u3 3),(R (R (R Z7767 u64 64) u111 111) u128 128),(R Z306 u3 3),(R Z306 u3 3)⟩,Z1531,(R Z2713 u124 124),(R (R Z4871 u14 14) u78 78)⟩,⟨(R u68 Z589 68),(R u68 Z1848 68),Z2859,Z5748⟩,⟨Z970,(R u121 (R u109 Z2126 109) 121),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z6650 u64 64) u128 128)⟩,⟨Z1182,(R Z2423 u45 45),Z3784,(R Z7254 u111 111)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z7817 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u27 Z1571 27),(R u117 Z2738 117),(R (R Z4986 u32 32) u96 96)⟩,⟨Z714,(R u38 Z1935 38),(R u57 Z2927 57),Z6102⟩,⟨(R u68 Z1013 68),Z2207,Z3415,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u121 Z1271 121),Z2498,Z3841,(R (R Z7460 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z7672 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u27 Z1349 27),Z2605,Z3886⟩,⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z1760 u66 66) u102 102) u106 106),(R u117 Z2780 117),(R (R Z5341 u32 32) u96 96)⟩,⟨(R (R Z805 u78 78) u96 96),Z2016,(R u121 Z3039 121),Z6334⟩,⟨Z1113,(R u60 (R u42 Z2258 42) 60),Z3596,(R (R Z7015 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7720 u111 111),(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1473 u13 13),Z2665,(R (R Z4822 u14 14) u78 78)⟩,⟨(R u4 Z551 4),(R Z1816 u67 67),(R u53 Z2821 53),(R (R Z5607 u32 32) u96 96)⟩,⟨Z908,(R Z2078 u102 102),(R (R Z3205 u125 125) u128 128),(R (R Z6490 u64 64) u128 128)⟩,⟨Z1160,(R u109 Z2377 109),Z3721,(R (R Z7166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z7786 u64 64) u128 128),(R Z329 u67 67),(R Z329 u67 67)⟩,(R (R Z1547 u78 78) u96 96),(R Z2717 u124 124),(R (R Z4885 u14 14) u78 78)⟩,⟨(R u109 (R u77 Z638 77) 109),(R u68 Z1857 68),(R Z2883 u64 64),Z5962⟩,⟨(R u4 Z980 4),(R u42 Z2147 42),Z3331,Z6674⟩,⟨Z1212,Z2458,Z3803,(R (R Z7282 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z7832 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1595,(R u117 Z2744 117),(R (R Z5060 u32 32) u96 96)⟩,⟨Z724,(R u38 Z1945 38),(R u121 Z2932 121),(R (R Z6166 u64 64) u128 128)⟩,⟨(R u53 Z1027 53),(R Z2215 u59 59),Z3427,(R (R Z6873 u64 64) u128 128)⟩,⟨Z1300,(R (R Z2504 u111 111) u128 128),Z3860,(R (R Z7482 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u27 Z1396 27),Z2610,(R (R Z4742 u14 14) u78 78)⟩,⟨(R (R Z490 u66 66) u106 106),Z1765,(R u117 Z2786 117),Z5369⟩,⟨(R Z809 u96 96),(R Z2027 u111 111),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),(R (R Z6346 u64 64) u128 128)⟩,⟨Z1124,(R Z2290 u106 106),Z3647,(R (R (R Z7035 u64 64) u111 111) u128 128)⟩⟩,⟨⟨⟨Z228,(R (R (R Z7731 u64 64) u111 111) u128 128),Z228,Z228⟩,(R u77 Z1485 77),(R u60 Z2677 60),(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u4 Z566 4),(R u4 Z1827 4),(R u117 Z2835 117),(R (R Z5637 u32 32) u96 96)⟩,⟨(R u27 Z935 27),(R Z2082 u102 102),(R Z3209 u125 125),Z6514⟩,⟨Z1169,Z2408,Z3758,(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨Z334,(R (R (R Z7795 u64 64) u111 111) u128 128),Z334,Z334⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2725 53),(R (R Z4897 u14 14) u78 78)⟩,⟨(R u109 (R u77 Z644 77) 109),(R u68 Z1863 68),Z2901,Z6006⟩,⟨(R u4 Z990 4),(R (R u42 Z2157 42) u58 58),Z3353,(R (R Z6698 u64 64) u128 128)⟩,⟨(R Z1229 u96 96),Z2465,Z3827,Z7428⟩⟩,⟨⟨⟨(R u68 Z373 68),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1604 u91 91) u96 96),(R u117 Z2751 117),(R (R Z5118 u32 32) u96 96)⟩,⟨(R u77 Z734 77),Z1977,(R u121 Z2937 121),Z6214⟩,⟨(R u53 Z1043 53),Z2224,Z3471,Z6907⟩,⟨Z1317,(R u57 (R u53 Z2518 53) 57),Z3873,(R (R Z7556 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z7701,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z2635 u59 59),(R (R Z4750 u14 14) u78 78)⟩,⟨(R u27 Z512 27),Z1796,(R u53 Z2807 53),(R (R Z5517 u32 32) u96 96)⟩,⟨(R u65 Z845 65),(R u38 Z2032 38),(R u57 (R u53 Z3123 53) 57),Z6426⟩,⟨Z1129,(R (R Z2294 u106 106) u124 124),Z3684,Z7119⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u102 102),(R (R Z7753 u64 64) u128 128),(R (R (R Z280 u66 66) u78 78) u102 102),(R (R (R Z280 u66 66) u78 78) u102 102)⟩,Z1505,(R u60 Z2684 60),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨(R u68 Z581 68),(R u4 Z1834 4),(R u117 Z2845 117),(R (R Z5643 u32 32) u96 96)⟩,⟨(R (R Z964 u67 67) u91 91),(R u57 (R u42 Z2093 42) 57),(R (R Z3234 u59 59) u64 64),(R (R Z6565 u64 64) u128 128)⟩,⟨Z1178,Z2418,Z3775,Z7241⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7807 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u27 Z1566 27),(R u53 Z2732 53),(R (R Z4966 u32 32) u96 96)⟩,⟨Z710,(R u117 (R u109 Z1911 109) 117),Z2908,Z6042⟩,⟨(R u68 Z1006 68),Z2194,Z3384,Z6781⟩,⟨(R u57 Z1242 57),(R Z2475 u64 64),Z3833,Z7439⟩⟩,⟨⟨⟨Z384,(R (R Z7848 u64 64) u128 128),Z384,Z384⟩,(R u65 Z1692 65),(R u53 Z2755 53),(R (R Z5195 u32 32) u96 96)⟩,⟨(R u77 Z743 77),Z1995,(R u121 Z2944 121),Z6298⟩,⟨(R u117 Z1062 117),(R Z2238 u111 111),Z3540,(R (R Z6970 u64 64) u128 128)⟩,⟨Z1335,(R u121 (R u117 Z2551 117) 121),Z3877,Z7586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14521 ok14521)
