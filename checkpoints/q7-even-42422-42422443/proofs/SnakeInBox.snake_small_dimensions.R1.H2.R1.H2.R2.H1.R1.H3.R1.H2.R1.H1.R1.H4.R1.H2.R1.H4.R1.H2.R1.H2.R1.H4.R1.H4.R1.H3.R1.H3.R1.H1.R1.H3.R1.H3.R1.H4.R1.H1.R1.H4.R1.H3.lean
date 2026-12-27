import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s35528 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 103915728511141) (lf 95669054717996) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 1022424876948422668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 999902481302142996) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 3375473) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 1022408385884373028) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 7674737337554715590692) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12147957909) (lf 15435874311) (lf 12147957909) (lf 12147957909)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 1777879) (lf 1022425980218163268) (lf 1777879) (lf 1777879)) (node (lf 16712130791) (lf 8117504250012521594950) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412526037914533249156) (lf 1144016568860000314) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 9298122895628379537484) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307497435301) (lf 5682272792713718054926) (lf 130307497435301) (lf 130307497435301)) (lf 16980582641))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 26941189349415) (lf 113261375242286) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1022425976594284558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 8559982887014198624278) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 95117487743115) (lf 3473785) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716796102272647188) (lf 139653278580836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14161584277) (lf 124807187578918) (lf 14161584277) (lf 14161584277)) (node (lf 958563) (lf 8191183127821809025072) (lf 958563) (lf 958563))) (node (node (lf 6107127819) (lf 17046683655) (lf 6107127819) (lf 6107127819)) (node (lf 105015911211163) (lf 9298086850338686091310) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605901) (lf 1022438076188426328) (lf 68725718605901) (lf 68725718605901)) (lf 16712130793)) (node (node (lf 3825541159) (lf 963883578881130574) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 9371909873022863589454) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 7305604285601620901902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195149))) (node (node (node (lf 1613957) (lf 3211609) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 131953475846196) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858267791) (lf 936830092997951508) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 7674701301061115166742) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 3506559) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 9150368781461153497132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 936845486160740400) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 8117504237917893689392) (lf 2023635) (lf 2023635))) (node (node (lf 778255) (lf 1144008872278605868) (lf 778255) (lf 778255)) (node (lf 4228341807) (lf 9372080992216517935150) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 6493929530858903093260) (lf 8523604047) (lf 8523604047)) (lf 1007707)) (node (node (lf 15637815465) (lf 1080981567239487574) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1080981565830021206) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 7010591488410552565774) (lf 66528037642313) (lf 66528037642313)) (lf 3260709))) (node (node (node (lf 1253511) (lf 3391845) (lf 1253511) (lf 1253511)) (node (lf 7583703081) (lf 13690945612) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 1044959918186889238) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 855787293628678170) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 12482723845) (lf 10403094675) (lf 10403094675)) (node (lf 16577454247) (lf 9298077842039919706156) (lf 16577454247) (lf 16577454247)) (node (lf 135804653068487) (lf 1022439173552586808) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114405) (lf 8191291218610912624696) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351717) (lf 927840488210939956) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 7600977394952135344186) (lf 516153) (lf 516153)) (node (lf 843875) (lf 8560117989505461846028) (lf 843875) (lf 843875)) (lf 14093884496544902529118)) (node (node (lf 12550758563) (lf 1117018059967332359) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 9372081021903331885156) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 8117504219226196017166) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522863)))) (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (node (lf 130304812916909) (lf 113261241024556) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 1022438071088152588) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 8117504222524730900500) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1022421580024102948) (lf 6107619411) (lf 6107619411)) (node (lf 16175194345) (lf 8560280132286187012132) (lf 16175194345) (lf 16175194345))) (node (node (lf 118207768879251) (lf 16107044871) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116994424494424216) (lf 7600869301964008489006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 1022439174357893188) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 8191345275000580702288) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811084653856798556166) (lf 112159112249420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 8486529206778466173004) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 846759202847375374) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 139654890193136))) (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 126455514972206) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 1022438071222370318) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 7010555464011580047382) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740181) (lf 139653412798566) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449541) (lf 936839988602601510) (lf 16443449541) (lf 16443449541)) (node (lf 974931) (lf 891816092124102704) (lf 974931) (lf 974931))) (node (node (lf 12483518610) (lf 810742494416699399) (lf 12483518610) (lf 12483518610)) (node (lf 9224218816401005428890) (lf 1080959575597465646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 1022439175968505948) (lf 16980353229) (lf 16980353229)) (lf 16712114409)) (node (node (lf 7046766629) (lf 1035941172919189582) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 8486529207877977800782) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 8559982882616152113166) (lf 1908841) (lf 1908841)) (lf 3326221))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 112162668904506) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 1044959918052671508) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 8191291199919214952470) (lf 16980484269) (lf 16980484269))) (node (node (lf 927837190347636870) (lf 125353251864583) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12819308723) (lf 810742496966901804) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 1022435874480783408) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 936852088934760504) (lf 2056371) (lf 2056371))) (node (node (lf 6375563279) (lf 927837189676056622) (lf 6375563279) (lf 6375563279)) (node (lf 8523341871) (lf 918833286070501428) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579599) (lf 7674521151578461880332) (lf 140202699579599) (lf 140202699579599)) (lf 2056379)) (node (node (lf 3959791659) (lf 1144031962022789206) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 8855473100950141190230) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 990895281644732430) (lf 132506789404901) (lf 132506789404901)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3359079) (lf 1253509) (lf 1253509)) (node (lf 132503030849709) (lf 136353133035596) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271052884099144) (lf 1022418280818081818) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16175194319) (lf 8191246166121964421146) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 13691297868) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270054) (lf 9371873825534146887724) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571270) (lf 124807724630084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072821) (lf 999913479102775376) (lf 2072821) (lf 2072821))) (node (node (lf 55528894341157) (lf 1035926879268028468) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 8855364999165921312826) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 8191237151226128269324) (lf 1859747) (lf 1859747)) (lf 115457101795695841518534718)) (node (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 9372063008604333998182) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 8560289127390813863950) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3195205) (lf 548875) (lf 548875)) (node (lf 130304812884109) (lf 126455380754476) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 1022399588314824718) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 6789095455934860443670) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 3391859) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 16107044954) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 1022431475628900388) (lf 1728707) (lf 1728707)) (node (lf 16175177937) (lf 8560118003799113007142) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893333) (lf 16643981319) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 9371756733043346669614) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711884953) (lf 1022438074980466758) (lf 16711884953) (lf 16711884953)) (lf 2023639)) (node (node (lf 15503532199) (lf 1035940073407561804) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 8855473095452583051340) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7674521152677973508110) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 1022407285298987028) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 8191147084731138834454) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 138555109113976) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832672917) (lf 1044959919260631078) (lf 14832672917) (lf 14832672917)) (node (lf 679987) (lf 1044938479454978096) (lf 679987) (lf 679987))) (node (node (lf 221207) (lf 963864887183458348) (lf 221207) (lf 221207)) (node (lf 139100906021037) (lf 9371972905825460846638) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 5534662810227242549260) (lf 69825364451415) (lf 69825364451415)) (lf 136905641238713)) (node (node (lf 11342766245) (lf 1144027563506122757) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 8855473096552094679118) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 7305658328797149446158) (lf 66528037642343) (lf 66528037642343)) (lf 3227925))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 125356808634426) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491791) (lf 1022418280549646358) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 8560289131788860375062) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 11543085061) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 7600896322462261133356) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 124807187726392) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 7305766438277950718008) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422855203) (lf 1035923580733145134) (lf 3422855203) (lf 3422855203)) (node (lf 8523341883) (lf 9298086853637220974644) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 7674584201973245181964) (lf 1827033) (lf 1827033)) (lf 1711436586065756252)) (node (node (lf 90067113590792198824411146) (lf 131950321729626) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335817) (lf 9372081014206750490710) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404873) (lf 7674701296663068655630) (lf 132506789404873) (lf 132506789404873)) (lf 3375405))) (node (node (node (lf 1384593) (lf 3506535) (lf 1384593) (lf 1384593)) (node (lf 132503030833297) (lf 13825163342) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448521) (lf 1022424877887946778) (lf 14027448521) (lf 14027448521)) (node (lf 16040911023) (lf 8560289133987883630618) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 737285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989973884518550) (lf 1080958476085837868) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061472918) (lf 124809469460574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 8560262132181328658494) (lf 2007221) (lf 2007221))) (node (node (lf 125905692565667) (lf 1144013270325116980) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 8191345237617185357836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17114718431)) (node (node (lf 11068532857727317475340) (lf 1117019159478976519) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 1022398488668962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 7674521155976508391444) (lf 1007725) (lf 1007725)) (lf 3211577)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1022413881966198798) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 7305604289999667413014) (lf 1859755) (lf 1859755))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 31339638464533) (lf 126459138850916) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 1130525563267301412) (lf 14564352197) (lf 14564352197)) (node (lf 132506789224625) (lf 7010591507102250238000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877013) (lf 16912449543) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 7896134300734210031662) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 1022438075651555408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 13872496543863466164280)) (node (node (lf 8486285992611741450374) (lf 1117004865827602439) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 8486466157483194499150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 6493947546356924235790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260681))) (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 117659824472116) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644899552838074382) (lf 124807187431444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 8191183113528157863958) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 7527055302971760164908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691476) (lf 855780692867924016) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007267) (lf 7674728336952530599984) (lf 2007267) (lf 2007267))) (node (node (lf 188431) (lf 1035922481221517356) (lf 188431) (lf 188431)) (node (lf 138551150198964) (lf 9298239972726016966702) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523604059) (lf 6493920523659648335884) (lf 8523604059) (lf 8523604059)) (lf 136904835801273)) (node (node (lf 11879653541) (lf 117656804606038) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 9372026966613175435342) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 7010555459613533536270) (lf 66528037642341) (lf 66528037642341)) (lf 3211543))) (node (node (node (lf 598021) (lf 3277149) (lf 598021) (lf 598021)) (node (lf 3288719405) (lf 138550948364346) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1022431474689376278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 8191147086930162090010) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 11678048302) (lf 1204243) (lf 1204243)) (node (lf 16577405079) (lf 8855274919476792344620) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 936849884207251512) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 8560145035292481929272) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 1135002772535476270) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 8855473082258443518004) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810641) (lf 7674638245168773726220) (lf 1810641) (lf 1810641)) (lf 16980484285)) (node (node (lf 11611234443) (lf 1035953267681312868) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855473108646722584676) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 7305793436785970806798) (lf 136904835899593) (lf 136904835899593)) (lf 3522861))) (node (node (node (lf 1646761) (lf 3391851) (lf 1646761) (lf 1646761)) (node (lf 1080961229026328720) (lf 136353267253326) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579145) (lf 999883786316136474) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 7674638258362913259556) (lf 1974385) (lf 1974385))) (node (node (lf 151736094466052) (lf 15301640197) (lf 151736094466052) (lf 151736094466052)) (node (lf 1405189058262892584) (lf 9298185928430976794668) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 189121973370952) (lf 936853182742134846) (lf 189121973370952) (lf 189121973370952)) (node (lf 8121147479) (lf 8560181070686570725444) (lf 8121147479) (lf 8121147479))) (node (node (lf 125906229469349) (lf 1026922976333217797) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 9298276008120105762874) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 7231790287708884205582) (lf 130307766132933) (lf 130307766132933)) (lf 17114833145)) (node (node (lf 97318390292621) (lf 1135043453861691399) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 1022408384273760268) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 8559982885914686996500) (lf 909387) (lf 909387)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1022425976460066828) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 1044938477575929876) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (node (lf 16174948497) (lf 1022413883442593828) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 8117504231320823922724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 15436144742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1022431477776384068) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 8191291226307494019142) (lf 16712130775) (lf 16712130775))) (node (node (lf 8412526040113556504708) (lf 927853682350473292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 1026932871938129996) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229124) (lf 6051207674188580175886) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 2072825))) (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 34637904994347) (lf 117659421818926) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 936826794463068174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7674584207470803320854) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 3539321) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716797751741415444) (lf 131956831289446) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832836805) (lf 1022421580158320678) (lf 14832836805) (lf 14832836805)) (node (lf 958547) (lf 8560118009296671146032) (lf 958547) (lf 958547))) (node (node (lf 6107389979) (lf 17046757502) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 8486466139891008454702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191323345494092) (lf 1022439175700070488) (lf 191323345494092) (lf 191323345494092)) (lf 16712130777)) (node (node (lf 7046766631) (lf 963883579015348302) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 1080977167783510094) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 7674539167076483022862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3227993) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 136351522422836) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945487) (lf 1022431474555158548) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 8117423158830949711894) (lf 15906676941) (lf 15906676941))) (node (node (lf 927820697673220230) (lf 3539327) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 9297942734051098345516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 1022431476434206768) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 8191291214212866113584) (lf 2023603) (lf 2023603))) (node (node (lf 778303) (lf 810743599364210734) (lf 778303) (lf 778303)) (node (lf 516155) (lf 7527109350565335220276) (lf 516155) (lf 516155)) (node (lf 14967038159) (lf 6789077436038792790028) (lf 14967038159) (lf 14967038159)) (lf 1007675)) (node (node (lf 15637881001) (lf 1117010364258517078) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1117010363385856086) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 8117396132835138928654) (lf 66528037642281) (lf 66528037642281)) (lf 3309861))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795126824) (lf 125358016593996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843434569) (lf 1022407285701640218) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 999902481704796186) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 12482723847) (lf 12013707411) (lf 12013707411)) (node (lf 16577454231) (lf 9371864818334892130348) (lf 16577454231) (lf 16577454231)) (node (lf 122609976533143) (lf 1130525564609478712) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 8560280143281303289912) (lf 2040053) (lf 2040053))) (node (node (lf 55528357404707) (lf 963869285229969460) (lf 55528357404707) (lf 55528357404707)) (node (lf 516145) (lf 7896125300132025040954) (lf 516145) (lf 516145)) (node (lf 1876195) (lf 7674701295563557027852) (lf 1876195) (lf 1876195)) (lf 14093884496544902529086)) (node (node (lf 12550758539) (lf 1135032459349426276) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 9298240003512342544486) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063144) (lf 8191291195521168441358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309873)))) (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1022439170599796748) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 8191291198819703324692) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1022424878559035428) (lf 6107586627) (lf 6107586627)) (node (lf 16175194321) (lf 6789194543922755797030) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 16107233392) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 7896017207143898185774) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 1044959921273897028) (lf 1777865) (lf 1777865)) (node (lf 2089207) (lf 8560289163674697580624) (lf 2089207) (lf 2089207))) (node (node (lf 10847144904496058220550) (lf 1026932871938015237) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369576645) (lf 8855464088253328293964) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 7010438366023221690382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479))) (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 131953073193006) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1044959917650018318) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 7231916392896497319958) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995749) (lf 136355548954736) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564237461) (lf 1022431475763118118) (lf 14564237461) (lf 14564237461)) (node (lf 974899) (lf 936852088397889584) (lf 974899) (lf 974899))) (node (node (lf 12483518602) (lf 837764092583575557) (lf 12483518602) (lf 12483518602)) (node (lf 9224227823600260169882) (lf 1116988373153300526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 1044959922884509788) (lf 16980353229) (lf 16980353229)) (lf 16712114393)) (node (node (lf 3825606697) (lf 1080977169192976462) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 8855464089352839921742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 6493992582353198022670) (lf 62129454243941) (lf 62129454243941)) (lf 3162383))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 131404458745999) (lf 113262180548666) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 1022401787874983958) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906480301) (lf 8560226081394077073430) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 126452897726469) (lf 9731956877) (lf 9731956877)) (node (lf 12416606375) (lf 8486313016404165951532) (lf 12416606375) (lf 12416606375)) (node (lf 52232641372183) (lf 1022438073504071728) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 999902483718062136) (lf 1859795) (lf 1859795))) (node (node (lf 6375530511) (lf 963865986695086126) (lf 6375530511) (lf 6375530511)) (node (lf 1040447) (lf 8412634130898297126964) (lf 1040447) (lf 1040447)) (node (lf 139652943757518) (lf 8191029985643268849676) (lf 139652943757518) (lf 139652943757518)) (lf 2072701)) (node (node (lf 3959808043) (lf 1144031962157006934) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 9298194958719975735382) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 999902480899489806) (lf 136904835916005) (lf 136904835916005)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3408231) (lf 1384581) (lf 1384581)) (node (lf 132503030849705) (lf 138552156323916) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271052884082760) (lf 124807187480602) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194287) (lf 8191291202118238208026) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 13691314252) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270038) (lf 8855401020266358947884) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8191327264458147414166) (lf 124807858847814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 1044957171957956702) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 1080962875541815348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 9150512904345811009594) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (lf 17114783983)) (node (node (lf 11068262641749675245580) (lf 1080990363332509798) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 927853687049044106) (lf 9372081023002843512934) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150666052578913616040) (lf 5682272796012252938260) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 6936768500368374268044) (lf 131952938975276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1022401787338113038) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 846761402407534614) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 3424627) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 16643981402) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 1022435873675477028) (lf 1728659) (lf 1728659)) (node (lf 16175177905) (lf 7674728331454972461094) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393367) (lf 16644104312) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 7600896323561772761134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 1022439174492110918) (lf 52233044189211) (lf 52233044189211)) (lf 2039929)) (node (node (lf 11745419427) (lf 1035940073541779532) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 9150621000632472748108) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 8117243010447808053262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178761))) (node (node (node (lf 106501) (lf 3260753) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 102266661453876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1022408384810631188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 8560081966206000955414) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443285653) (lf 1022418282294476848) (lf 16443285653) (lf 16443285653)) (node (lf 111830139851395718072385586) (lf 8117423173124600873008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221199) (lf 94566926204972) (lf 221199) (lf 221199)) (node (lf 139100905971885) (lf 9150620984139798331438) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376087639) (lf 7010402336126691033100) (lf 6376087639) (lf 6376087639)) (lf 16712016089)) (node (node (lf 11879653543) (lf 1144027563976278094) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9298194954321929224270) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243913) (lf 7674593210272011567118) (lf 62129454243913) (lf 62129454243913)) (lf 3277077))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 126456320278586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 124807187447830) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 846773497304055834) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 11543085063) (lf 14026940557) (lf 14026940557)) (node (lf 16577454265) (lf 7896044227642150830124) (lf 16577454265) (lf 16577454265)) (node (lf 122610110881991) (lf 1022421581366280248) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 7674701319752812838968) (lf 2007157) (lf 2007157))) (node (node (lf 2886000675) (lf 1035923580867362862) (lf 2886000675) (lf 2886000675)) (node (lf 8523341871) (lf 8855401024664405458996) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 7674593209172499939340) (lf 1827025) (lf 1827025)) (lf 1711436586065690716)) (node (node (lf 11745468587) (lf 136348368306266) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 1117019159478976602) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 8117423154432903200782) (lf 136905372803301) (lf 136905372803301)) (lf 3391789))) (node (node (node (lf 1646737) (lf 3260777) (lf 1646737) (lf 1646737)) (node (lf 797232803100295312) (lf 125358150811726) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948559) (lf 1022425977399590938) (lf 16174948559) (lf 16174948559)) (node (lf 17114718415) (lf 7674593222366639472676) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 1089626) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1116987273641672748) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 138003608993886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8560289153779092930622) (lf 2023543) (lf 2023543))) (node (node (lf 125906229436579) (lf 918836587491065914) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 107598382910851810972958756) (lf 5534689832924518449166) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 17114718399)) (node (node (lf 11068532859376786243596) (lf 1135033558861054054) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132458688525) (lf 1022399588180606988) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 8191029990041315360788) (lf 893003) (lf 893003)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1022418280012775438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 7674539171474529533974) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482449645572) (lf 3408249) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64324987297813) (lf 131956697071716) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 1044959919126413348) (lf 14564352149) (lf 14564352149)) (node (lf 16174948529) (lf 7231952435987167510576) (lf 16174948529) (lf 16174948529))) (node (node (lf 14564139161) (lf 16912539772) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 8486430111093989425198) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 1022439175163199568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 13872496543863466033208)) (node (node (lf 1384489) (lf 1117004866834595916) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 8855401038958056620110) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288199) (lf 6789095451536813932558) (lf 135805324288199) (lf 135805324288199)) (lf 3293449))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 12080332852) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 1022421578950361108) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 972880883672088598) (lf 16980517101) (lf 16980517101))) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322458773) (lf 7895990184446622285868) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070428668052) (lf 1022421580829409328) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007251) (lf 8117450194722365145136) (lf 2007251) (lf 2007251))) (node (node (lf 516119) (lf 1080958477495304236) (lf 516119) (lf 516119)) (node (lf 138551150198956) (lf 9372026949020989390894) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 7674512144379207122956) (lf 69825364418639) (lf 69825364418639)) (lf 9187586568371679461560)) (node (node (lf 12416524453) (lf 1026938369496236037) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 9298276019115222040654) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 7674638246268285353998) (lf 62129454227529) (lf 62129454227529)) (lf 3490079))) (node (node (node (lf 598057) (lf 3318163) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 139650460008506) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 1022435872735952918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 8560081968405024210970) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (node (lf 12819259559) (lf 9150422824656682041388) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 1022431476971077688) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 7674728341350577111096) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 1144009971790233646) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 9298194940028278063156) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 8117360102938608271372) (lf 1777873) (lf 1777873)) (lf 16980353213)) (node (node (lf 11745452195) (lf 1080989263820882020) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 9150621013826612281444) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 7674728318260832927758) (lf 136904835899561) (lf 136904835899561)) (lf 3359023))) (node (node (node (lf 7379454317793767374980) (lf 3457387) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961229026295952) (lf 138552290541646) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948557) (lf 1022439171539320858) (lf 16174948557) (lf 16174948557)) (node (lf 62129454063665) (lf 8117396144929766834212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190675) (lf 15301910628) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 8855473077860397006892) (lf 12416622761) (lf 12416622761)) (node (lf 189124053770326) (lf 1022435875420307518) (lf 189124053770326) (lf 189124053770326)) (node (lf 8523800679) (lf 8191291225207982391364) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229502117) (lf 1026922978548154426) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 8855365009061525962828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134705812644037) (lf 7674512145478718750734) (lf 134705812644037) (lf 134705812644037)) (lf 2089213)) (node (node (lf 103915460059301) (lf 1144050653720461432) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 1022413881831981068) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 7674584206371291693076) (lf 909355) (lf 909355)) (lf 3391803))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 8191210134026410508308) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 1482931) (lf 131955757547606) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 1022418281489170468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488242360368) (lf 8191291207615796346916) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 16107044869) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 9372062976718496792620) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885015) (lf 1022435875822960708) (lf 16711885015) (lf 16711885015)) (node (lf 2040055) (lf 8560226107782356140102) (lf 2040055) (lf 2040055))) (node (node (lf 1368103) (lf 927853682484691020) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1080976068271882316) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 6493929531958414721038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 2072817))) (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 11677679662) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 1022431474152505358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 8117306065240637866006) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447603) (lf 136354877866086) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443482329) (lf 1022424878693253158) (lf 16443482329) (lf 16443482329)) (node (lf 958515) (lf 855787295105073200) (lf 958515) (lf 958515))) (node (node (lf 102264984453258) (lf 783720902088310828) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 9150548926545760272430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810637) (lf 1130525566756962392) (lf 1810637) (lf 1810637)) (lf 16712130745)) (node (node (lf 3288670245) (lf 113258623877198) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 1117005965339344974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 8117261024846317568014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260685))) (node (node (node (lf 122887) (lf 3277145) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 138550545711156) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 1022435872601735188) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 8191210135125922136086) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842263877932630150) (lf 113258757996549) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 9371729710346070769708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 936845487771353136) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 8560226095687728234544) (lf 2056419) (lf 2056419))) (node (node (lf 1812127759) (lf 837765197128482862) (lf 1812127759) (lf 1812127759)) (node (lf 8523341883) (lf 7600896326860307644468) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 7010438364923710062604) (lf 17114587351) (lf 17114587351)) (lf 2072827)) (node (node (lf 1400875) (lf 1135024762768031830) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1144031961552732246) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 8191183109130111352846) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 97318524526761) (lf 126457528238156) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513254010252525640) (lf 1022408385213284378) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16175194343) (lf 1044938477978583066) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (node (lf 16577257623) (lf 8855364991469339918380) (lf 16577257623) (lf 16577257623)) (node (lf 135804653068439) (lf 1044959920468590648) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114357) (lf 936853188714823742) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894275619) (lf 98964972716084) (lf 55528894275619) (lf 55528894275619)) (node (lf 466993) (lf 9150503897146556252218) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 8191210129628363997196) (lf 1892579) (lf 1892579)) (lf 14093884496544902398014)) (node (node (lf 6862972516324592599178) (lf 1144039658134208517) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 9372026979807314968678) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 8560226076996030562318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375413)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 11543461932) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1044959917515800588) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 8560289130689348747284) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 15301640282) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 1022425978070679588) (lf 6107586579) (lf 6107586579)) (node (lf 16175194289) (lf 846773498109362214) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429642899) (lf 16643981317) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909034) (lf 8412526041208705155118) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2040025) (lf 1022431477910601798) (lf 2040025) (lf 2040025)) (lf 16577781975)) (node (node (lf 10847144907794660253702) (lf 1026932874152804428) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15369609413) (lf 9150611993433217990732) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 7231799294908138962958) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3490127) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 136351119769646) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 1022399588717477908) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 7305703369191469744150) (lf 8389501029) (lf 8389501029))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996995733) (lf 138554572243056) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449493) (lf 1022435873809694758) (lf 16443449493) (lf 16443449493)) (node (lf 811091) (lf 972880885416919088) (lf 811091) (lf 811091))) (node (node (lf 102264984453258) (lf 837764097616855084) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 8855464071760653877294) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826911) (lf 1044959923018727518) (lf 1826911) (lf 1826911)) (lf 16712114361)) (node (node (lf 7046832169) (lf 1117005966212005966) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 9150611994532729618510) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 7010501416418004992014) (lf 66527500755045) (lf 66527500755045)) (lf 3178773))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439662223) (lf 1022407285433204758) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007367613317292) (lf 8560262110191096102934) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879456911) (lf 131950455947269) (lf 11879456911) (lf 11879456911)) (node (lf 12416606359) (lf 8855247897879028072492) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038939215151126) (lf 1022439173015715888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 1044938479991849016) (lf 1859763) (lf 1859763))) (node (node (lf 10551960982613441822734) (lf 95666437832750) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4228341807) (lf 8486430114392524308532) (lf 4228341807) (lf 4228341807)) (node (lf 14967087321) (lf 6493947545257412608012) (lf 14967087321) (lf 14967087321)) (lf 14020088513050675347548)) (node (node (lf 3154468875) (lf 125353251864666) (lf 3154468875) (lf 3154468875)) (node (lf 14564270277) (lf 9372026971011221946454) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 1044938477173276686) (lf 128108608659625) (lf 128108608659625)) (lf 3326247))) (node (node (node (lf 1646725) (lf 3424615) (lf 1646725) (lf 1646725)) (node (lf 132503030849681) (lf 139651667968076) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027448525) (lf 138001327013914) (lf 14027448525) (lf 14027448525)) (node (lf 17114718439) (lf 8191327230915257237530) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 13825515598) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675349635222) (lf 1026915279752085548) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061571222) (lf 124808529936464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 8191291221909447508030) (lf 2007269) (lf 2007269))) (node (node (lf 88255274414891845003001860) (lf 1116991672560844852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 9298086856935755857978) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8191291194421656813580) (lf 57731139018789) (lf 57731139018789)) (lf 17114783967)) (node (node (lf 11068532859376786292772) (lf 1117019159478976517) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 6493929535256949604372) (lf 909421) (lf 909421)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 136350985551916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1022407284896333838) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 7010456384819777716246) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 16912449626) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1022438072698765348) (lf 14430134467) (lf 14430134467)) (node (lf 16175145169) (lf 8191291208715307974694) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563877015) (lf 16912449541) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 7896044228741662457902) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961290) (lf 1044959921408114758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 66527500640313)) (node (node (lf 15503515811) (lf 1080976069681348684) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 9371981929517390020684) (lf 56630687948871) (lf 56630687948871)) (node (lf 108202919607636519910162470) (lf 8191029986742780477454) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3211529))) (node (node (node (lf 172037) (lf 3293521) (lf 172037) (lf 172037)) (node (lf 91277957943850287122137102) (lf 112162266251316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364581849158054887438) (lf 1022413882368851988) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389500973) (lf 7010591492808599076886) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301985295) (lf 3539325) (lf 5301985295) (lf 5301985295)) (node (lf 101716973625493) (lf 139654889193596) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691524) (lf 124807187660848) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023669) (lf 8191210149419573297200) (lf 2023669) (lf 2023669))) (node (node (lf 516123) (lf 1026915279751708677) (lf 516123) (lf 516123)) (node (lf 103916332548268) (lf 9298194936729743179822) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451407) (lf 7674485122781442850828) (lf 69825364451407) (lf 69825364451407)) (lf 16712016057)) (node (node (lf 12416524455) (lf 1144027564110495822) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 9371981930616901648462) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 6789194530728616263694) (lf 62129454243881) (lf 62129454243881)) (lf 3293461))) (node (node (node (lf 598023) (lf 3539291) (lf 598023) (lf 598023)) (node (lf 8781505959233624260750) (lf 131953878499386) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 1022424877619511318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 7010555466210603302938) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 11543830572) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 837764094731173932) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022424879901212728) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 7969849224932702535736) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422871587) (lf 1080959577006932014) (lf 3422871587) (lf 3422871587)) (node (lf 12819325103) (lf 1080962874132348980) (lf 12819325103) (lf 12819325103)) (node (lf 14832836817) (lf 846773496364531724) (lf 14832836817) (lf 14832836817)) (lf 14020088513050675347548)) (node (node (lf 11611234467) (lf 138547391594586) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 1144046255204073562) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 8191210130727875624974) (lf 132506789388489) (lf 132506789388489)) (lf 3440941))) (node (node (node (lf 1384601) (lf 3309929) (lf 1384601) (lf 1384601)) (node (lf 1080961229026328744) (lf 126457662455886) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448465) (lf 1022431474957811738) (lf 14027448465) (lf 14027448465)) (node (lf 17114718383) (lf 6789194542823244169252) (lf 17114718383) (lf 17114718383))) (node (node (lf 151734014066692) (lf 737287) (lf 151734014066692) (lf 151734014066692)) (node (lf 8120639541) (lf 8855464070661142249516) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 127558584074344) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 7674737355146901635140) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517413531813) (lf 963872583764852794) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 1116994970223067194) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 5682263785514463297550) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17114587327)) (node (node (lf 97318390292645) (lf 1135039056419192944) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 1022401787203895308) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 6493947549655459119124) (lf 892971) (lf 892971)) (lf 3309881)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 102266258800686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 124807187382286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 8117261029244364079126) (lf 2056363) (lf 2056363))) (node (node (lf 9887797121270128132100) (lf 3424633) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716797751741530148) (lf 136354743648356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832787653) (lf 1022413883576811558) (lf 14832787653) (lf 14832787653)) (node (lf 8892402629997261095088) (lf 7674674293757002055728) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878684850667668) (lf 17046683653) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399583387) (lf 8855364992568851546158) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 1130525566220091472) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 13872496543862660726840)) (node (node (lf 2751782949) (lf 1135019265209892940) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 9150548944137946316878) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 7010456380421731205134) (lf 128108608413863) (lf 128108608413863)) (lf 3326217))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (node (lf 105015240155303) (lf 125356405981236) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 1022424877485293588) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 990895282181603350) (lf 16175177933) (lf 16175177933))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 6936804533563976614036) (lf 783720899202629676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269451923604) (lf 1022424879364341808) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007219) (lf 8560172052492199690288) (lf 2007219) (lf 2007219))) (node (node (lf 778263) (lf 1116987274514333740) (lf 778263) (lf 778263)) (node (lf 138551150149804) (lf 9298276001523035996206) (lf 138551150149804) (lf 138551150149804)) (node (lf 6376054863) (lf 5682272791614206427148) (lf 6376054863) (lf 6376054863)) (lf 1024123)) (node (node (lf 15637749925) (lf 1026938371710943318) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 9372062995410194464846) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 8191147080333092323342) (lf 62129454227497) (lf 62129454227497)) (lf 3178789))) (node (node (node (lf 1188989886728814596) (lf 3514795) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 7583703087) (lf 113263388508236) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 1022438071759241238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 7010591495007622332442) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (node (lf 12819259543) (lf 9297996777246626889772) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 1022435875017654328) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 8560172056890246201400) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476983971) (lf 1144009971924451374) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044462) (lf 9371981916323250487348) (lf 139650796044462) (lf 139650796044462)) (node (lf 122060556402896) (lf 7010591487311040937996) (lf 122060556402896) (lf 122060556402896)) (lf 9335178535360133824700)) (node (node (lf 12550791339) (lf 1117018059967332357) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 9371981942711529554020) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803273) (lf 8191237152325639897102) (lf 136905372803273) (lf 136905372803273)) (lf 3408175))) (node (node (node (lf 1138699) (lf 3539307) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 139651802185806) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027432081) (lf 1130525562596212762) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992464) (lf 999902482375884836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876947) (lf 15301640199) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 9150620983040286703660) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248486510664) (lf 1130525565012131902) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8523800663) (lf 8560226106682844512324) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641602578041397330052) (lf 1080966174076698682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9371873843126332932172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 8191020979543525720078) (lf 134705812644005) (lf 134705812644005)) (lf 2089209)) (node (node (lf 95119232770189) (lf 1144052852743716988) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1022418279878557708) (lf 59928551661581) (lf 59928551661581)) (node (lf 811083) (lf 846773496901402644) (lf 811083) (lf 811083)) (lf 3440955))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1022435872064864268) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 7674728321559367811092) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 136353804124246) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 124807187562532) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 8560226089090658467876) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1252047976952643590) (lf 16107217008) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 136901614280857) (lf 9372080991117006307372) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384921) (lf 1022438074846249028) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 8191327260602071187536) (lf 17114783975) (lf 17114783975))) (node (node (lf 10846892702916925472774) (lf 963882479369502796) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369543875) (lf 1117004865827717196) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 6789077437138304417806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 2040049))) (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 125356003328046) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 1022435872199081998) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 846773497035620374) (lf 8389533805) (lf 8389533805))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 138553901154406) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836757) (lf 1022425978204897318) (lf 14832836757) (lf 14832836757)) (node (lf 974947) (lf 882808892869345328) (lf 974947) (lf 974947))) (node (node (lf 10403070090) (lf 810742494416699397) (lf 10403070090) (lf 10403070090)) (node (lf 9224227824150619963546) (lf 9298122879135705120814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2072797) (lf 1044959922616074328) (lf 2072797) (lf 2072797)) (lf 136905775456473)) (node (node (lf 3825541157) (lf 1026933973664432206) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1144027563506221134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 8191048001141289992206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293453))) (node (node (node (lf 188423) (lf 3293529) (lf 188423) (lf 188423)) (node (lf 105015105904783) (lf 139650057355316) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 1022439171136667668) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484301) (lf 8560145016600784257046) (lf 16980484301) (lf 16980484301))) (node (node (lf 927837190414786694) (lf 125353386082309) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9002857885867424645268) (lf 6862999537914772619308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 972874283179769904) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 8560289146082511536176) (lf 2056403) (lf 2056403))) (node (node (lf 4228079639) (lf 918829990421299246) (lf 4228079639) (lf 4228079639)) (node (lf 516143) (lf 8855274923874838855732) (lf 516143) (lf 516143)) (node (lf 17114587343) (lf 7305586270103599759372) (lf 17114587343) (lf 17114587343)) (lf 2089211)) (node (node (lf 3154485291) (lf 1144031961552699397) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 9371972927815693402198) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 972880883135217678) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211559))) (node (node (node (lf 1187973) (lf 3539301) (lf 1187973) (lf 1187973)) (node (lf 97318524526737) (lf 131955086458956) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271052884099148) (lf 1022413882771505178) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 17114734831) (lf 8191210137324945391642) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 13690830853) (lf 10403111059) (lf 10403111059)) (node (lf 855785096216887446) (lf 9150512896649229615148) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804116066455) (lf 124807321976894) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 999903583498125374) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528357437477) (lf 1026919680013271092) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926021652528) (lf 7896134307331279798330) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859779) (lf 7674728317161321299980) (lf 1859779) (lf 1859779)) (lf 14093884496544365527102)) (node (node (lf 1417261) (lf 1144039658604183652) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 9298276032309361573990) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 8191345238716696985614) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391797)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 130304812884133) (lf 125355869110316) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 1022398488803180558) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 6493947550754970746902) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 15435874394) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 936838889090973732) (lf 1761491) (lf 1761491)) (node (lf 16175177961) (lf 8560081975002093977638) (lf 16175177961) (lf 16175177961))) (node (node (lf 963853893275631750) (lf 16644087928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909018) (lf 8486313017503677579310) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777817) (lf 1022435875957178438) (lf 1777817) (lf 1777817)) (lf 2023655)) (node (node (lf 11745435815) (lf 1026932874287022156) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 9298185946023162839116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 7305586271203111387150) (lf 57731273252903) (lf 57731273252903)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 91276186993368266130636814) (lf 138550143057966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104534087) (lf 1022401787740766228) (lf 52232104534087) (lf 52232104534087)) (node (lf 7315693645) (lf 7674638250666331865110) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 139654083887216) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482309) (lf 1130525563401519142) (lf 16443482309) (lf 16443482309)) (node (lf 811059) (lf 999902483181191216) (lf 811059) (lf 811059))) (node (node (lf 102264984453258) (lf 918828890909671468) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 9298185929530488422446) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 5460875833932270125068) (lf 52232909938767) (lf 52232909938767)) (lf 136905641238745)) (node (node (lf 7046897705) (lf 1135020364721520718) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9371972923417646891086) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 7674584203072756809742) (lf 57731273498697) (lf 57731273498697)) (lf 3195157))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 12482986042) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 1022408384944848918) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 8191345243114743496726) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 139646903238663) (lf 14026940559) (lf 14026940559)) (node (lf 12819308711) (lf 9371756731943835041836) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038389123694614) (lf 1044959919931719728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 7231979461982978293816) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 1026916381478387758) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 8855364995867386429492) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827037) (lf 8191048000041778364428) (lf 1827037) (lf 1827037)) (lf 1711436586065756268)) (node (node (lf 3959775267) (lf 126452763508826) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 9372062999808240975958) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 7305766415188206534670) (lf 136905372803303) (lf 136905372803303)) (lf 3162411))) (node (node (node (lf 1253521) (lf 3457383) (lf 1253521) (lf 1253521)) (node (lf 132503030833321) (lf 117661569302606) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595533) (lf 1130507970409906202) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 8191345245313766752282) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287171734) (lf 1035922479141044268) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076770979996205891734) (lf 124809066807384) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 8191327250706466537534) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413499043) (lf 1135006071070359604) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 8412679170193105797178) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 8560226075896518934540) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 17114783935)) (node (node (lf 11068532859376786292748) (lf 1117019160351539302) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 1022395190134030348) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 7010438369321756573716) (lf 893027) (lf 893027)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 138550008840236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1022408384407977998) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859787) (lf 7231817313704694988822) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 17046683738) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1022439172210409508) (lf 14430134419) (lf 14430134419)) (node (lf 16175145137) (lf 846777896827027504) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 9371783754641110941742) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961242) (lf 1022435876628267088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 13872496543863466164312)) (node (node (lf 15503581351) (lf 1117004866700378188) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 8412679181188222074958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 8559964868217642598414) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227913))) (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (node (lf 91277957943849737030778894) (lf 113261777895476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 1022418280415428628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 8117396137233185439766) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679371776148) (lf 138001327194160) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056437) (lf 8560145030894435418160) (lf 2056437) (lf 2056437))) (node (node (lf 778267) (lf 1026915281966759980) (lf 778267) (lf 778267)) (node (lf 1135011022429913260) (lf 9371981913024715604014) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087631) (lf 8190993956846249820172) (lf 6376087631) (lf 6376087631)) (lf 16711884985)) (node (node (lf 15637749927) (lf 117656670388310) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9298239990318203011150) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 846773496498749454) (lf 66527500754985) (lf 66527500754985)) (lf 3162391))) (node (node (node (lf 335877) (lf 3195229) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1022425977131155478) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 7231916395095520575514) (lf 7584210991) (lf 7584210991))) (node (node (lf 936845489248256140) (lf 11678031918) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16577405095) (lf 8412553061706957799468) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 1022425979412856888) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 8117423177522647384120) (lf 8121131109) (lf 8121131109))) (node (node (lf 11208532131) (lf 1116988374025961518) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 8855464075059188760628) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 7231916387398939181068) (lf 1810649) (lf 1810649)) (lf 16980549821)) (node (node (lf 12550774955) (lf 139647037456474) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 1144050653250650202) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 8560145012202737745934) (lf 132506789388457) (lf 132506789388457)) (lf 3457325))) (node (node (node (lf 1646745) (lf 3359083) (lf 1646745) (lf 1646745)) (node (lf 8855234388183685070992) (lf 131955220676686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 1022435873004388378) (lf 14027432137) (lf 14027432137)) (node (lf 16040714415) (lf 846773497975144484) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243022085866012676) (lf 1106010) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8120639529) (lf 9150611975841031946284) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 1022424880303865918) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 8191246189211708604484) (lf 8121147495) (lf 8121147495))) (node (node (lf 125905692598437) (lf 102263507599418) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 1135009369000984634) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 7010429358823966933006) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 9408965512754617893054)) (node (node (lf 103915728511147) (lf 1135043454465704056) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1022407284762116108) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 8191048004439824875540) (lf 909411) (lf 909411)) (lf 3326265)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1022424877082640398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 8191048005539336503318) (lf 1663147) (lf 1663147))) (node (node (lf 1207006484530044932) (lf 3449251) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11363716797751741530132) (lf 138553766936676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832787605) (lf 1022418281623388198) (lf 14832787605) (lf 14832787605)) (node (lf 974965) (lf 8117396151526836600880) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9150512897748741242926) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 1044959922079203408) (lf 1810525) (lf 1810525)) (lf 13872496542763149099064)) (node (node (lf 3288670247) (lf 1144026463994478597) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 9298122896727891165262) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 7231817309306648477710) (lf 131407143297191) (lf 131407143297191)) (lf 3178765))) (node (node (node (lf 1351813) (lf 3178841) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945543) (lf 1022425976996937748) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 999902481436360726) (lf 16175177901) (lf 16175177901))) (node (node (lf 113811198697611) (lf 3473791) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759972) (lf 8412499018511429255212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854576788) (lf 1022425978875985968) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023651) (lf 8191246178216592326704) (lf 2023651) (lf 2023651))) (node (node (lf 516111) (lf 1135001673023848492) (lf 516111) (lf 516111)) (node (lf 1564735) (lf 9372062977818008420398) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 6051207673089068548108) (lf 8523604055) (lf 8523604055)) (lf 1040507)) (node (node (lf 12416589993) (lf 1035945570965700694) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9372081009808703979598) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 8560081961807954444302) (lf 66527500738601) (lf 66527500738601)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 117661435084876) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 1022439171270885398) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 8191183115727181119514) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 9371783753541599313964) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 1022438074040942648) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 8117504242315940200504) (lf 7852564533) (lf 7852564533))) (node (node (lf 8338730055520019054755) (lf 918833288956182580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228325425) (lf 9372080995515052818484) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 7674674273965792755724) (lf 827491) (lf 827491)) (lf 2089087)) (node (node (lf 11745452171) (lf 1117018060839911524) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9372063007504822370404) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803241) (lf 8117459183229922230286) (lf 136905372803241) (lf 136905372803241)) (lf 3457327))) (node (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 14362034262) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1044959918455324698) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 7674728330355460833316) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147925139) (lf 15435874309) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 9371981911925203976236) (lf 16711622837) (lf 16711622837)) (node (lf 189124053770312) (lf 1044959920871243838) (lf 189124053770312) (lf 189124053770312)) (node (lf 7986798679) (lf 8191345268403510935620) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412490009117514285188) (lf 1116994971095728186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 8855401037858544992332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 8559955861018387841038) (lf 128108474179749) (lf 128108474179749)) (lf 2089201)) (node (node (lf 103915460059277) (lf 1144052852877934716) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 124807187365900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 7674638249566820237332) (lf 811051) (lf 811051)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p35528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16423cbc8970f2e0172838c4692097412c02e505980ba41640b5506f858e0bb2836c6db0c5a157c16181610ae21d3c835c863113e22ba834c11300f508f611e8198907f20fc3dbc8a50f6d224645688910d65419683280f520cf21043d7c8a70f5d41961dc84fea0c71e843ca5061874e117282fc04f00a20bc2449c89f11261aca241c48300f51f9e45687e69087225c42147ab914a1eaa82ec82f0f43229c3d0505b809e01441764b978a6214d45cb50598f7e1e5282bc86f0fd5415636386b709713e5602e8f951089414e1598338a0a31494210504ba0961e5a827c3bd09fe11ac826c8432097225c418504984e201ea3ccc05d0f3221fc42284fea08f279c4f4807aa08b033c03d4f199e320d9a821c11b00f504ae28184ec825304ac0128128a08309a4335825090070c44401851c897f0bc417480e70226043a25bc4b70d7612fa81fc37306d612d281ec6350ea540ee14a829307c5200e401880f10a9073e0e481cf02d520ee44f883a90f31954230860310f210ca416c85d105940e6407880290df2224437503784b208ca45bc3a10b411fe645b87f90ec71cfc3b186ab061940d67aa88a8a06719fc12b824ca06322a4425c8b90ff2212c7acc7430686048c817830f0c023d62817c3431e39209645c88249f5715847d5502d8df619643b0502b819a030a814c3950b21409e2d5867ea04b178c811c1bf061140862378456a03f0f8420d501d879e01ea80dcf9500b940660de85e890f321e445688268feb216c3fa50178912133280ac5012009404e2ce85e6a023194c3b0487b90f6180a455c73d0dfa1d923c5c78b1155403e23086829f7b1d041ee86331f7940360ee8620a0170e3420d500984ea3962803c2751d5d401624784eca00722e442547678e7e1d9a800c3a11e253d6e32f87668f231cf445b88bb0f221e2c454884d1eb53cbe3a48f2e9fff039c0934ffd8dd212e213cc491092600c213ac27900e209d27fdc74906ae3c3a7fcc74906ae1dda7fbc50109d513c638882f089d713c436084ea9feb19a43104ff387d20f9c018474d8e7e1d347f8c7e11fdf1cfc37d86590ec516662b085989fdb159433783a10e1a169a7f5c3e11f813fa60db81b10b093f9e2b28569033121de3c888770c053de630188a9117221da429c63f1ef2085413481988f1b1e344294fe58c6614847f1c5350e7e3f843a688a90f22212c45b8f489fc314d41ef865f0e7e1a7c35187611ea614527efc8ad10990f8e1f283e300613d4e7a9884c9fbb0fac7edc02d024d0dd6049837501de00c27ecc3310c9208527ebc23d04f53f5612f867e9fa73ebc45e4fd18ace15a40184fcf8e920a341954fcd8dfa14ec3b048239112208a7e5c45f08b13f2633f8fc7915622b44414fc59e2e22027e1c48f09dd3f063258f729f7f0f7439f8fbd91761e2c42688b70f2222a4290874d0d4614527d1c5651f453eee3298fb98e7e1d8a7d1c60b1f453ede12f86829f6b158c37386410b093ece0ee82509f63158c3228f728fc33e6c45b478f8f1e1f827d3c73f1f4d3ebe44f886c9f5b071c12d82309e473c8c3014fab872a16627d4c0d104f53e9e0e3834904b21da47cc82309f4b180c428888910f53e8e37685848ec31cfc3b048219042212a7d0c8b7104322e44104f9f82360c227cec84b1f3722e445447df91121f7a7ccc7df111222fa7cbc0c9018e0094037810e9f2b21fc3cc4f9385221b4407582ea9f230dac1d242c7807e06c40ab8180857b0af435e82c6815300ec10380a89f1f039407186d09f1b0a1c1914f8b8e22043a7c4c66b016202a431e808903be18827c3c28505d53e1601e82850522040a789c70f1e253e0e01e811700f5167e2b2859f0c413e060ab817e9eff1bc41604f7d80a60dc41f083a29ef701440e981d503313de60d981b104293dde223837107453c467888f7507520e9c21f836b08353dd61e183c508353c462238f109ee71d240eb86209ee319bc1f086209edf01440da807a9edb038408144e181c2045c08144db89c2136c3684f6b80a60f2403d4f69840e09f27b3c0ef024d3d962b287470e0e1b427b1c64b0429049618c81249ec30f4c39a86950bd13d7e01d80a88f7f229c3df447788ee01ea7aec73d0ff220043c8878d1152214c7adc5170a321a8c2f987549eb31ac428d4f5791521e443fc888f061a17fc35945ef8bde17d4359830d1126227c3fe45098e0614242744f5591721fe27a9c78b11753cb62af86df0c623cb27a8c28705893d3e2b185829e9b1c443684f4b82c2095c0f64f498e7e197c1ef87610d5214527a3c1c9062120363c7880c9e8b048c1894f43851a1b427a0c7530bea0c3279fc17b1e7b158c1c6858a9e771b7431a874e9e731d2414683229e671cfc79c47fb8e7e3ccc3c888a91e561fec3c588bb1e731d943b3869f0bda1d3a795c30f0d4a3caa79bc8bb1e6b22b43fd4f338e7e1fe445b830f0d561d92798c28106193cbe14681dd06453cb60b485769e570c442fa874e9e530f3c2f44f278e7e212c42687910f1622a445d874d0bda1d82792c5a90e313c8e45688789e431b54319874e9e3f1b6417a871a9e3b1d0409183109e370964330834906ce1d8c78cc8071e2f22e445b4f158dd21d72789c5650ce2065c2d34f1186e20eaa787c70b0eed3c3632886551751178e037807504f917862f080790bc5) (ReplayFast.packedGroup 6 0x12e2129c675049a094c0ef80c2a1eb045c08150f383ba0c8a778d06d0a313936726813b1de143c6140830ea1df022c06450b78c8642da876cf8f020543ae3e7837aa1d3041c3db8792a1cf1bb47a750e58a4a0e3424785010dda12d2805c46d07c2190c292900aa1c7190c80550e1811640aa86fc08b018543760e48802a1b711b41f08452a1b318b42b750d58c661d52864c6430dda42de1c68f4ea10b1b54839c6330a4240f4836cf9d0ea9418606780c6a07b1224290902987ba14527dfc1c10bc93eb61ef85149f4f18b43aa4f9b838217a27cbc0cd018d115630984549f130dac1d34f699e4621aa7a4c04b21a93d1e01990849e8b1cf483648038e86200a43cc3db10f13d0639e8f409673013459c4f31803a4182795c291216d12fe82f84be90a7014442945f180763e222f7c5f10bdd3c6e39e8f2a9e231cfc78d48b98dfe40a2456c6611f4d229e3138fbe914b014c788489f8a6a3d2244ec7431e89225e2b090c8912b1d0c798488f8ac241ca11ec0510479222639f8f9a839f00dc0e748878e863d1a43fc73d207921f632b8fac90f7013c7cb4873810a3d9a434c0d11ed1165e2b085968b2b15842ca43118e860c422b7c55f0add16462b0859082db00dc0b6416b806e05aa1bec03906f90dee01c837a86ff00e41bf409d8066027204cc0330131026e019809a813f00cc04f4107808e041a07bc03501ed02de02280b6831301240c4418b8092062a0c3c049030d03e601a80f8870300e41c0418d8092063207ac03501e90e660258398872f012c1cb47658e7e1d922c9c5610b251f4e45687d290c322b4430479d91721e7242ec8b910d120e645c8838902b21fc40a47c190fe1f023d2c87f0f4920ce43f8872903b21fc419481b90fe2072409c89710251f2644b87c88f63225c3d8480f912e206a3f6c80f0fd91f6640787d8907b217441e47bb90ba1eea43ac88910f5218e444888690b7227c44e47e9913e1fa240bc89f10c520164028816909320144244837900a20da40fc805103d215e42d88748fc7216c3f147cb90b61f2a3e1c85b0f85204645388568f9f229c40841d1914a07423e2c8a50f891ace44a86b28f3b223c359460390fa180a0e8c7cf03a101763ce805c8f371e6c02e47958f2a01723c9c79300b9435e29c835102460c3c358873f0622180435585fb0ed2213645d88ad109a14727adc73f1eb50c363a1830c86271d0c189430f8e860c3a3aac73d0ea91d4e39e87529e431cf479047698e7e1da228cc7410a3114763a0851c8a2b1d0428a45178e82145a28dc7410a3515c62af85708aeb157c2ba45738abe15ca2bbc55f0aed431602690c4a057013481550818aca420285dc46f2175428e31e90a2a083074c8204f8b809e3e2a054c0d101513c563a28f149fd3158c7f44f9180a63e427ecc1d71fb13f3632f8fcc9f1b1d247c64f7780a63dda7c0c1b11f01138601e84e09edb00f47b64f6183863d820ccc05103310e9e02983a68757014c1d543a580a60e921d1c05307450ea602983a88eef1d1c3bb4f0f8e8e3c3a0bfc03f02fd0cae3a4832a815f00ec05740ab807602aa0afc56902bd040e01e8102818b013406240c9809a03222d3c5650b4d043e027810e818f013406340c1809a0302061c04d018502b601d80ac816300ec05845858ac616122c4c5630b1116962b285a48b4715942d145a18aca16820bec03f02f9060601f8180830700fc0c1438f80820e3a191c74906450c963a48324864f1d2419343298e920ca279dc73d1e75161e2b185868b17158c2c5475d8e8a1d72863c04d218d2dde39e8b76804300fc01045838c72160a847c63f211d3f9e0288fe6a1ab0ec48384b3981820234580c08f0c412b0e580825d04be2b0a580cb3904b22c02869c3a70ace0dcc36850d18da203c486650cf8c32078c0f086d1092b125424b8030a19b1864866506580724192866c617012a3f42865c02d004a0faa864c6590b25431e067843d218b023c06150c383ba0d54128509f8aca065c84f4b778e821d0c5bb50c18c6205a40f648b78e0619a42b285cf116d42fe02984eaa16b0c0c85a506180520fa483050bd891e12ea83bc6e320ed42ee33490b987c2116285bd05f0056039c0cc82f0a16b0c0403d402180c600840c050b3803a007c09350b19e2e217a857c1cb21570d3c85550ad8a3e4292855c6610ff31cf43fc50a5807a010485250a98db618b43a7c73d0e9d429e0eb82168faf22243eb50a58a1a12da851c03b008211ec21250a18db618b47f847518e7a1d42798c1cb1e61427e2e78701210142760fb8620a137061412b82309f37122429885168ff31d3c7cd87f890572224415509986920d144a2509786963fc284ac5310ec1424e45a880d06cd3fc639e8ff10e9d1f560b487d4853b0a0414e4865853a1fae43288890fd5424619d82c4a11f00ec01f826903a6085a3eac6df0abe18c412c81c70ae207b4431889f0fa942263729088a0fb096483e508d8e86072c18682330fbe1ffa845c3390435422601e803f050a42223edc8b90fb5422617f82c2a10f06746585063a0c60172842c05d20c6027a841c06700d609ca840c6650b4541fe7aa8806a0fb071c11845838ac6160a436c86d113e20a22e9c28d05d1160e37085d30b0541ee28184e8a0f3222443250778a1a12ea83ac7470e9209041ae50738cb2)) (q (ReplayFast.packedGroup 6 0x498e3e28187043e0302930c59b09ae0e9a92fc033008e036c92ec79524b71ebc07a52598c1a187c21052578e6a0c2292ac0dd01e9494e377858a88b70da41bd445588aa116a928c66d0eed20163cd87e304c51ea61bd88050f51472e03a91caa17319cc85c524f8d6a1b0425c524d8c0a184c210524b8c964662924c7c5030d491e39c85e89f93189c7e45245876a1e5a921c62724831b743a75205850a481291fc70f0ce2065c2d144138c16187c10a44058c921bac3ae42ef880a104c31042e785de1b0c173523d83860f5439c85eaa477126425486d0a47303b436852378cde1c3c2d1523581b603d2919c2850da148c60ad8180855f0abc08142bb837a00ac7c782bb245f15f40c0522d8afe17aa3d3c05b02d61f0c3da87a7245703dc914c00d01310b3616c82cd0da1489e04280aaa44b0244093522380b605b407c92218f861ed290fc7ad243b1f140c5521b852200c290cc07f016d485e04180cb01851d8e78b8f550ec5485636686bf05d9484e3a1921110ea1ffc45f8762a4231a9c357920f9f72483679b830ca41706e40c04fc99f921d52904cff323b9481e0dd817ea40b1c1417451e5829e05b40c5856b0b1a179a80ec0412039442e1de9070a0a3216c38c432188de0f84190863d20a2479488552018a6245228fec6f104f212ea8f2c4150ab947568ea8366a0eb41ac2b7439b8d560c32190c39b0c7a11bc33483210d3a41d4237866907c2115c31e832123de0b4c167908086430f8431e846f0cd2480422b91ef08de0f84334920108ae1a5c1cd839f0b36167419045f1822e0acc184432188de0f84334845700a60b443ba863d23ca17c41ae87490592188419081e303c2481401882790da212cc07845f188de0f84334845700a618f48f2824f03be076c30e8031052217c424986d08be311bc31e83e10cd2093c0e9861d0a9e108437891fd0be106360cf818ca40319a42269201059e480e38785a6a40301340e1873505a21dd41cd846f0c7a0f848f2866924050e6e1f0863d08de19a42b2856307361cd40e185e70792481c229439b88de18f4334839b0d3947de33081cb0ff10e6e2b283e124020e6c8fb4857877a347a41ac85710690e6e35f856507c211340668241073603047c48083083d48061f0845708a6033412080c101064802903c7350386179c1e792058a9e106a901d2030e92187436386c906ba153c16780bd017e106c1e78f830bce15fc1c2815f006204a407852038c42023412380c1019648062a78420a0eb03341209075167147fe3e1879aa3fb01c403780d1061247ee39a869ca3f31bec7f78fd3111d47de8f78458a00b072c1194f8987863e221cdc1bf00a60f848f2839b00f6044c80251f58df63fbc8f9d0fb23e3216c45e51ef8a9e150c45251ed829e05aa8f5c20302fd47a612080cd04e5479e0148f5ea3cb010401d841e899f0e442674f4d8e920a347a651e38fc21d4a8e4c28d239147863f08750a3bf19bc0ca85a6a3bb19bc31051db810a049a8ecc08b024d475e3f4829ea3ab1f4c40451d3851a0baa8e8c1a92035473e36a8750a39b1e943d951cb80de09ea8e4c355238f077419551c5907e041a8e1c6f50ec9470608f8328a37f065c1785173824645ca04ec46b20ba02728c1d18306963ef47f288ab14ee150c54251bd8c661d4a8ddc0e7021d3cae7958199004e049a8dcc347038e45e28dbc12306863c6a8dac1cb205d45ce1a19172a3671bd48c751b18de21b428d7c1610ae146b6337870d074216828d5c3d50bd546a60b486df0ae1469e1a98764a34b0d4c8d1c6610ecd468637b8892913b0d340e5889ca33f074c10c519d83a609428cdc6ef0da146660e9862095eb18b431a8af4a32f19d41ac8776a32b0e44277519387be198c21c519186361b423c7cff30c41180e3c78602a31f1d548c6c7e10ec9462e23683e1226f19bc89b51898dde3d3a8c3c0830061461638085a6a3071494533506d8c6641b28c0c17b0b0945fe38685a28f231e443b2517d8b52168a79fc6ed1e7d45ee36e8750a2f302d43318232a2ef187c10c517587be02d43318436a2e73d7418751718b5216128b7c073071d45b625c84b70dda0e3a8b5c6010a3945a624784b8a2cf3e7428c5165870612d28b1c32d0431458614382c0a2bf0c64094515d841e18828adc17b22b319142c55157865e1d728aac6770c41454e0eb8322a2a30a1c368514f868644728a6c34b0ec9452e3c688c10ec9452637a86d51e4d451e3c58754a28b18b436d8754a2870234064514183ae3e3289fc1e1227b078c13c513b810e3d7a89cc16f042944de1d08452a26b19bc35d86b50742168439784e8a267172c85b51318c6a1d3a793cf270a2a17cc2fc87550fc21d82897c80f106144b61ee812321b944ae2d483910b4144a627a8716a24f1f843a751258ce21682891c0cf04a144861b583a2a23f04c4266511d8e9e40d4187511b8cda1c1c1e383d50b41446633687070b4e168488bc1b70bd5445624784b48173077c05c8250a227039c7c551119fbe1452887c37b100a0172886c6d70add442e292841aa213051445c510790ba2262882c2f3057d440e04580c0a2031e2c44d50ff88be10ca87ec1c30bc943ee36b85ad0e3121c60e185e8907b216c427414587be122443588711fbe20b441e851d0872051426750f98f361f2c0c350f78a4e) (q (ReplayFast.packedGroup 6 0x22e62b088b8a213289494292f9221244d45188673144214bc95352fb9f3a146a942d2f90a5a4a1297cd1090d8244d45189311262e22a480191090d9e121c89a8a3111ae23641ef851d023e44fc98652df8eaa3e747d652a7891e288a942d1090d8244d47fc8a30a2134ad451792a7145a4bec5118a25114e14cc8398a1f250a4c1c8845285a26a28c432a8a210a8e0d5c9815109a21228a445392fb1446289495a8a2f254e28b48398a1f25f2288498a85250df2189c2a89317116222bc83c886310b64a1438c84b505ea4b7a98bd2b5145e189c453874ea62b44d451892d98e0e4b6297cd13514624424514866d0aca4ad451788a707c23f0450092eba2623f1c7ea5109a56a28bc9538a2d25f6288c37c8a25226a28c432885b122124c5497c85b10ca2158497588b8a62b44d43858a30a2131584296854714420e5488453138eaa440438b531194424c3e33985471ff14a9e89a92a6a61b0d5c19553098e163d0a97dd1351462151489a8a310efa44d45188709114e28b497d9309145219442d8828d06ae1ddc30a860f06463d343ab8a2f0c4e1d3c45888af10de216c985c5910e2e0e4427a84e8a61344d4518870925b14bee37b92faa60f16a42dc90c9144d4c161c8845f08a54c0e32786510eee1c1c51453018ce63c3a97fc85d11514bf645888630cf94bee96c8a28a5f328843398ff8a26b289495a8a2f0c4e229c3a788a91e2e4be432992b5145e22a478b909514464bec36088d911ae125c89a88b10a86218c31383a1235a16a433e845f226e477c7f952fba26a194c4548f17212a288c2a1850125ee4be697a8a28a5ef0e8438684e8a5eb14e481650958dfa425289ad2b5145e189c4538a21226a123c51191271f994b9e8168fcd14524b9c51152f38e0a3d0a978c645043144d695a8a2f0c4e44d451092ed0ca6229c3a492f114521bec81688bf117a22ec83c882b10c6216c3c587550a3e4bd425c84b5250a4bcc2d485b10b5628b4513873b0ac61b447c7828721e94bd645384f50a1a28b42d88716a5e74a142d885ab145a289c381838d1446287c1ca846107b610ca942c377114e19f42b79284a5e31c3c9785285944e118494252f1a26a15947a152ef88be16a433e52e78aca3d32958c111020544d6973852d25621bec37a86fd145228b4511913525da2882958d2e70a5a1aec35a92b5145e1b8c3768a2d144e16e497592ed144228942988a230a0213a41c883a125614bb629a8a24a5d7189c45392e9a5c621aa973d2b5145e189c32988a725ba4b968938760a5c71e2c3a752e18b721c5a96fc6f114354b7637a86e314594b6e323852b1e294b661ab9250a5af1b8c96ac48f1e993dc62b28f70a5a70ddc2b74f438e923d0a968c8bd10b61c5a79ec6ed1e794b3e96786270c5a18cc31a8a2b144e287c5008787145a0bd479f8a1aa59f229c84b52cd8de20afa965c5ab0ca23f52964d13114014b1e95a8a2ea58b4a1c38b52c38e2e441c2c852b58dd24ad2960cfb90bf60c3295ad2b514494afe38c92bd90b6221295cc25f03d90a7617a829ca56b1dec518834b0f0a28ac95e8a0104be1e0c516877b14624ad450e92b90ca61bd47dc88c3101a149c3ae832f06ce0bd450d52bd8f0628b43c28a2b0ef628c495a8a1d25720cc495b52bb867e3ce27eac62b1fa94ae632986f5114e183431186490c821d645008a2704be16e433f88851102205c78b85711f7205a419f8f8d14354ade293875ca56b1dec5188783145a1bd43c28a2b0ca64ace1a28fb911763cd486b52b1911e28a2956d1f11f71224617a82811122226c38c48a7914e289c36d86d7145e1e0c5165291879e0e3a453c6d311ae23644538a1f0c864ab451786d50dba28b450d850d0a4a0e3425a858b096e124c0b99290a55b4ac49568a2aa5634ac43c28a2ea563229c50f86d5253a28b2453c8a7145e4ac43c28a2aa563229c51792ad8c824ab2957c653068a484a956c6a50d3e1b4c3bd8783146228b432986d91436149c3ae832f0666287450083450392483a453c8a714494aae2e5873aa5530e547e6853b117e20ac21948a78daa28b445387871455229e36a8a2d114e4a9e3be8a30914f1a7c3298539114d4a963c688b30ea541fe83f8366a5471d1c3859232a5430724186529f8b52095c33f529d871a160a94dc5a921914a6638786d08e5f194c37a85b90e5e3ee289ec6cf24da44f4194529788da407a79fc64b1e7d441645f88bd20f2216c2b8871902c24412940d281117d4a561c686430b160ae425e5293857212da948c10107c61762947c6270ea54a360bd8645042921864308882a0a3414445e528b8b7215c49438718a51316e42b7528790c2226a8d7d079235d4a161c68a1e914f229c3b0488d8fb222322ecc6430836108c7a780d30bb6176403d52838b5615ba940c8630cfd49fe360873aa4fb1c1417f8f86a4f73c5c3b052799f8a1d8293bc38d0979460632291808e5f3f1433e47278e5e1c9c3685275845a061a8eec29902d53df61d383a31efa4772939c0eb01d21b42938c08301963d7c0559217018249be1f086772495461608881030de23e2c7c286d0884b19c4126441d8bca46142f54419884a182c20e440988321024310526d8526078419441898b1e0622935c6450b0949a64188465084e485a933c03301f21ecc3d2901b000a026a932c81f0f99) (ReplayFast.packedGroup 6 0xdc645536b877e0eec6815059829e41629b4d3690f2948ae3d7922aa6d31ebc07c536794ca16b45315365819a090413d5363803a017c05552b7856a4c6a8f9c64923e61ae495b53618d961ae425d535f80924d760228c16a6b7020c0625359a42e093a999c67b26654cd699a8ccf033e32c299ac1ad03463272994c3c7266947ce2b2856706664ca48f987370f0a1dec2a8855b269a4d5c9ac8501074d4d669ac86170c1e114c9ad932d1a3e10a453e853914e14d669968d2c985b30fc2648c2ca67701c40378308a3e74ca419986bf0d9615942b3875b0f061e148f99357074e0e942a1933b09d94d5e03b8079061147ce19993290eb61e0c3c2877b0d7e1b2c9ab852d23e613bc99dc10526b147ce9a6933b05e6158c2b2935926b613245438a8315022a2c37b91f320594d6e9968d14a6b34d3436586b9265a318496784b8a6af0ccc994875b0f061e149a6933b0ef60cc435f86cb0aba13a422f8563265a34b468a84c5150e2a045268a8b150a0d14397c6250e5d4cb62b1856526594cee2b18565265a349a41fc83f09f14ca63c293290ac615943c185e119ca4cb6996933b269f16c42dc8a98a6530ccc9a787830f0a4ca29aac3c10f314d467b6806126314ca6994932ca69f4d3c19987850ef64d44967935518c14b3e08892cea6ab00f40988c7f1eda03840308fd1011604e4615535383660bb29a8c5630ad24d44997818103724c8a9a8c5630aca290451f8a3d148e0d941b086511fde1894940534f8ac615943c187850bc14d362b185650386179c03b8308a637158c2b4931aa697336c66a83f717f94d2636586b909694d1e01280aaa68b31a46318299185d4d0e22083a4a6530bd49945341858e485299fc04b008e315a99ec6bf0d9615942b384ef09da10fc1d2533b8ac6159499ccaa30b5a2a6a99bc5630ad206f40c053358aca159c26983a6a66708a440248dd91ba237c03d48d991ae236403d440b88164cc61e5838ea0b71afc366905aa63300f498c532f9936312414c8ce4a65b158c2b2932b953a2aac2d58aa4a653158c2b28a41147e16ac51e53278ac6159403280630bc94c962f283cf09694c8e6728365199d4c8608d807b037e4c7e0dd8216a63b1f143c9531b8376060262fcd131a46132462f531981c202147e853178ac6159498ac07700ea1792988c08301554c36373875ca5db194c37a8fb8a3031bbc8c050138792404a7cacf9509f14b9e40d8844a5bb19147a752cf81be040a809c1b720254a9e38a856d13c10156005805509f20dfc40a884489bf137c27386d0a513055c0be527b81a23d7a8e0c181058e06f42d151358b1606f47a751098c96086a85bc1191ed93c9636b928894031c9439686d08ccf4b1c9538a310696199c51186fd0a7e1d9445d878b221228ac45391311402289424490731e4e3c9450f851f08f644d43a74f25914e199c51192a7146214fc8848a2b20e6287c23d84890dfa3c9c28f834b0eca22ec3c59131140218fc0eb8fdf1e4a235c46c874919e21d3c85b85f32076470428e51358bda44d285bc8a70c42106c327838d25ca18b45134fa7823e2886244851c8ccf199c50f90b71449199e8848a2b1f4e288433492b5145e0f84333862d0c6a289c7d88a008ccf4ad451788a725d23e9c5108f25221228ac334847307c2114c1c88667146249ec51490bb0c7a1e1c51686f50e92223c2d485ad0d3a289c0668563167142de3338a31221228ac7d38a21256a28bc79288a70c6614843aa88af10b642dc51492b186961d3285bc48f26193e9e3338a31256a28bc7d38a290df6123c97692dd117a216c8848a2b114e1e1c51692cf0e3243ec2d48a272192287c7de8a249f4f123c8848a2b0e1a15943338a31256a28bc79292ed0a0213b496e88bb0f163e9c28f90b70dda42a451350b78e921b4425c8287052a4ac27d3c8a71f4e1d5451386330dda172485b8a1ea5bb197c97392dd0ec14c3645388b7235a4bdc51685a909ea1bd438b527b87c211bc89b4ff9a4f62262333cf25221228ac33387091ff14be645d878b215143661a591c29e4b4b1c97c8a310a5a1d2486c8a231e4a0a1c9838a29205a22f442d86fb0de2123c8848a2b259e1c447a18563144e43ec3c38a2ca60f159438691b0a60712ec20a84b89e4b442451587871436436451192f9256a28b417a8a310dea14b44538a2f0a862894510865f1fca1d849728a1f117a18b442d8f25144d4be686c8545144546c624791b0a50b1c141755135a21228ac31e876111761e2c8548a27071a3cf410684189e4b3c9486450d9a50a44d42d492b5145e130429691091456229c512848920e6287c31e92a71462152c37e90951e4e22fc28f9079252e0e341bb90d9144d4a9e884877f14554a1689a92b5145e14b48848a2b114e28948398a1f08f61dfc453852d144a41cc50f863d0bda16a42608a310a961bf41a58659231e0f843b28a290a3e106c45f85c906ee41e42b78a26a26b44d432792b5145e130429691091456229c3a48a2520e6287c31e847b0d3a153c3bf8a310a9619641f08a29084215947b880d11f82078c7af5135a56a28bc29691091456229c3a491351442151c5128a31091241cc37e9095143e3c9c45f88bb0c7a147c83c878b252e432489883770f0e289c5008a2d0c5a075c2b78f710b5a28a289ac4c1221228ac213877f0a95)))) (q (q (ReplayFast.packedGroup 6 0xb41bf810900f213041d38191021201e4016837909820e9c387923886ff00b48098e27021201e41bc84c1074e163406f8dfd00b603640db81bd03863a3473b8e97029e0a6490f80f686f34f7c75680ad2026389c06f8dfd01b24e7a15dc6b5097502b60568eb107820aea056c02d2026389c07580e906fe3aac06f8dfd01ce394c084807100b6036401281b7037a070c7468e771d2e0a649ef8ead01ee1ecc3d287c123da4e640f3837927d60ee46aa8ea7081e02b29cdc1e703054e4614880f0a027404c15d523987464ef41d3506581de48e2809d0650982042403c802d0992131c7548eaf2736404a94cc07f013549862f08f3d8c863cf2874c42927d14196023805b01b200b40988e5301de03b40708dfd006a4a64755837f21d136de0a78186818700940614cb785de02aa084c10901be389c07081311ca5134e1e3807a86ff0eb41df83b11d623aa465a8cb7076e0ef47538ead09524984368410989a60424758837f1d5a0f046fe805b01b236dc753906524ba1c5402493f29b6f039c72983c100b6036492e804b008a04dc7548db71d5e138c9c853c98e2a13fa9d2c3c508820e8a269c1091d620dfc75683c11bfa016c06c93c91c4d0dfe1bf8ea9078e00b426983a3274a404a269c4d909a64ece713813d1d5d4e962268eaf027a389c26c93d2a6e3034c9b85299804a04f49f78eaf1b6e110c06780c28e571cac39192728f530a5c07b437f8096016c0848eb1076a37f406c925c843b0fdc3d493ec82130dfc3948dfd043a0dfc9ef8ead2532036407a87b300b600b4084925d27664e341d98eab1d4e3aa42bd83a30bd611bc1c7529980b603641d6925c8213130406c8dfd06fe4f7c75680f50f5a1edc94c93cd0212041c713529981b203d43d9821d00b600b49d9938d1d563a9c2bd85eb08ff11fc1c751fd8882030a1bfc0d91bfa087402d8025003e005c015802d196a32dc92e83ad05764ecc1d98eab1d5209e41bf8cb5196e1b0c2cd83a7074a137c26d84411c4e3abc0a58db686f30fb41d6856b06f20e3c753421d808e47f471342138426183410e51fd805a012c0248ea91d1a04341e4859d074d404e9f78db6907f130408342d9804a007c00b802b23f90aee9ef8eac80b7016c74b81af1d62069c73b81a11d1a0b647138cb5196e20fc07082bb1ca60b840a38ea4907f016c41f828b1efd20fe00f80170056009413c805b1d2e06bc75881a71cee066c0c0922f0afe4f7c25d473180560664148929886ff0a4436842d78afe179a153c11b27a1016e65b8cb5054e39dc0ce8e8d05ae0a44012802b002e007c01681a91d62016c2ce8815092a1b4439886ed2025016e9ef8ea905b2389c02d80d91d5a132441f8106854f0b6471380d9005a0a9c38782d70e223a340d18eb127be3ab440a8ea90992041c3dc87af0f9e0dfc14b82b501ee37f21bfc05b033600ac0c0856b0afe3a9c1b4837e902b0f241d342a78522066c0158cb5196e124c15386d10dda0602172c41501550b660cd8cb5196e0b9474b82d505b23a340d1819d1d624fc473b42e5902a32d465b81a1034e06bc7468e771d620b949d29272902b037c40a80e91efd20569fa8eb1102a066c65a8cb705aa1c3c74693f1033a39da40ac8151d624fd60d181af27e73a3416a8e96902b0a5c06f8dfd00b6066c06c8025196a32dc9f992730dde1b9440a85e6a7e7037c07486b505b20b0240ac07307920f4c1e78ea91d563a9c07b87b3102a116c1f683f7015635529f8c0eb005649cc153922ea7df04e40998e2701ce394a8cdc28523354fb61fb809aa7d7020404d45498e1215249d653e987620e5a9f3d273021d4f9616e82e30da14f8e1e383a2a7bf4f7c2a88eaea7c30fd41bd53df8a024f4a9eec083019602aa9edc0df021d4f6616982c90da14f5e07091daa7ab06f47b553d3826e04f49e953cf8f421f3c9e753d39c4e4ec472953d183860c229e7c3fb06f6004404d5245809649129e6c017003e01ea15bc015003a01ea153c2b7054e1b429e5c3b108521192915c7a124554f26023925ca78f0db41c753c58e061c041d353c3854e06029e0c1c30bcd4efe1b58f8907464ef633785a2a7770acc87a53b981de04b29dbc2b309c14ed604380890c41135626a93b0a51306c4944525d806a49729d9c035077a49729d8c11523754ebe0658f5e887b10f4222862090330ebc1b4839706f61f3c40c53ad8ce61dda9d5c34111294ea636a874ea74f15248cb444f868a07243b1440586661012122c449089e188211dc23b048a18820f9c0dd053203da0f5c1eb0bea07ca916c3cf24594e962be82c6a747053c02487950f361efc3e5816b04b2061a9d0c049076a163c3cd87cb03154e7e07a906709f14e7626e80eb021d4e6e22683a2a73306740a7816ca72f070c0dd8584a72b113486f5393891e140c37184ba9037206c80d8003072d4e461e1844d22414e3e3968308a71b00e41dc901a99cf0d84673538b842a086c06880aaa71313246305387996a0d94668538581163f429c0c61927014e0e0d382f8a6e74dcc66853818436482c10c537f85fe4c6a9bec6cb0d720ddc25d537b8b1e2d329b7c5ab17254dae9b58d0b076e347a843d36f210e326a9bcc6970bc14dde065808301814dd60408098a417158c2b4920aa6e730e414c8c86a6e31044055536f8352068c640536d8072) (ReplayFast.packedGroup 6 0x61417982e8a0ff072c12e907f061951461449450a99719b438385a2a99319cca4f54c78e86213c42a8893207217fc18954c58246200aa61c79724d105161ca81451171530638393ad8a8e4eb2a28c1d528a152fe305861f0435527e1f0949ea97b21841bb8418a97700fc01d8212a97319d41ad8f0ea96f048c54a54b588b20f6443a43ef87de1a0a097c029025d2e3e3148625171d52ce23694b187c21082097c02d025d52be832812ea95b0cb479750818e1a4202a55c07500de09caa54c63710e9372e0df827286db0db41f54d899b9638fc0a08d889b9704f409c8dcaa85350a471c81411b0d529e0eb8287065a0ca28a0c32d228152960988e34a9470f7c28e500f8caa403aa50c5b10cfd527e2368458a93b19cc7fd549b86ae0cac8e3c6151ff5105e20384170c410d661ac91c6a51718949455499a716021410d48618c4a16e479288610cfd525e06880b0a92b1814309841aa927191c94b4f8b9f160ca2a48c6570cfd520e2e58e3d8e02168a6e4cdc9027238f2797c3551e5d3f6e0148fda9677017441b846496072ceca418b02a91f06d40cc548d9f02093412a81b928dd522e42e8880a91304540874425832e109259dc25f04b22cea8dfc70f237d521e1fb8a6ca90b16c45ee4bd784324f748ce4bcf97ae2ef42978bcea90709745624bd597722f542978bcca0570934815825485270a4ca19832aa90317a42c24f4fa26a17a47a7547da8da01e41e7947ca8ff3fa40cc547d82fa1612a3dcf3928f3185478754778dee19442d88593220e1c62a3ac62b03dd51ce32d8395028a1662a38cfe91e531614794858aa57b4af438b546f819a09f2a36c58b226a05f2455c34b0a7e22aaa35c34b0a721d9285dc3e10c7a42ec9d78420a8d30d2c29c8766a22342542448531222222eaa33c085015d51967ea8877110150562949414a8c716e431290790fae218c79281ef07ee1a1a8d7c5b90dae189494092ed04ae22fc8d78214a8c3070c1e485eaa137199434e909b210144e60ea9138a8bf0a140b781daa8bb044c087545b83ba3e32a2cc25d2501180e3318259038e180aa2bc5b91789076e0ed819302bd515631686db0ae12f1632b8bc4a8a706540af516787ba14848b39144a8a305bc0af447788fa11da3c8c539024614843c8460387be180c8bc544f8c7e075c10a544da86649b2a25c5b9289341449765447838617aa940c6530c4a4bb42dc9280a88b0964a21c1c721815106338923f032e16a48195421915217eca10543f83ae3ce2a1ec1d30c7e1882a1dc53902461d9c3b285fb0bf21aa440154399e2648fca1bc3c90745409e12e9026a86b0a341945433804e00ac0934ef187ba148477852bfa57e19faa18c02703aa4e2aa17d1f125d950b60e3825b1e764f7e86091278fb222d2241d1271f7112062408482912b490481a8894a5430a0495051e5833a47922ecc6e10bb148262b29208a743068c9d0481b8096206a0a2c5370289433e3a490cea1a7014c86948798c5221e2954c62727bd2f163138bc48e633f9c3984e278dea389a8c2c0df23094a5632f92a8a4231bbc94a45f78bee4842a08c3b328214f261e093c880470f2c011519b8ac6466a9dfc3c3277d06260d18188a3bb069c8ee52478386491a87dc6f721f55076068941c85af06f416b5409837a50229fbc3cb27ed1bae19786eaa45f06f491742d981fe0b629e1c1bb27854f6e08893daa45b06f491653a78e124e9a8f6c19d23d93c963128f24a703181c9c0520585fe481245cc65b1171477e38791dea3d706e48f551338dc244ca57ac62715e9225e37d8896911f1bec447423d836608f2434c1bf10d128763338a1ca827032ca0953af81064eba9adc0cb26b549463839250a2b71bbc8ad5121878644827c8c3c31f213e0601f8f80a8570974a115429827204f46e2542784ba424c921542586ae3ce29fcc28b27f10a7636c829ca8470d0483f93aaa33f09a48cf51758a6e45d2a10cf550619507e29a8518a41f17b42fa920ea08706fc821541d8372080c13e541b838217aaa0cc3bd0f25505e06980b08b131bb42c454158c8e1d7216bc3cf05ad12ce25084b30da1504e04192170cee0302973c4c528224b9c27c5411898a10a41cb518982fa46240bf540f8dc21612221c0cf0886437aa06c60b08b1502e28284eaa81315fc0c054078c7e1a72005c03910261e5c005837a9cef034473b5405819a440a914c0f503ce48a2a01c29901f110460698411244d500688c85e0a7ff181430a821480470104069840f00f6008c1c753fd8126024431053fb81260faa051c0a300614fe61448030a7ef10342c0838ea7eb19a41f0863d0c410ffe31983dd0a420ffa8a8c74922a14fce17a90a9220243ea9f8c28905163fca9f7c0cd16714fa61ed83fea7bf097c89893d39f8e1a0a5e2c25d0cfd2e9e2b385650d961afc27483c5878a0e925d0cba7174214dc5e24ba78a7a14cc5d3539f8cae08ca986c6730cea19b458d52838ac2194443b521f8b9648fa809c64126191bae7c686eb1f1718343ae4dfd9bfa106a756c0b51b713aa60b8815e9d1b18949414e77810a3d7a729c63d03821a6480e841a9c4f1b549724dfd8c963d7c20c4d558cca16821bfc1691ced0de6983810282133e2c9ce86d0815b138c087405b815a404c71381091d52012c06f8dfd01b2016c92e410986f2)) (q (ReplayFast.packedGroup 6 0x4bfc3aa55f38cbe14d43b055d587be5752828c6f520a2558aaf8c8b110c62f12af7c67308a557b6329853f0dfa1d82af5c3c7074d57a612e900eabcf1c0c39d55e586ee12d2af1c6a90e3157867e3952aabbf0d2caeec5411eb5576e376838d083244d423b55d988f61062aebc2f50db21c62aeac65f2221574e37e9010aba31c1439d55cf8a6241caae6c6f50ec1572e0ae82ec8257123c09555c9a3e24252ae3c34b14b541660ce90589cef081c73b55c58092406aae1c3cd008201340669042ab830cc4ad255bf81a209f2adec63d08f61a72addc3e108de106aadcc68d27694b9e1d992e6ab6f22bc3a755b58caa3f227b8c1dd1ee156ce2999072a2ab07748aa4fad891214bc7d652939e7a0e3494954df81e612f2908c63b0a564b6c8648f3d071a484434a81730926537aad8d06326e956be2979072ab5b036c92e55ab87ba21d2ad4cfb52512168aabcc5f50e9d50ee1a8943aaaa71b34aa9500d8e9240321bec3bb06f9536e32194da85270784149545986925162a9bc5432af11bbe2b186ee8b331bec2cc54538c7a54da8ccc74523312e3e3138b8ea7870a3ca2951a98c6246a2923c3d5248d056e0ad93c2ab4f3dac03d804d08a9441636b9104a74700dc9d155a58c923c52ad1c5c921914a1e94390faaa671c1ca9955a188be1082acdc0772b352d5e2d885ad16ad567e3209528ab3b17242c3559b80de1212a8fc5432a3d56660e5830ca01f18a4807559784d2501a840c5a9210156561b5838ea5bb1bb496e55938cd2115aac8c45f21c5563e329867c95c318a457052d38c6618b4531529f8d3a106c2d492d2a2531bb4864838d0b5244a425a478f8cd21e3a946d181253e4a32ac0c6f1096a12e41c49580ab1b12e425e850b071d562e3098422ab131d0c33081cb10e9561e3a181c90c5621d2ac2cf2525c20ddc27a84b4a5c31b5c970558390b617faac0c10100f550ee86b8f37287517e62fc851caaff13b43868f90aafb3e4425d557b8b6222e2abcc48f2aef140497b55758cbe14d43b445d183a6093a0fac1f5040a18821cec5d10e1a19941ce85a0a317150c8c543858c860f8c1c28030a5e3075c9785573816a15046ea4385870a106a8c9c0b5232555c69078482aadf199438685c90b4155b6316911caad7189c3aa5569837e3e0a8ebd1d7115d44ae1ed867d225610caab3c1d325194b162dc92c51e491f963f2829ea9530f6ca5455658b621642ab1c6f5202155867a99094a98f194c84a412da7fa04b23f5c7eb0541447e29f911e913b02cc12a47fd9eaa217a2fec1230e862274a6387fd0bfa1472aafc66307b621daaaec6150431556e3308e26aab318fc10b55578c7e08622ccc6590b3142ae0e48635215552063128874a8fb05f4a3e9480aaab0d3444a55538d72158c7c082bea4370a3c90d47fb868a1feaaa8c44f0fa13c4617a86f51e210aae15586d0aa9f5464791554d8dea551aaa5c03f007a0b12aa4c1e50c41551e1a49522aa8b38a409c8db8a37309648dc55438cd211bc34e46b38e7e1aca7dbc62b1f6d5506298914b1111548e3308fb8a58311bca9194b0a3ab194c31384829127511412c91d48bff1ff42ff46b38bee1acc44990390bff22f496045f78bfe17da8f0c6f50cc20d248f08fb8a01b19ac806543d8cd650f2a9fc1b304e554f63a386752019509e17a9426aa3b5474195553b863a188285dc46f217554e61a1830ca96318f423794b0aa6f11bc1f0841eaa6b0f7c09183430a6e200aa57d3fd295d454e198915290cb0bd443255338cda16828ccc64923e64662a98c25d29214af632885b10dee4af2a97c3411106220479a87db200954b637386410b1554ae12e952aa8570bd4a15552b8cae1a0aa94c041007e162aa93c70909d154960ab8216a51718d48988259038e4a2c45851a18ac246827a5c6390d3a3d2c2c247ed8fda22d2a91d3af08ad54860899022aa3f11b42ae551d83ae0cf2a8dd181154154662ff86af0619545e2d486e49d67048c54b46e58e0a1b9417f873a8f9f1f3c417432786560c9c143833c9d3f3acc74f437d8ada0df2a8ac6e128d949fe35d927eaa27418c94c55118e021682a87c6bd0d861ceaa86c05100a6169aa85c61f042d53eea7d894ea00b097432b94e702664012924c15524925062a50c651294154263848545232d1bbe3779150aa0f047c8e45505868e45e2759c3611d65417682e8464aa0752e4516550182ae0662a7fc6510b621bdc2c954fd86ae4502a7dc6450b0d53e6418881306f953de2d886f70e3153d63218586a9e7047ca4d54f1868e509aa4dc28d293553be2d88bc4a8f70d5ca3d542583ae5092a76c197290553ae45c948b0cfd53a632a867e83b70a3c0ed53e988c24fa2a73c34103960c42a72c63120f21f5ca7081ef06ee025c20c509b8e1e426aa71c86f11715386318856ea9bf0f8c20d54dd8ac2196c43a54db805e0e14a3652bda57a3f522d2c70f0b49180628d86010621536632a917ca9af021409654d5832e0ba2a69c70f032e0bb23ecc5b90fb1534691f94611e25533e16782508d571aac14f486780ee01d42f547d98c5615c443388170fb222140f685fb0cfd4a2e3eb81ee90cb18ac0b485b9251615c43558864a2fb118433e45fd8bfa224a118c7df10c608c433f9033830a45f2450c6510b72189487d9477114206144319032a99b) (q (ReplayFast.packedGroup 6 0x1ccc38986cb0d72490c27f88470fea0be40cd9324978f15942b3961a977f15942b181630bc216a4557860f0c2e1b2c35c825703823efcb39807307a60f241e783d504fa115c8f984b5175f1b2c2b185650a3e153c2848bbd17ba2f845d78f0d178e189ca754bbd977a2fac5da86db2b692ef631286510cfe22144418faf0f1645145df88b917a12c162b2967682c72abc2b2967d17be521499193850a4e095c55796752cfa2ef45ef86cb0aca1ae40b18aff257a2c120b1d67d2cea09d410f8565155e56dc5de8bdf290a33946938c9b034e05a40b1967b17d20be432892cb0fde1fdc44287c510923ebc0c384ff07661652b3dc56504ae2aa455786b9177a2f7c36592bd8ca257944304bdf8ac62a825ded67d2cea2abc30786170ac613d42ad85512cfe59ec22c8ae917be2ebc68f8d2d085a30aa574c60f0c2e11642b294851a3e34b4615842d176a2ba45de86d7257959fe2b2967f290a4c8ab3fcbdf264559f63c19384acf759c413a56799eda4722b3bcbdf290b16e42d58be897bf158c2b2948517bd59d68f99385a70a1e22b39c0cd04f659c635f86cd048208fc174566f81be4332b36c5630ad20804b35c1b902fd56de2b18569270a1e248f9817f03721594b319322a70b1afc35c9384a9c31384861930327b94e16286873aa54b18b436d9455102e56da93ecc950ada341a8b3c3cd09713e1e60095b118e1334e00680f4997704fc09a8c2b18fe206607393848b2f334c1b28cba831f183c30c818f049d11763a48ab314320a14378891f12463cbc1aa832f1f0e0ba455a8185032e064c31a93a9155222c4454907910de400ca7f8aaf0cd6117436891b106ea2a5c545900d0c7a57f4536445d95662aa437b86d5030a039c08f8a19050a1bc448f89230ac6185c7e88f811542599404582c329c2164c2cb8a9727b6196c1c884c114fa206422e852d22cd193e1aa91410de24724146891f12461c1417f927d240a039c0cb818f0c9e158c3078fd11f02022c16190c327b6140c39d86970bca01cc13e464f86aa48140c991c924fa039c17f8f2f065e2ad48a08a190de2047c146891f12464bcc2438375152e4a94536864f1f020b0c080848f021d4a9631a852107ba4a9428d464f832e2aa40c2835522822864797832f156a18d40ee87490c861884806864f155e097cb35867f25d6221434f8faf0b2559ae2d485ab21922a82b26c5632c9959a61e9963eaccf123c28090f78dd243dab32cab3154216b4554566395522acc2d88aaeac9b123c3768f4cab9b0e447e1504587a24112a8ed64d1175503e31a93a8864b5474192540d8c0a5032974c6450b96503a900c25904be25527fec48f1ff9475e8eb875495bb12249004ad58c661b542d892fd21a92b4656a95cd15a12b5656a852d0a7214cc56f8ad30efe1dec3be8ad915ba2b6c31386d52a6e123c2808a532a4e16c432886f707224ba42c855cd8a6e2b522efc5dd0bbe01ea989c6d5262540863348053009a0f84810529587b64a52a88c65f2b994f5633687072a190d7e31386d506be4ea26b1c671032e58e48cc45cf8b9e54426afc03f27a9354e6a98d63059e357a353c1c70c6a0d24330873f0a420f7443f88b1115221d478b86a72a4540de0e39036a86319140b8943089e7013c02984f2acc311b420c52978c964a5a269c05309a5597e1f0840f06d6115ab2ec6490eb922760c2889cacb7044c8dd56598d52147211ac3e108da115a117c2350bf608bab15c16f2c55595e0e59534acab0d3cb29c6610ff1594629090d4ac9f0c64175564d9fbe507ab25c1331ba9528e24494a2ac933fbc7e98896ac8f1a7c7dc47698dfa14fc3b456458d4a1d3a7d5c6ff1f55590e37d8768ac83065490154818abe5202a32c62b28c93de62af862d1ef242a27acc1231eba3d62b1fc5650ac6179a906c3450ff31fe4b1f86a5241958fe7dc869f0ff158f6313874eac770d141cd56398b4e168c1b89436ac6f06f40bf52d58dd24b52b1ac387097917e678b9003091214c42fc90949f57196c7d551718eb245c433f541f87be507ab19c6ed20c94a36431928cac630214018514ba2961462b17c3510a821da2ab8c6b10d521a8ca10c345241f483cab894210e9d58b6378803f007a0b0ab15c1732c533e042d395f90b4540ce32b86270eaa22c43ef825b10fa40cc7e44f6383ae0cb47b1505980924162301c3470c05589e2d688b8ac4b1224091851cac471514a5c5621910e40d4854561f8a8e52e2961c6f9072a196c961561d915242a28bec65522f9586e1e483a4ac3319742c8519f8c7e467a985c6f72615585e30f841aaa7f033411f953eac2b48fc529542f8dea50bab09c3910b5a223ab08c345090550bea1792e0a58716b4961435f8ca61bd445888af1152218c42d8f170cfe1c641af92eca2fb16e48be518d8dea0d148c690a8ac1f1bd4ab191f125c1583637e8a86ac171f843b356098252489c0eb821887371d9c3b285fb0735581e1ab8548ac0b22fc8d251e58f961f0c8f24f5b8a6a3d6ab01c7c10fe558063298766abff16ac45c41458dfe0512af0d5e121a957f6299903ca9ab5344a6a54e3a9c62142afdd4e7206a4ea2a66c8af10b622c443786f70da61af435a8593299a1c62afcc3c9037a17aaa6ac6bd0d6a53522ccc04b00921662afbc63d20194c4e37b86270b624c4aafac62729fe) (ReplayFast.packedGroup 6 0x2ba422e93231e1a4e1c965833923922f7417692cf067a058c34a86cb0ac6159c35c807900e201d411a8025014a020c0878c470a9e5632623c6bf0c1e185c36585650ace11641d2850109d108d614b86bf0d9a2f7417692cf0076416c30785650ad2159c01880c10156043440a82350a962e846238ce10532325a965c03b20b61afc36685690ace1ae498c8085058600c419c80e72c9d4af650c845d18ce11749c38a97148e0cb40918a5a98cf319c1b28c68a54b1bdc9f950378fbe40da8ebc13918252286630813118fd193e8d48817115e3cea22ecae902c6414c4678f0d15d2058c22e864f065a4b3c5238697265d193e0b1845d1e1a228222ec33b119e3c3482d8ae902c61afc36686b908ba0cf4161864f06320ba4893c1b31fcd193e06f90832956186436685630ace0cac3279127219a47a47cb8079038252c46068d2b071e342c1fd8a6ca24f185c0689497275e394c885cc7f212704cc615464f81be129c258936d0c9e1494a4b464f8aca15a411e90830cf243348f48f97033607042138cb11a4e012488584731a3d11768e486bf067a193c22e50538d2e33d2824ccb3190a07a45fe4f15834e06ac6414f0d82c22ba42b18ab5254a2a825f4c3d509752f4635f86b90d2a1cea5dfc40f071d2ef636586b909792ed62b18569007e06e4824817e975f15942b384d9074d2e56640856d1949228635f86cd04d209bc1038fe711420ba223fc04108fd2df636586b90a3e12d223fc5630ace0f2c23f90b495d32ba42b185652cc92d7e36585630ace1ae481193570236045c25d84b916bb14941c74b078e6e12ea4f4c6bf0d9a158c4f48b05a0be0cfc581d09321512ba63c38162959f44c48939444919f1afc36685650ad20bac11e921491431864303821704d20d723e6c6190c0e085c134826f1fcd165632885938dfe164a0b2cd2b0c1e185c36585650ace1ae425a8d0b0a02142c2ad8551074e347c69684531a2a0fd42148b7c82c7158c2b2816302ca138639a85e082cb058c45082ff05e62abc2b28bdf0e6e1e0c0b285ab16ba2fac92188b1115e208c3f484e129e22cda270c2ff0aca16ac5ae86df0c4a0c0c17986cb0d72138425c80f3053e0a04b3c8a5289c31e0c2b28beb05fe2d7430786170d96158c2b3851f0ab2153c2928b9509c241dc1bb838f27d20f0c2298bb489c3147c17980f309c2475c8e4828114a5059635c8bdf0e6e1e0c31282ff0d9615940b28b5d17d61b7c921881f19ea22c45e29079166e15bc1bb84bb09c247248294165a6fe326c01b8bdf0e6e349c3c1862505fe1864303865102ca2b3c96590270cfa19fc1de825704c2233c3e68651248622c443785910b2a01245744acf8f061afc36586b9110a207c40b8faf16be164436f86ff0ade2f441bb9393096a153c96784ec82cb194435c86bf17be1cdc3c1862505fe183c30b86cb0aca0e440b2867f110a205c40f8b5f0dbe15bc1bb84b50a3e15642a784e908a62ef240fc8830f16221440b86cb0d721b6c8a2856f0a3e57920b2d37f19362f7c39b878305fe1864303825704ba097c46781650f9b2b3c40f8b1082cb00dc0b287cc919f4dfc17f86190c0e2c1c5a0881f842a233c10b47cd8dbe098412e8d270766012c32886250d961ae492188b120f221bc431856f0cfa2ba41bb83690b2612d40c3854f0f9a34b440f941095ff032c03d4ae98dfe3e52467c60f0d961ae419c94e1239122862b18aa115661b5c557878923e62c140b182f30c1e186430385650a4e3c544679025199e097c5818aff11420d5419a48cf8c0e149c78a91f30c2e1b2c2b185670d720acc25c958d09ea156c2a88421275e2ba20c7c1691935058e0b18573177e15942b185e10e264c5c5578733031e15644678cc919860ef427f8845175e17940cd81bd036e320c64e80372b892ebe2a785590f0616a430786170792114c5d748cf8ab2416c2b1856917d209841b2938719ba336c46783bd266e58dc0de82b9041a407461b8bfd2696499a5f4c559052e4cdc1308365119d2f760db8fe6919f321466e8cdb006e0ef427f88452036012c02488cf19ae327c0db8f6a831f058c0c785650ac61e0c2f045738ac6159403980710bc9063e0b18bbf0ae62ad42b285630bc21ccc36586b9031e12d25d3c6db0f971944975418f8ac62bd42b496370aca178439987130b52416c55786bf0c2e1b2c36686070ace1ae402083cf071e12e42f2819b036e0bb406f8fd10f962c0c0c78083017e4f6c2108553174d1f2e6648cb3190632740a78bdd09fe211c3e587f5030e0be4a988fc724852f762b283bd0766330c65f846d1f2115ce2b2856302c617843998bbf20b62abc35f86cb0c321b3430385690ace1ae45ee857317d227f412e8f0d16812fa65578163177e2f742b985650ac6058c2f08733177e416c55786bf0d96186436686070ad2159c35c825d17d2279c5988f0d897212d41e785e5037a06dc0c7821705da020c06f803097d3189c2d486cb0d722fa25eec5650ac6178439985a90d961ae45ee8beb0c4a2fa636d84b506ee15bc40b88af215115ce65985650ac6178439981e70e2616a436586b90ca22fa45f086250cfe221425a88171f5e0ddc2b785730d3e1b7c0d3859305f2580c8f64be98ca232cc2b285630bc21ccc66485a90c4e19fc44288831f5e1e2cb1e869f0b220ecc2b285630bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b142b286b918aa0bc406d81070982311c65e819f19563424221807317be434c3ca8c1f1a0208a41c9818c8887110c09c8c1e97bf1afc36686c50aca1ae403980cf21a62f843ca444382621e5463884431a064e545ef4cab898215942b384c709963414af58d00988f04e460f80cd0482440c0988c7097db01245f5c1a30f292fa62b185650e6a4de2582c04917d10f461e881a100922c145f4cc8b26da053c87c43d18ac615941d68b071a164dac2ad83d097c3340c5efc3b11a012df62d68d0a96830eb41e883b5167f2ebc68042c18d9a1ae4b3682c124152cde38985630aca4de2598c08301512c1e0e086970bc91ea695b931b0f5230f2582d66d19d12ba66738cd095c706dcb3449ff8b5a16ac55549e9826204cc60849b58cfe25767e3963c90af00f42b485670116038401846958d9a158c2b486b92c5a0afc16091eb2cdd11e623c8d0c8bbf109c7c845dd8bba0f041df8d168bbb215c6934597876a0ecc693440b8ac6159c20544799a3e163c65543d187760f0468243379a0215b46464301a1ea0ad62929346846b0adc7af418f87aa0704b1f41658ac615a4b35416398020fe4681402380461e140b14023846a0bcc2b283d117d6008c5f6856317c243ec451880d02c60ad44ff818f15d2183c3038567060211e49ab83370d3a56f42ac838f02c911e601d82f30c1e181c17d82fd09021a7412b8e7706ce04d463f430195c60ad6011818f046a158c2b29379038615942b185e707aa01cc3de934d0d96186430386b9097612d42f882b50a4a08540584023846a1cd411a82ff06060c040c78ae902c6183c36585630c0e1ae423c8cf5066e1a740118b0688f308d417f83030602063c57481630c1e181c67a93bb066e009434e847901a64f3223cc07308f202aa1e8c18f046a2ba40b1859712ba0bfc2ee85df07a21a5419b8cf487a30f2c1e88b7d1a564dc401290f48bbf0bfc180811702c6183c36585630c0e1ae458285df0d3a008c39b84b48bbf00ec179825701a227a485a45dd846a058c574818f0b2e257417f8301022e00ec36585630ace1ae42ee8739160a12d4011838f0d2a034419b85df1ed6013481089b519da33ac2158c1c960b045c87a8025279a4dc4068869492bb158c2b2895d03864d342f387bd0be20ad403983d526f21b2c30c86070d72085425a85250161257630786cb0c0e1ae44ae8b05037e1a742ad8559096925764ae8b058be233d24aec60f0ac6159c03c81bf2b7a0e3a2cbc18f046a058c30785630ace165c4ae87bd15c62cc41c78b05037e56f2598c60f0c0e0f2c34e82070712525a582c2350b2e25743de818f00760bcc0b186bf0c1e1b2c36685630ace1ae41c793032b7a046c12b80d120862c1482347bd8ac615940e187bc92bb165c0c7823502c61b2c2b185670d720c0417f830300461a5419b8ae3079e1ce43e6d303071d1a56307860723f50cde06882071cee1a5419b45978b2e2b8c0c7823502c61f3406882071cee372c8e4833a8f9b183c36586070d721a742ad84ba8b2f08d42cb873926c11a568e48dca8b2f08d40e187cc831f08d42b2818f0d2a257417d8597056a2cc416b87cc966308d40c7869512ba165c1588ae395d233d23e6c6cb0ac6159435c8be90bcd165e11a818f0d2a257417d8ae90ac615942cb87cd0be233d42f39669079e2b8a588cbff19d20fdc6764ae38c2e181c20f85630aca321c5ff8ce919da0fdc57181e926f232d23e6c597031e1a544ae86cd0d7242423dec3cf0bcd165e11a818f0d2a257417d86cb0c32158c30385650d72086c159859702c61864303821704d2063c34a895d046a1f340f3829715d2326c658908723da053c3de87c5030e2c44168834719fd2c4635f86cd06ba0bc24aec23515d21864303931b269a422c19b8cf48d2b063c11a82ff0c0e18649bf908b046a0bfc57483370e6a33d20c7c23502c62ba45ef818f0f0e01cc30c85630c0e159499d93c1181a1a5450c827122c51a560388fe719620bcc2b1856903ce05fc64d81e9199e03346158ab51542199c1168b02831f2f7c11a82f315d2158c2b28c4703ce372c0c7895d04b21a54598495d8ac615942b48ccf17f6070c5ee96370bce0f241e78033193a320c1d683d3197e32f4024819d19860da43ca83f721d51a563188b41166e1a5459f418f846a079c6e58ae902c6158c9bf82ff060632ec4ad895d16622c442ef818e997708d457482590e6a333a623c23502c618643038c47007e01a44a0821b042e0cb43c39022988f286411a82f315d218642b186070aca311c17f832d0436058455a8aa115522acc9439454988f08d462382d115d2058c9c0831911424d3418189230bbd311e11a8ae902c61afc30c86cd0c0e417c8a0931b042e1f340df82f1022601ec81185dd197633fa5efc23502c618643038f2f17be2864134832d2636085a5efc1e71e5e08d41798565067a0bfc5ef8631156a2aa45598695a752440487d45978d2a179a22ec17f0562086211acf0d08ba4e1c30c8607046a085c19d8a1920920d842cb831906aa319c09985630aca2ad45508aa90cce42a432e9037116108d622e8f0d270e4b2c6338235257a079c19d93af239204cc3338259183108d6786845d270e4b2c574932302c61afc3668297067247245ee82ed259e08d436586b90f0e58fc34ac3cf17d108d614b86bf0d9a) (ReplayFast.packedGroup 6 0x2fd262bcc01267e30ac6138c15182230841e087a783521e9a62ac67b183210ac65f4c47809601246534c3d9a3e0fe46064c1f87f24a62600c03700662fda5f5c19b1fce421a5f4c5650ad21e548438ae9047a4e1a5f0c035006e30c25efcd27271234525c9c5630aca2e445c985b917112efe63b8c7f0e2a31a25bec7350f792d761a28a52968312c41604b3f882a4f7257fc04d0082185c2b186070ace0f34251811b071e2bfc2104b3785724cda598c5630ace0f3c5ae4b0788823e4242bc3c316b920fe68f842b1a291a662b185650d311f362b28f608f830ecc3cb46998d323efa3dcc6cb0ac6159c35c9167071d1ede2908a708f4f13247ca44e18cb24b9226ac5630ace0f2c5df44cb9a5234442658c5c898f317c26a84c5098e315a26acd0f0996316a172c5630ace021420a916f05c9104602780e7082111362b18565160d058e39985e080271b2c2b185670d720f3c3e64007800e307c00981411a11004e0098c71000e307c27084d502723152009c4e10aa21132003c4e1000e154468440078026341c0268007187a215c63885130c0e185c3d3841b27ba058c53047a9878e2eba3d3c55b09c34d24009c4e118e2153c0098d0889c3153c226c1371a110f4635f86cb009e014c2774393809a461a0f9c2170679063606f8fd0820f158c2b293668043013442b4013800e30f401e813d0282315460f804f1031001e003810719aa03cc0d581a7197a0b046454007800e315406d8021020e33542b1801301ee0a5c14c93411915004e06d80471a0600d42b285670f5a1ecc3db901b075a0ec4680883f074d001e0108d03020e335407980350d9a159435c804f031a0e4c3f987b3000e307c02287950f7e0f4464582c3053207cc07b8c7101b2004c0b5816d082230040f48cbd147e0be459b8b7c882315a42b3803b2c610f460108d03006a06340838007183e01143ca87a107261ecc02780f30c1e18642b186070ad2159c01f82c1197a0f4414b80f701b2003406e803118e20214600809903ce58dc7c08d0b0d3a3294127867b045228aa1e8c10701e60b0465e8045006a158c2b482c7266e060c6528d0b03ce4cca003c0211a060e4c3d9818d009e00d42b18569000e322c01f881918e2037407b8297058e4cdc0c18ce9194a342c0f3820d17da30043d09374800f0e4c3d983d1197a0084681818d009e041c66a8035053207cc07b8c71000e004c40c879500761efc60081e902d50f460838cd501e60b0464581f318e259c4a02423f836608fc7f343938042340c0c6810719aa00d435f860f0c0e1ae480d804b009201146808ca5183e0e4c03c83c707923f9c6828d0b0e7608fc38a8cbd0d3a19ec5554393806a0084681818d2036011460f804b1a0200143d2881d0aca159c1d2842708d211941f6839301324f746004393808a307c0248ca503ce097ca9f8cbc831b0eb41de83b1167e3412010c10701e61b3435c802105860b0465e836519a900860838cd500420d9465e4021872631c406e810719aa008407b87b30f8203cc1608c8b07a2063460f43d18aca15a41b08cf70d3608f41208275194a079c8f6418d872604cc6384021872631c40838cd5031a03cc01a86bf0d961b3436285630aca15a42b386b90532322c674803f03024cdc0108183058e083403c8d0b03ce3294600804926ea1e8c3cb9245168234049a190d08727041c66a80350aca15a41b0836519d233dc65e869b2cda39dc11e8c8b1802329414c814f07a2087c13a81e70f4e41620c6c5630aca066c0d781ab1a1632f434c83d30bc9041e07986b90d9612f42268cbd0726063408387af0f421864303841118021ee404c922b001a0a5c3d4821719d21d6c19e444d872611346008e7719d1113608387a1089a026400684e0960b090488144e1a4b6041a226c18d03ce06fc06a869b04f90e4e63881070f5e49520c6c035089a329402484e1197a067c1b18cf7031a087c1148c1f26ee2c142268ca509c232f40cf8049072600d460087b91f0d2c162708cbd089a329401a8049020e067c1b18cf7031a08a460f804d043e1ebc2b485672206022c0338031100b036407a418d9a0606341c986170c0e20140f387b919d230049d78c1f026631c4a33831908361f1e3ad833a8f73158c2b481e703d2481c64544e189c2307c09f8cf7188e0b4462a44e189c2113465281070f720e4c3d787a1180248a4645819d019a06fc139821f160913865988ce887270eb41c94107820e113616a82cf18aa04ec67b444383861ce4b3443938ac6159468183bd26d6341439c93c0831b158c2b286790cf613846854107994a012401a810705a206341c98d0b16822faa1c9cd0919ee1afc3078ca50c2e1b2c30c85630aca1cd47b093c126f2340c1e483d5197a0934680845309d2341411384c508522c620c6c2d119ee1f1c01a818d0726110c685844d029e322c3dcd31b056233a2226d2750316061c60f858f043e031c2268d00888706341688cf70226013c02487c703861ee4645814f24ea061c60f821f0182110c15b47b9838600fc03d8443875a1e521c9c19f034632f45f48d0a831b044c02785630aca01cc0c6819d033e068c6458cbd1a162ed487e418d80e60b4467b80490f8e158c2b287951682342c9e0937f0e72322c682814f077a49d468180cf183d041e65280490f8e1ee401a86bf0d9a)) (q (ReplayFast.packedGroup 6 0x55464e8c1925321f343d1847f196606843e08141197e333421f8f908aeb0c4c36586b909721afc3668565009a2c1c23f82ed27b6154c274431380a21e9a0aac5630ace001c1e5838f02aa1f3423f8365193d055630c860f000e0f2c34c824f0b52158c2b3838f07da067c408929904521e8c5138a1d114e1f240c38133029e054c0aa813f06261ff42ba48118ac6159c00383cb071e1f3423f836518351f3623d93268b7f16fc06f800707961a643e68cc88f4f0f2c2b1856515c606dc23f8bd10bc916fe36586b9000e037c1e584b90ac6159c1c783ed0026301c40887a10b7e00cc69387a70b2e2fb4656481181364a640408c27004231da3d3c0df0026301c2df85971a4e343c02580330ac6159c00383cb071e0fb436586b9097201040288811184e033c010823f18ee332404081ad013631743d192cf0f4e5602408c13f027233ec16f8c5a8f4f066c92245bf800e15947c88b07087e0f4661381411a45041e30786190aca15a40da81991ede0b3c06a912281bf004c00386170ac6181c2b2856708420e3c1e780df07a2349c6908c0707f2299453181070b5629a43c38a6687a3037c00385630ace181c009861708420e3c1e183cf075a01e43dc83d109f2210442287a110222074450881d118a16fc01983f91a22012c80d81af0352337c95b8c948b7f158c2b48c03009616fc3d348c58ac615945328a630b5611aa450c0070ac6159c303861708420e3c1e783ad0aca34ac6068c3d14ca298c04f8523174e11aa1e8c0df000e158c2b386070026185c210838f07860f3c1d680790f7213041e893db17bd0f46303861708421afc35c83d1035e06a42db88a10e76337c1fc810714d1228695b9087191a132416a8c4c8b6f2fdc95b8bfc87a3181c30b842107a2158c2b485b7006630042dfc18105722ffa1e8c04b267e0f4496786e5122116de26086070c2e108480d884509fe0f44389932d0aba19e43bf8f49084e152a1e8cd1118060fe408340df800e158c2b386070026185c210838f07860f3c1d687b91a2e301468f8d0d0066012c07e80df1f2903f60d781a919b64adc64840df898213249ed8c5880271b2c35c84b90026001c26a860f0c2e037c01084112632014c1e8936308ae0fb407e8c2b17be20fc4d140fd80a610442ee80fd1142010c41b884908d6345c6868c59099213e2021c0430ac616fc2d685b7118e01722dfc0430ac615944ec88cb0b7e0172450c5630aca16e42d889d881fb014c2ee80fd106e212427f8d17184e343c215846481fb185c307805308ae014402185dd0c0e159407e869d266a017446288cd1196315423c40fd8ac615a48f58e77210e017401b8c8681bf03f400384d50026177462f92b711424b3c0818c7119161c4c06f8c6718fd037e00384d50bba037c652884309fe316c6498047006e06a43cb4ca5826227a462c93dd07da49a2633c56518ee318c62580370352011c7ca84c109923e2463948a198be0acc00988a118d6183c303800709aa1a7406881bf056604cc60e804d27ba0e247c148a18026319c4508c7e98cf004c06f88a18dca4cb20c6c04f0319037e00380410ad2159c450804f01be319a62fc0070026010435f85690ace1ae439d8ca518be322c996804f01be31fc633c0310106424a62fc00709aa183c36685630c0e15a435c86790d3a47ac15f80a9040e020ca4b83ed18be319c8494ca58d7e004c35c873b01fa001c9678103191631c601284d50082183c30c85630c0e15a434e8c71015247ac93d83892715322e99688a098e3009400f860f0c0e1a7493d80d104de01ea07ec00709aa004c02086cb0ac615a42b386b900ee01d4030806f071e560425c80fd07da43d49a880310106442c633c6bf0d721cec996867918be04cc6128c2718361c548274c5f98ee31d45df904e8027001c1e7801300ea31c498b40138ac6159c00383cf071e1594652801297e70ef4232904d09f1004e5f985630ace001c1e7838f07da13540098d0d18be070c0e080a399ae0d9465f40138ac6001c1e780130aca028c633963f0f0e1792633c0630386070498c8c6681472fcc00380a30025317e2b185652c7e17943898679209d028e08f85630ace001c1e7838f07da135402085650ad2322c655963f0bca1c4c33c8c5f009e037c051901c9957070c0e08ca799b60d946614c8b8766012c2b18567000e0f3c1c783ed0aca322c33c846b209e20c438988430bce0b5c27c819b098213243cb93db006e3132645c3b30096158c2b285e50bc2066c0de871309fe2114421901b24d204cc01b8c1497e7158c00383cf0aca322c87e8fbf17e532967c8951f1f11322e0038013079e158c2b3838f19164c6463b86170266309c065901d1ca6070c5f9cbf31991322e031932718e31e1cb1f4c5fa09e31d40988c5888ff0f3c2b1856521fa11fc3de47cd8f9a2fce1b28cdc8f4f30046068c0718be2fda05cc565000e0f2c99e8f890b2e4cfc26a8c01017230346038bf318061e9c5fb4c5f83523e5205cc00709aa30042b1856707960e3c1f680410c1e15a494c87a30f2e066c8438beb00a200c403d80d5017204e478a82cf18a1315e2b2800707964cf47c48597267e158c2b3838f07da1b2c35c84b909aa01042b492b71802315c02680cf004200c47c1807d033631722cbc5971a1e0f0468a4c5d8f2a1e8404d8bf30262) (q (ReplayFast.packedGroup 6 0x33458240b9a10e0b3c16a8cff02763182040cd270352324a009c007001e12c40098c45001a020405c8007001e102c2ee80dd18ee03541728c0681ab004c003800f08161774622800d010202e406e8c770082497c62d804f10320b44613813f19f5010e3ca87a127d5004e0068007001e102c2ee80810172004c17985630ace010c1f6838f096201dc06a80df1f2a13040838c2d237630bc09a82d11875041e05c82f301be1e643ca87af0e26183c303932d01f21a7414b8b5e81ab003c003840b0bba003404085670ac6010c1f684b1071e01dc03980b905ca4f74055802501aa00d406e8f9518e61304264810f18950356617805d8266303a021c00f000e102c2ee800d0026020402180b905e603540aa80df020e1e5402e87a1106e4fac16084b1187d0b0620584b1084e310c617846b085619ec60790e11869041e05c82f301be017441b810682ab001c20584b1082a310c61f842b27ba303a06ac00f000e102c2ee800d0026020405c80350f2a01743d087af106e03d408384151f2a1e6406a871308d619e42d88b92820f001c2058c0518064f2c2a78c0a81eb334c04d40df806a00dc01985b717e102e662382d5267d010e003840b0082158c05c80d508ca20c441b87b1108613fc02180df096230fc01a925500ba31cc022933f1032308206fc80f248a000c1cc85ad0a4a262a06ac4c1000e102c686804b0992316408991bb18ea03742588c42817313e44228bf310363432040c0070102003a009c007001e102c2b185650ace347c0098f9107863e24213838f09820fb45f94013800e003c2058013181a177468a804b00661e543d7800d09623e5462484c117be03d408980d9021d004e68a804b000e003c20585dd0962312401a80d4801b001c007840b0bba158c2b380b9001a004c6938c0d09621054624838f006a0f0c68a804b01ab3e543ca8bdf0f5e104492a8c7e8027001c00780b9001a102c2ee85630ace12c40098cdd17fa30dc20a8035071e0f0c66b804b1f2a1e5426487af18a249542088c688027001c007840b0962004c05c800d0bba037c06a40dd81ba497206ac00f000e12c406a40138d7e1ae439d860f0ac6181c2b2803517c2311416087150d3a004a06fc007001e02e400686bf0d721cec28f85630aca011406f871513c227c4292852713fe26644fc877f0c5e1b6c01183610e99037e6038b3f184d035600780070f2a01743d7884927923114603925505ca31da05cc0b9035a06bc0d48cb31682321205ccce50356069c6678b411935003601986bf0d721cec003800f081617742b28569001a349c67284b1017231241b0932305ea33fc07c823d0f665714658400d800e003c205800d19ba00cc2ee808119ae012c7ca84c50a9e3382006c007001e102c2ee800d01aa12c462240d58066001c2b185670e2a215c2588799009630fa006c0330d7e1ae439d8007001e102c2ee8081001a1c5405cc9110f3100360068d0e8103158c2b38856801b06bc01985630ad2012c92287950f461ebc07a80f92806003414b8c9327360262009c9ed13fe2772007c6cb0d72001c06f83cb0972158c2b3838f00821afc36685650ad2055408380b908fa0c4c0078013047a06cc7c1807b02220baa009c303199d003e003804101be0f2c2b18567071e055406a80b90b7e004c2b283130d3200cc0408b070bbe003c21f90628103004c06f85630ace001c1e5838f02aa010405c83130d3200cc06a8597188e02043cb87a3001d02e60aa86cb0d72037c25c804f003e018482d8c57256e02e2007c1550ac6159c00380df07960e3c1f68013008215941898699001e026c7c4807d267a04347e840d58d961ae425c85630ad2066c8439335256e0604467804f01aa5602007c03301364a640078c2b182e4e84610408182aa158c2b3800701be0f2c1c783ed0d961ae425c8013008215a402680cf06261a64040819b210e56040c043138d7e1ae42ba410782aa158c2b3800701be0f2c1c783ed0d961ae425c801300821afc2b2847f062601340678b070b2e041c62380810d3215d685a873a8103008401987970f261e8c04d807d001e02049318c64820f05542b2800701be0c4c58385970d961ae41e584b9004211fc2b18567071e0fb40098041020e1a642ba804b11fa240448885ad1a2915d601985631e8e1e5c0f381e90f463e049f58c6286271b2c35c800701be0f2c25c815508fe16fc2b18567071e0fb400980410626177c0838699087e15d234ccc0d060711ec99641078d7e1ae439d8303020d177e2b1856707960e3c2b2804b008a23f44808c21185616ac7c8846f121110fe1e0843f185515d601985630f2e3d1c3d181e703d24a647c08c1488ff06b40d281ab19364adc672443f800e15942cb83c11f2210fc0a08d2c8627095c0aa85bf0ac6159c00380df07960e3c1f68013266a4d7c189803308fe32c460b83c12a2511fe00980df0ac6159c00383cb071e16fc0aa831300664d7c12b933507da11fc61583c117da3d1c3c987a104b21f1404d800f030d11fe0198565253208a43d1879f0f2e1eac2cb85df24310c4e30c860f04ae093c2b18565181a2fbc5fc8229144e28a42d5847b145505562df800701be0f2c009860f0c321a641898575049e05545fc8bef17f608a4333813302522fd20aad35f000e0f2c34c85630ace0e3c1f685650066) (ReplayFast.packedGroup 6 0x16dc034806700d601b44e689d10f830c4cb0747bd87ba1484888479d807a00ec020879d0f7a265a3cec5b7007e0104035806d0f3a1f044c683cd0b121bb43d3899d0b5217a43a689950daa194c40d851f13122b747f189872a6e260a40dc6f5007a010425b841109ea261c38b95c913111e7601e803b00821ef43ce44158ebe10523cec6d70abe16dc37a881109ea14043ce889911524b8438d899505e6423c3c2892f133a18c43aa8f3b0a3e17744af479d930e16dc39f8f171072262422e8489202e1d94816879d020a0cfc4c8827f237d204636b803d008212dc28f85271312267456e862d0eaa261c7f188b1091e260c43784bb2a6e150c35a89912c2613a2402c5ad247e273a3fed1c9051a40040cb870f097d1f364f185ad247e27ca3e4c9d10b7227323e0c03d007601043dec525096e1ee62ad84188f63149485145b78b6e247a3d3c03f00821bb431c858a8f431e3445991bc8f3f423c4ed47938b5216223a6c6230c5a189ca9489da8d33048c36a862f8c663bc22dbc5b70bbf153ca5c45b78b6e52e22eec03d00821bc4b1685bf8d9e12f22dbc03d0082154425b45978d6a1b0425e45758502447226ac3bb24bd1316370915889470cec1c9447f8ab612da232c9bd0a62273222ec9870a62262221fc55f10ee1f448604415882a10fa221d1010e3d10fe4db853b1349105620a85310a5e26ca20ac9c90a6a2682189c31300f614b4a5c88f30a72247a208c03d0082140425b440b8a7214cc4e443cd8dce567a1c9c6f1050a552a189c52d2972013c029830313ae14cc7fb89ca8607014c027852d1fee14fc29c89b885cb4a64215905c85af06dc1e4859d0bc90b061e19594833b0d2c1a18b1683131d143a4833882ff126c25686d082c7058c3748a5882c71b8c52b816302fe1bc451986f505ea1b4c9f990a914a622bc454885b1e2e1c64aa385a9247e28720b1ca5b0efe058c0bfc6ed14a1058e52a86f114660bd43898a5b0da615ac2dc86250dd229649d488b1115e218c42d8bc529ee2874529835b29a9041e0838efb08563bda083c431085a3bd207ac00706ee2ef2078c03b0ad2159c1c940a3800e0ddc9a4400da6fa001e006855b000d003e3d087af01e9001e0078007001a128c25587b90c2e181c21080a302c6041c68f8ccf01e206ac67241638c0e028c003800d094612ac3dc86170842058c0c4810701e305fc02583b101e10626007800d000e183c30c85650ad2066c99a8aff299e0662078c0f101ba56b463f841118c1041e083860f0c0e003c051869d265905fe003800d079a34549948baf01bd058e083860f0c0e003c051869d02ab4cb468f41078a1a0032051c00d000e028c39c87bc814700342b1856502c603c401a8007001a0f342b185650cf21ccc16b85e700c6066c0db81071f22311c05187b10f2e05541d88cdb280632420aac0f1191a500c66b40a3801e001c00684a309561ee41f6883102aa11ac1d880a282ab003c6534107801e001c00684a309561ee41f68427020e20c42338ca6820f003430b860f020e154422941078f62181c003800d094612ac3dc8617084203c4020860f2652116404188051fa103c6003800d0aca03c42808f8881e3001c00684ab187e03c40078c350c0e183c1b28c3716fa1cdc34e932d189103c60078007001a12ac61a80f11892110c1b28c3681e3001c00684ab09461ee40838c3708fa03c2083c00f000e00342558365186903c60078007001a12ac61a84d517e20f3402086190c0e159408d8f6f1866163c0788c0f009a411499081bb186207a450840f1800e003425583cd023601047b78c330b1e2fc4251800f186a1ee41f6860f0c32159405992990452093c3d189530f9201ec0c481bb029e30c2007c607000e003425184ab0f72185c007855b0841037e696813d18c1017692a91cd27d5003e0078e77000e003425580df185e01742b4856323d6001c00684ab01be30c426a8c43001e39dc5f084a30f720fb41e680410d961b340268083047e3f4461980f1009206745d78c3f0762530a06fc0d1000e003406f80832b8659c406040df801e39dc06885690ac647ac00384d5001a0f3402081072086037c0aa8133189615a42b191eb000e003425580d100820f34821800f1cee4d1426a8c750d9a1ae4161860f0c2e159408a8baf00f6115c0e081b318ca31cc63f842b26f50556003800d079a306c6098c25182a30440d38baf1842012c1d880dc81bf041406f4107809e02e605c80df93d2475a05ccc110266312a007c0d1000e00341e68041001e570c821804f18a604e460e4013876a406a007c007001a003c2b4856323d612ac9b980f90f5e1ec426a83cd0aca2ba411e8ced002616a48298fbe802733d4003800d09562f8425187b907da0efc5f68be924d24d72007c007001a12ac61c400d800e003c598801303360034003800f0c1e18642b186070aca15a405c81a901be105408382cf03320b540aa931b02fe47ac1588bd6820f158c2b4933523d6421a06fc0130172068c00680df002602e40d4800d033606b416082d5020d0b0630c85630c0e15a4641845d2635041e2b2856903320b3c0838155991204ec62641078ac615a40bf966d26fe467c99640df81be4cd4627813118ca04e409d8c1701aa328a06fc2d5266a0b54843966d194102e6009800d01724c6c1588cf481ab)))) (q (q (ReplayFast.packedGroup 6 0xf4020939320ee4294243851f081625344db879d8dfa551a205c8a920060f74205851483e307c43e6896b0dba0c4c4aa803d00821e744e0939308222aac28f91e08f3b0c4c0f889550cc21ec43ce47cd862607c44aa86610f3a1bc441b89c10f631ef44e841f18f4e07c43cfc31311ad07c63cf87f90f621e740f88937215222a478b87cd1262573c49947cd807a01049c9954d127907c63fc803d008207c43e68f3b11523c5caa386f50dfa277c9c989bc83e3071c330879d0e7e01a4033806b00da42a47bc88b120f207c41f88f2d11b907c685488b10fae1e740e386610e7e3de41ee863303e205a44b247f98f3e1e9c3fc874b09451fe618988d711f60d2433082872c5a0bcc3a4879d0c661b6c8508b030906096437e8939260e24c23cfc03d007e1e7c37887f9065a3d423fcc79f0082456c3ce863306261fe44a2897b0cc20d2436d84830dea42244bf47f98f3a18cc1899099116e235a3cfc7b10f3e19841a5879d0c661d3c24188a90dea1bf43fc878713851fe678b8841121d1ec636d86dd0f991e7e1a5879d0c660c4c4a186dd0f4e253c8548ff11152254478b879f1f72197c4a4894d2b9e54dc4a5479f862600f402086f50dfa255c9c9894a8f3b0c4c3ce879f0f62251c4af83490f4e263431686dd0626251c33090a9090622a437a86fd1e2e228442089868b9f19942e7479f8f3a00f401f8041132a25ac79e89db0c5a1fe43cf86f50dfa2aac9c989c08ff30c4c1a489548f3f1b7418989550cc2120a3cec79d062600fc02087f90f3e494c3d88947131a24bc1a486db0c5a0e4c19691f712e522de0e596528ff31e74189806700d6265449d827b007e3cf44ed86db0de21d3418989551ec642bc4be479d862600fc45b87f912aa265479e89db0db642ac4be82872c5a09641a4879c8ff31e9c18987f9050e58b417987b1128e263412c834916051fe63fc87b112e51fe631a81c92caa0c4c01d8041128e4264a2987f90cbe252245bc8b7118a1ec44af48c5862623143d88946918b1b743d387b1159e263245bc313007e25544ca896b038e3cf479d825927be276a450c7b1132d210e36a86dd12d91f363d389668c7318e43e6484190821becaa34841a34a14e42a089cf116e26923e6c03f008256723cfc63d0c7e24ba2e3c5990b8d1e761798b028c9f3c643b345b78ca619fa212c1dd06aa10922c1c0411d761d6c75344cd8ca63f52262c03f00821312189c4cd0b6e00f402088412726160c4e286fd062622ec3c5879f0b0616dc02084cd007a4e4c4e286fd062622fc43186e3007e278c3e685890b16194c2d486230c8a19fc12f893e862701ac034806700da0c4c26685b7205a1d844f98653213e27d22c1c8430082133401e93930b061b8c3ce86270c9e42b43a948438b061334020803d272618b43cf864f80d601a4033806d062616dc45888a910c63c5c816864f1086194cae9960112620cfc42bc1d32881210e00d9439099a427c035806900ce01b418985b713821bf43b2833f068a1ff44be464f8b6e24e44df908f2ba627aa2c1c4cd008200f49c9908900d601a4033806d062616dc01d864f0b0640b44df89690dfa3f34ae986dd0ec226a44f59453132241cc42145838082133401e93930c9e42242db803f117e22ec431878b1e7625a432c90a912ce16242c185a91faa25aa327c4cd211201ac034806700da0c4c2db909f243e48fc2d4864f11761e2c79d90a912cd193e42b864f12d6574c4b1485793b6574c4de4843899a16dc329865913a2427c4e74841899a201629390a48f9b01044f1858313e91e76266803f00821e742c1858b0c8a24ea3e0c0472b591e7e26685b7007a01049c990a50a3e1494293914513aa27144ce83dd2222194c3c389f488171d7c205853f136d161e31c85868f3b1e7c49b44cd908213342db890f0f9a1bc4369879d0f8218dc3a788a91e2e3d5440285b70dea51aa402c97712ca0d1495044cd8f9a1bc435e87c103ce133419e81dd002e005409383288f9b16dc48786f50f3a20dc3e688410daa2014290965115ba22bc42d88430e320bcc17a828d2c5a258a421c5b70daa1bd4034806700d601b41898842900b243c42086d50f82201489848438a4241cc793957112e921062668916900b1f343e085b7121e1bd40348067007a0104035806d116222bc454907910b63c5c38b871909ea0bcc25d86cf2c5a25948d48313139a558c3d389d08f9b010401f85a90b1220dc48787cd100a27323e6c041007e16a42c484cd0b6e243c3ce88410a6242143e64841808200fc2d48589121e26f42d6923f137d20de01e8041091e140425d47c1899a243c3ce85b70ebe1f0441b908f0f1120de37a893f0f931b54b2888a91e2e51aa3e0c03f00821f04376858b0c8a24ca3e0c4cd121e16dc499908f0f9227441af89d4899b133401e80410a4e12dc27a8785079a243c2db87c1139a274449995c1285e0d144bb47c1807a010429384b709ea01ac03683cd0f0a17acb33890f0f8223ea266c03d0082149c25b84f50dd212f4243806b00da0f343c285eb2cce16dc48786f50f3a019c01d81e70c6e09f441b83dd0f8223244ed89bd08ca194cab1825f222222fc45e886310763f5434184cd0b82170c1fc95ad1a711f062db86f50dae1f044e08531247e27ac2d692d120591f062db806900ce01ac03687c0906f) (ReplayFast.packedGroup 6 0xee1898587044a255423086550726256431980170dba019c036858307da1214034803d007600fc020806b1df635b47058e8507f60a643aa8ee11162218c1148308820f0c4c2c3822512aa118432a839312b218cc00b86dd00ce01b42c183ed090a0054062803b0032006c020806b03320e944a8810704560a6c2188d6d1d2a0fec13b429b8626161c112895508c219541c989590c66005c36e806700da160c1f68485002a031421a8db304ef1d542c792fc84570e4c18989590c661b7401d803f1ad63a041fd875515aa22c44ab88630453131433e856d129d08961128637038e08ac1ed87f9002e161c1c98313045211844fa873d1e7622c445a94dd101a27ac928833f0efa2aac17a920106cd08a60338587062601ac3d8827700da160c1f68485002a031400b803b053620440f482291a690a6e31b81c700ce161c189806b0f6209dc33183db00da160c1f68485002e0e4c01e803f198a37fc73c8cc105363c8ca54888311621a0c3a789f48457019c2c3831300d61ec413b866307b601b42c183ed090a005c020852d07fa206c1148225038e09646628eb9198252a4458822a844b1ec42c383931276089449f43fd8ff2005c2c3839308c227d436e8804845700fc033806d0b0e160c1f684851cf2005c01e8dff05363304662839300820ff41fd843f1e46220c3aa89f513c61e4c3404229807a00ec01f8d3b1aa2356414c822b0452354a40dc0670b0e0c4c03587b104ee198c1ed806d0b060fb42428015018a005c1c9803d007600fc0208ddb1a6a36bc6bd84351b7610dc1fe81e90536209c8a3893e900b15144e095af13a11ec640287b09023161c033806d0b060fb424280150626031401f8810900b019c03685870b060fb424280150626031401f8461044a2014408c0b51b5d20162c388050626019c01e806b04f609746ff4805802e161c189806700d60a64402827b04ba3a72402c8050b0e0e4c189806900ce01ac13d830904ba13144f187350ada3b12402c5870626019c020806b04f6097475c42258c52005c39e86dd044a1d3a21ac03b0082376c1fd8d34844b1184314866307b6019c03685870b060fb424287f9002a0c4c0628017003201ac45888a91056218c341867d0b52089421a8c230722557ca998221033236ca112c4610c5200f401f822b044a08a4aaf8ca919f2310464782cf053233623fcc1f1123d1f3612d94428b0707c42c1891e8f730d5c19c47a78c4e55522c1c7b10b061e9a3d8c587120d1e9e2c383930f4e0c4c033806b04f6005c03480150182151c3be830913ee0bd475081411b691e9e3be80170626161c33987a71556255417a942312fa151c7fd47a7802e1b741899243115e22d442d880d0f4e255c17a94f706ce254419f94c08f4f005c92188a91eaa4eaca78801705ea25fc208c70b261d005e2c3896b0626250c12e806700d609ec0f88971002a030400b841112c202d43ba8dbd0a6e2592208c0150626019c06081f112e219cc2a3949f12be10444b1839312de07c44b8877d12da25942999084882307c44b8858712d60c4c4a1825d0cae0e4c4b7877d082220dca9b896d1086147c376896916ae3f2200bc31312860d1c00a80670182161c4b5825d00d609ec0f8897100d2005c6dc80b512c215240878e290296151c75a479f867252ea2c3c58703e21dfc4b8458780d201ac3c383090efe161a31cc4890a35161e0f889fb0f3e279c31c87a70b0d1e7e1c981f113fa0bd4189895b0f3e42a44a088a90c7e3d549d589810f62095c1a38b028f6300ec01f90a68b0f00fc02085868ba71c2c1ab85d28f4f01ac03687a70bcd1e7e189803f03ce09640b490831ce91296189920104ba24921f8c28d05e1041e0838ddb1bba10a46ec43cd8de24a8a1c9c1f10ef6247a0f8c393100a07c21c9c7b1120e1e7c1c9945903e20f3447d439380d61ec403681f1079a17ac3cf8aab13be0d243dc89ef0726551cb0086fd138646b44d6853513a50e4e0f883cd13be0c4c033806b0f6209ec3cf803f117e1f5c1f8897f1fb224f4a22896d065e0e4a1f8c7b115561e7c12e81f1079a277c189806700d609ec31288bf11763cd43eb855f03964eacac4896d094a0e4c49e875907e207ba3dcc625069219848138fc51fdd160e12e879e87e70fe475c43f187b200ec020875b084623a41f983f10b051ec63c281f183e2245a252c31300ce01ac199827b2975117601f804129e910563258627007600fc0208213297e095c211841f0a3e117c9e9956a88170c4c033803b007e01ac32581d704f6085a111c34f116d07c601e803b0082117425b87b9007a010422e84b709ea088c2058837082a42940f88653007e265c36a881b2c1e16a4232c58913191176111852511d1102e11186e30dda102c29284a5132e20444c6440b8dda1b8c36981f1007a010425b841109ea102cb1e44158076010422e96610829102e0f888af1152216c78b840b0dea4b842329562881707c432989c3212a274a111c22308161b4cb2888f28817088c0f886270ca6102c3de88f2881720dc4db85210ea5088e20587b108161f3437683dd11523c5c458886303e2189c329873f062601a4033806b00da236447d890f290216e497682230cfd1f3620588a91e2e07c43298313106e1ec43de894b2a9a270a3d8c8a91e2e0c4c4a6954d13a5102e4548f170626)) (q (ReplayFast.packedGroup 6 0x3f4c7e64401806600e41ee8521080115de01b8035124e24d449586df05021fac01b80390dbe15da4b0c5270809257e32281d7065a529c0bd8f3f2931256e351875092b318b4854906b12ad00ee411803a92af00dc01c89558db615da113c03700924c74113418d833e56c200ac0150319206600a881889a700542694953802a576a4a8c0152b01253e00a95a68f1f00543c7494d802a48421c2c0150709252e00a921a88ef005423b4481802a12024a4c01527e1251e00a93f8928b00548214943802a44fa4a0c0152279176600a85d8927f00549044495802a125249ec015219d24ee00a90cc86eb00541ba4939802a40ea49bc0151fe50f8e00a83e284f3005413c4933802a3f42498c0151edd00c600a803080f7005403d492f8e9204a21f9c92f07e63b041fb8eba87e70fec1f9492f9ab635641fa8d56925b282450881451419249618c8338923f582cb1e49178cea19b40cc44c9899210ac5f9490f891e4612484c6332bc1241e3878d6291f700dc82c48f38c4a45f2476c6d72585210e334884280db012c036422b88c208aa474c74922a92366309963891af197cb1741458cb60512466c6d52be9201636b88049197033c8fe414b850e052a3fec3550ff923262949492918f1bc48b048c58de24542162c6f1058922de378922e914318f494f434d869a4012445c6f1220917f61a685fc90db06949d148658dfa447a421c3e125811f6636b87d88f230d443c846038e82180a420c6f11e890d4e1a99572906f1b5c962482d8db2219240dc62b2571204637a9448900b1bd4a2547f98c524fa201ec3f700161e8c04d8005002200f23eac78b1e6a0a0492085f506191ec61ad867523391e7e32286ed071a3cf40b0817105421d34a6f47938662404a3a6c015071a124c13c83e3014a108a340c6fd2841198e146874905e20ba425f80eb059a186419540eb85e20ba4075945c8bbb0cbc79745898266364a2c3d56321623c922c1c48f0a060a6a26dc6b50d7613ba262c32f202512961e7838d0bcd114623690db08aa504c926444b88a2112c31044a3841e07ec122446586760cf418d82c38de20b0a22ec113273a0b3221fc82d111510d61428711236101b61da806c808700cc0214415956229a42908a92844f06941138db68817053c9cc85ad03150ff6247870320f50e4e3a48287260d0dfe03980710bd10c4e37c8655072a16c42c8886d08650b2e92c924d0832085c2bf9406857f1bd437d8bd285371b8c25c4277876e0efc77c423d8b5a19742c9422d8caa218c4158461225508ae1ed8655086508a60458f30844b18ac0e3825b03d907c60e4953882971bc419682be80db00dc8e8406b900240e43c688b50a3617cc3a940698632039c178406786aa19ac0ee824c80830bac11e82ec807f00540279068807b00e41fb83b7221d006630286150435005e2a383a2802b0c4c46b80150efe1fe200ac907007a005c84480190de21d3401f8015008224b44be897f22b64ea44bd88b110c6515a01ec25d068200640e580170de21d3401e87530e9e147c35295991eaa201c1b382f30bb900fe0f38015002e0e4c251403d802e22a445a8f55101a0c341b3827f05e658b200ac1f1002a247a01dc8b10ea500563858357275a00541898067018200ec00b86f1007a00fc7a8832d210601a4035806d11b223b41a38eac8077005c378803d007e3d44196877f06264804252893a80330e4c48b401787260c4c0338015007e01ac2c380170b06031400c827b007616a4112895913ea26bc4ce845d029609744f1893f02d202d46d54225807616a400c803f008208942328019044a161c4ca803b0ff216e43be8996844b00ec2d485870ff211740a58225127624dc2dc877d1279089601d85a908ba0c4c2c387f9044a25544a785b90efa255a112c03b0b52117400b822504b6071c2c19243116250b43ef9505134d08960a5803b0b521174189806700d6161c13d8017072600fc4ed9201067a0dfa01dc5870032005c01f803b044a26540a5893b0faa3cf44ed42258076006400b8393007e041c4ce814b127e1f5479e89e282970c4c033806b0b0e09ec1c9840b0f3d041eaf8924280770c4c2c380190b06005c1c9895912aa25244a386dd0caa4bac492840b0672105200dcdbf1d6e08b474740198b060c4c00c89490b0e26ac32b8393135e18cc3fc8017007e0104921825d1162218c33f85a90efa26b4a2b8589134d006611283130b0e255432a80170726256436e846100324aa449240198626161c112895508c219541c989590c660f6c033806d0b060fb424287f9002e006401f806b007614b400d822b116220ac43184330cfa0e442d482292a6606644a8858f1ce5006e00b803d007e010473f8e0705323b6c00d806900d6495a00dc7f90082005c01f8e7f007a381c14c8edb000e1d1c2c18069003601ac0368efd020e54cca6583a305964e3c26d41078626006400d804100d601b40cc83a512a23a4c2c78ef480770c4c2c3822512aa1184033806d0b060fb424287f9002e01a401e803f008201ac0839251007639fc70382991db60c2439a82cf299500ee01d87f9020e49441898587044a2554230865507262564319806700da160c1f68485002a031400b803f045622c4431867d0b5208a4a658daf05be052c711422b8c664902114c313007e01042d4856d29f5) (q (ReplayFast.packedGroup 6 0x118c80d4af7938226aa4edc747021e27bc3858f9293a7276c4e98d7295eb06e40df82c280db360c6cb806d1b1d2bb607c806d0f652b8e6df81331cb51a1e4e189aa8d0b1a1c2f6868495af3ad409e8e2895a72c7c5928b2b028a2cca4dac6270daa26d2567c25f04ba2af2560c3cf06d60b042e583a4957f42a436d90749573097456049698de225a47b285e8945b37c409c8d7a94531b049ea962b04f127f636183cf2a1a251c1b58387222e169a4fdcac115722af436a88da93f315e432649f79aea04e46f541df83be2c0412749f582de09e24f9c5e927aa01ea4f8c1391c3527be3a3810f0ede49ca4f6cf0b027a392a4f1c9e3138204f471049eb808a363a4f3c15f04f1279689083a306e70dcc25e49e3938239c24bfc25f12fd27860a081391ca1277e0a081391be5277603f81410272352a4edc139027e37ba4ecc13b1b2d275e09c813f1c8d004e025801293ab0eec3e0472b8e56043a4e9c13b1aed274631e95ba8bb30f8c2ec421d86d208724e7c6070c2e107a4e6c9cd139e06b40cf8e90939f273474581a31d4527360d081af03563a3a4e5c13f026624bc63749c98e1a13ba221c6d505ea110c9d449c787ba53124e2ce15027236724e1c135026604c46c549c1826604c409b8d948857351c2158d30937f0edc01e49bd8b5254ca4b8c1cb12e126ee0e486352c8a0c324dcc12320063d548b58f1c936f1bc42b2870f2465145e24485330a2d26ce0e989b18ac6191431049af8a42298a155c6f1055524d63389198921f1af436784b488af0da49f042518c2e183c22b409181160244128424d921e4f6a034cf2f23920a340ee835b0e1619d417482f1049a09540348113019a24d486f468185021b7434049ad8de2455a496c92d141526ae6cc81391c1d26a609881391b49269e74282991dc126961de84fe9343033403d499f80a206dc03d499d89a20bb24ccc6570caa194458d499786460a54093499588ea11c403d49918a721504538498d8a6214d4537412b8e0604aa4c5ce1f0272369a4c4c51507ba29224c3c247218e18824c1c6f1050e0cbc7c549818dea575a4bfcaed06ae2b5c091835715ae1dec57c877d15ee1b543bf8af50e9e22a47aa94e706b62afa188c1cb069e0c424bec281061925ee36884b512f30ddc0034591850a0bfc16144c38df23ebc42d91a10b22130c38b497781c2049a4bac6d7102e216c2b8871902c20bcc96649739c020a6473e49718cae21da1f7c6530392097c1a2844f0aea484c44083ee92df22a43a9496d8ce207741aa819723921ff4815808b04a925ae0e4920c92d306f40e182c2817b02f413385d092cf061444b4965868a3ee479b90f092c70754754495b8e221c3c7c4495985664b3a4abc1bf0376084a4aac6ed097107f606981fd276a32da43cc561072a21e249ac549021d24360e495870ffe0c42482c5630dc21b42473c0f3097122d614292cc861f1ac4187488f954a29e4543900114591fae32c96428aeb0724329825f2aa251d2289c5370fd6144c2ba852d0a66239c4478ffb0ce61dec5d9488f94a6048c529877f2972223c45a877b166a50ac5f148e78ef62f2a45ac77b16b5223e38590150a02123c3bf87130e8e10d48cd860f025217843bb82d1177d1fae3be85130aea1dec5f345138aea144c3be8aa48a271dfc29b85330aea14b4a5c87eb17322c8c2898bc88fd752e424787eb1ff659343078673261a2ea41e68bb10b72041c5a647eb94a62a8c09186272bf628a2289c6730a263fec52945138c4e57ec28984848aeb14b42ba87eb0a664f5492888b5111d236e1ee96510a424bea45acfed074255dc24b819505be13ac49b855b226d223e3bf9251067e19b47fd94b90e162a144478b1504ba19b47fd877d16e61b54a5c8b150cae189c928833f27aa15943858747116a2d8cb288521116240cc7e4823115a616a42dc81c50b462dbc0ca82db0dda19143688493127d22d658a865720161494236949f16de4ddca5e488f90be288a3f5c5750a661deca9b8a888aeb14b433685751ff61594a5c85330a6e1d1c3bd877d0efe2e7c5908bb716da2eeca15843516a115d62969251067e19b47fd856529721d1c29985370aea2d9c589877d0efe2dac5b48435284e2d122bac5650e161d1c09187eb16321df43bf8b1f163a1b5421a86270aea2c223f5c1230cda539c42f87eb2072148445a90a90efe2e6c5bd90e51755217e0e5865704ba189c11887ff11625664352963c90bb06c4a8047eba9ce40e403588b512b512163138753069b22c445487df1eaa0d3212dc25b292110063a095aa872f040c015817c80b30f7488840018fd6243400088f0807718cc200400180021e1c4824003806e00e43168954800300ec313800110be1f444548957248623e40f5800280af05c43a684b48007234446d8f3f11cd000647f80030efa3c5c3288001212a015a000c00100af25644f240019e2e00e40038fef00020d142d5897925ae26ea001cf170076000c3be90c925ea267a001c85d007616a4000877d0005000632880008007267c872900b138e22e44d8400190ba3c5c001800100b2015c37d95f3212a551c44b888f072e49940c341eb806600dc12f81ea87970f2c242492b868a3ee445d8f350f161d443528f40921311844844927868241fa01dc6330a4200ec20047eb922a1e0c48646df9172) (ReplayFast.packedGroup 6 0x844106800f062a1bc4152801316ae12644b44013854a0cb4378820701ea142c3a384630d0e004a231c6f10ab6143c25e92170926118c2cfc10f09a9118e04293b8862b156c3a3833926761c2c7fd949b051a184c91381f7a476106a007c009041a07dc0078009041a07fc10880f50a161d1c33c833908c61c1c33692510c420c5446c923b036e2d5c37685ea88c719e42f086ed28e2174a007c009041a07dc2858009042207fc00880f50e8e0ce400784990952004c3b58f42802707fc20b8b1a80231d1ca659533162a167a007c00906724b7410882072936165c2df80f50ab6003c3bb8613083600444f0867b06ca0d8c769401193ba3a7c9a78414801303d428587470cf2002400882a7248e511c15287072476456a008c00901ea143c0088099065a004c15bc49907990a2e32584208027142c37889e523020a5c2ad850f097a124c0949533021e004c5b3409986720c240eb8ffb03762cba008c00901ea142c2ad850f0e8e408c0df86f123020cb415283cd0e1626844f2923b092654cc13b8129021e2cc45b389c113ee02643e08010841f1c7434f871e801303d428587470cf227143b9876f0012083c1448b270de2279488c817b0c8a456c161821703b227f2144c5e10e6617a4376864522b22b4c0318217070e48ec7b981d9128e0ce2107c0f50a16143c3a383810402506c5ad86ed22b20b6c91d4009801227143b7877301ea142c2ad850f0e8e0a240fd820f0c422c9c15581750922126420c83eb011e035c15b4289964e07de14282c280270264598867b00262bfa004c9c50ee6002407a850b0ab6143c3a38201041207dc3108b2701ea19e414b86f123020b0c4f7828b051216fc9e383e300c6013402f827b043e118c4fb4b2f8c0a085a4e2c9c5093203d41e68b278012526c19c49c5801216fc2cb87770c2a0cac19c82c302de05d448b82e88013142c0048605041e19143258f0f124a0c64161812f071e16fa004c0f50a1619e459385bf0b2e003c92880090e662cba007c747124a1dcc18c82c305564ff49dc4009964e4b742cb855b0a16143c0f392510eee185459a820127620304a1489c5001e02640044b358b2e16fc10b8129065a2d7c1744b2fa4a23e6ca3c8216964f126407a8747164e0c6c385923a964f03d4590c3cd067105660ac81829573097c55c4b0f8dda58d40184b0d8dda49aa584c35723a52ade12f825d156d2b4e305950a91db097456988ed08862c22585c0e905d128b65168ec88e671ccc56b48ed967a2c845978b2711da2cd214cc2991dbd2c265698b0d16122c3c4768b0a9767252c3684ba78cf209d45d38baf962e3b325d3c67b1d4a0d8474b4ae18c4e18ac5704b6f8c4e4bf49214b6d809601240228db095f319ec1b2809a95af0f5480c47958dda3d3c0b884bd27aa09e22ddc79515ad09de2dd82771e0a0ebc77e4a2d86c23b924f5c13b0272374201ec04b13d5004670b803d1a790016008800493c30d8c1b28ed8938b27844e28de893bf16e457e409b813626fc6b049c582862db23cacb6f0cf62be2060c0cd1342099406080c70052023c2e1c3a72bdd002e49b8452800b0014005407f8482233c9f7400f945a01fc4e24009877e00244ef8d79007a34ba004c795001e00242e1400f801e500c91091dc96df2dbc0a1813b1ca12e7e5988b1f16ce19ec5914b6796ce04c409b8e5096cf388409e8e7089ab270426a8b67173319ec5984b9388aa0f1c5a04b7d8116116256bcad716de19ec776813d1c812dbe7798b6d827a391a13bc3b104ed16ee2dd85c10b662f6a0d4c1a9034e06bc74445bf8d7a16fa5b5c60d2c2d2d9e4f08da896c752e49bb4b31966204c409b8e488137026c74d4b5fa5124b741634b5b80e20dfc2f587070cda169c37689e493f7097412f89fa96af27948ac940096a3367c09c8e1695ef50a41b28af6969b05046c04b1996323b225a2cd91027e39025a0c673167f116422a83e7074d2cce4f08dcc966339ac09e8e1a9657189c2dc8abe964b018c4a54b239c1e04dc7184b1f826204ec09e8e66963b38e409b8e1096370ddc003820d042207fc2c293c70c4127563a3876f062a1b42343c76b24750e060e089f2813719ec76e40058022011c0028d411c5e38cc1c08e2a80232c6c4ea400b87e62c7401c800b221e1e8c008868701363562343c03d0d0e353258ecd570086395a58dc3b7077e3af258cc3651d552c5e1b28eb0962b0dc41d14b1386b60b9a4e2ce231bf639fc4e28e8680ff0a6403f4b0785820dac7be41a99cf606a47714b0580a206cc03d4795806a1f0400782991c6e361c6a18c1f008a418a007c7c1006a34fc6c18e2507f2011400787949603370409d8d8695ff37d40988dec8d0f04c46a045bd879e0b0420e438187ee4fb401e87a30b7a204c1c045c3806a4da226ac6870eea2bda04cc5c30b7a16d45ed407f81f21ecc3d28aff013201fc6f28ddb1b2206bc26a4aff9ade359c4e28d48934301344d049d59d8a0eec75c49c5835e27524e1c9c3138a04fc09d8d80802700d407c87b315fe04f471980131c592bfe76380131d7d2be60a1813b1c6127de4e089f693bb3a8c1b08eb688c700d407c94290f5a1ecc3d5846313ba2bfc09e8d371bce2be46f44aff9a62364c6cb8af987f206bc1df926693bb364409e8de288c701144f089dd028204e40d780b71c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c5848129272107e62a8855b0a1600245a0877b0a1a07e2107c6f10f71082e376858b093227545904205a45a1e54afc41f98ce611641f4861f27aa19e40fc86f112923d9413c8a29278507e63dc925083eb57bc22a94bf037226820d8c0f523024b740b8846306720a5491d4199a6520942004c50d0011036605280a71bf9030e15c821681433db419283388033181c30c821a80233fec19c40098aa21d1c33c8011095a12ac00485630c8a4b7489a858b07aa17a438380e8801300640048011095a04649ed84ab0e8e19e42ad850b01861594383911901d20e8c10984130052485c06c80a100e217ac26a40c38032002400884ad0e8e030c90b821302ee1c2c07441778c0e186410c40e982323e3c157817e818719e42f0850b0ab60064008811927b6002426a80a19eda03848ed821301ae05d434340198022046424d84ad0032021e7c28f64803319e4285941b002200249ed801900830c545b34019a84a04a2008c0f500121d1c33c850f0a16010400886ed0c8a279400c808727aa19b492895330b9a27bc4f980a10432084c0ec82a48143191407a93b5014e50c413c80e8810f006428580110dda191400486791e9e0e3404393dd0432074c8a1408780221bb428586450cf23d3c1c680190012030c050837f0e6602ac043821481430044376850b0c8a19e47a7838d01864d8c07a850f0082026c0049431093216140bb807b014203a69c88462818703d428780110dda010404d86790032156c00482130e66135204dc747021e1c2c93940198a16004437689e50a1e03d400486790032026ca9985cd0185026e37686450cf23e6c2c281b90185006600992511f36460481189da80230104285855b0a1e03d433c80190022485c04d911913ca44841d186bb005200b41b8810f01b2081457b40d99bfa02aa04dc019242e0044020855b0a1e002433c812f0bc20c545b383150cf2178407a809b00e2066c07481bb036206645b680d91c1a04dc6fc40e98e8e104c9ff810f1e1e0094074876f015648ec6fe409b81ea026c33c85e101ea4ffc78782d105be2db44e681f48023006428580090cf207e4105941b00220c5410792171665083e00c81f90cf2142ca0d820b002204bc28780d1160a156c07a8009009e01ec4a2819b04ca4d6c5b6819903eb0c5406c8e0283331dac3b98b0b021d0066285850f001219e400c87070cda44644f283a30de200b401791c1021e084ca0d94cb0366030e4d08d8880330024020850f0cf2178418a8019042606645b381f500e2030c08741f581ea026a0ccc55b001200641b68213062a19e42f0812f0082142c28780f501ae0e040cc807b033606c45b680d909a9066602789e28033142c2ad850f0182006418a86790bc204bc020855b0a1e03d40cc819b03662db41c08b6701b319e42f08f0f0026043c25480d904ee49720ccc55b008219e42f08009062a143c07a819924b2442404d8b668333010433c85e1062a2d9c3bd8b8f0ab60c5400c8257025e142c28780f50e8e013c03d8267133219fc442885b051606645b68f0f021e083c86581f4841f0c5433c85e101ea13d400982d1021e12a406c8277041e0e0670681411afd083e92e81a9082a0bdc107428b8056043a078c5970eed006600480410a16143c07a8773003206e44d089c30137043c0158493079a0602020c50f0012026c07893b10082142c07a828b014e0e0420984070b7e165c34381bb03620bb21c0cfc102510a2e004809b27ba4ec46c44205879a4cea078c0850c2a1dcc4cb81288083026c285850f01ea00243a3867901a250740fc820b160a0e04913801101e24ec420b85bf0b2e0b140af9023008103c60689227010a156c3a386130ed619d46fe8fa924760e0c592409b8a1603d40048679040a0db404d8707284a03c204dc55b001208142cf836d2762084c33c873301363ec4094409b8b3e0a2c18a809a8b3f182c8bb409b8426142c287943301363f6c045804d04f25634378818100e2437a04dc21301ae27b42cf8687033606ec58b809a8d0f42cc03d436d8c0a5572102c50b0a1e03d400487470cf2081438393d50cda0db4376864520ca4ff423189532861118e13c8b0e86db44647ed83a2840b002428580f50e8e19e47cd820523021bb43228f4f21921614a1881b908c607d49fe836c88c7143c8118773122e4ec417342058ab603d42318205083212641e681b928660602102c4630372081407a87470d0e07d43a393fd1fb91a1e3b98129286645040c044638a16156c0048019297e0a2c9d884630b3f3f6c1c744638b2e1ddc06a8d8887d716e42d88b888013154400443158cf24d3c99542a5a45a1e520fdc1d9129504be1e383a881e31d1c09783a322321bb432294ae80ff07ec8ae4013822a27ba007c11921d900263bd86790a1e156c2858009095a126c255800f040e08348ac801301fe0ab41968f650bc201fc1e680f10b3d084633c85e113b901fe07f94d6802719e40818f6d259e00b490b83a328021352007c009093619e400782b900260f343038619042d004e0048679001e004c24d80ff0566143c3a38209079a183c35f8777021e01fc4f48c4b027a31ea009c32d0251003e2ad84ab0832126c256850f02063db419c802d004a038c1ac832507d63d943b989d51f6203242f0932d185634b40a48c7e8013142c33c80f50012) (ReplayFast.packedGroup 6 0x28ba078c67915862b3c12f825d13f6122455d40e3a75e19cc22c90b907d202ba043c5ab1421010633c94012232010203fc3e10c8e1082016c1e5051e572a009c013005a4f5c0168119095a126c0438551000a004c9d7850d00fe19e4071825321920c547758e6502923732071c0e3005901fe01684a7095612b4002855b0e8e01fc5b581fb005e1b0c3b7832b0ef60cea03fc02d093612b403f80e38aa24f6c0028013275e19e4286855b0162525c0fb402d8aa200b40788204805b0844078850b0aae154400986790a1a156c002821b0e0e4944071802d041e46ac88c807123ce4f8a107cf3d041e438a016c5510436001400993af0ab654cc9f18029005a49eca4484d4843708442a8800500264ebc33c850d04a6432410d927b004a522402042538e66498210dd0c9062a24b412f8ae2842303c42a8800500264ebc0578025291236220fbc37f09a903c62ab80f50ef61544009855b000a1d1c19d833d050e084410d81b1063a07dc20b80f083ef1d1c30286130ed607da10dc77b000a0cec2a8949a84231dec002833b0aa2004ca33949a825f194432a8a74802704bc10893db0026126c33c850d0de2154410d82a91eca491c1e6867928f604a49968b6684371544002867903f20844097849b00264e1c1e6412f8e1600143bd833b0a161544108849b00261bc403f812f27b619e4286855b0e8e00bc8cb86ef0c1e09d4a008777036202aa108c211043619e428680130aa249442ab80e38cda1c1c88d86f113ca54cc2d382cf01c5086e33c855b00261bc400285570aa203d40048211008e07e433c92470aa251ec09480aa8423084400980050ef60cec378855104361b041ab82fb1ff6198c14989168437004c2ab80f50799084600980050ef60cec378855701ea0024108859716110846009855701ea0ada071c2bd1efe48b42df40138a1a00143a3867900260464081802d01c64f8c285877b067a0844385817e8423158c996940119e9083e94488d8841748fc18a40138ef6143400980050cf20cf42ab855b0a16154407a8419095244841c680092802446418a8b67040b51ec09440138a1a00142a8877b067a0814009933b05a252e41054013800a154433c81f9040a1dcc2ab80050ef603d42a8850f0e8e19e4108821b0026043c376802b004a52e4865820e84371544a5c80050ef60cf42a88ae10cf214342ad84f516324ecc55c8ac3156e19ec2214211867a51ea107c64d2a9108162ab80050ef60cf457080f50aa2143c33c850d0ab613d49288205054e4094a5c947b02522e7c087800900b61bb418a88ec840b00142a8867903f219e4286855b000a1dec19e85570aa24944516812f01ea142c2878205001252e43769401174d08169288679040a0dfc4cf82530417031c6c442058b7628b20fdc6070c2e106a0fcd4b904e906c618c833a81d32b3c1f98a60808f0a147bf403d808e00f2060c9a91c3902ae5b38b9901372c8c09e81311cb10046104909c800b155c0024009822a026a002c747001219cc2ad850b0aa20014256849b0956004494b936327ba2d0422c85650e0e3d944a4800e8023001424d84ad0e8e02ac00885650e0e3d94074800f055222d2008c0ab0012001428785510936142c2ad8b4103ea0044af783a7005a0f3408140ab8a1e1544002849b095612b4004877b0a1a142c2ad87470cf201fc5a080ab03ea00bc3b780c1036100be017817e83eb159c30b85c2836319e42f086730eee1b0c05082b3062a278410840ab8c8a3d3a03fc7470aca1c1c7b2802f855a003a002c0090aa200140178b63299100be00280f500121544286850b0ab619cc33c936327ba2d0422a84590e0e49441cf860b07d202ac068802f082608149de8157126e09e40d886ed002601fa0d8d1c10de2563203fc0f50e8e1bb483284d4805f0014004855b0ce615449ee845907d202ac038860b0a162d0492880f50ef6143433c820d005e082c2f5402f8aa2156c2858b4124a21c1c3398459277a3e8c9e385bf059e0b0c3bd87b8800b0024002864b296500162a8850b0ab6143c00481f9000a0044af7802f0e0e3e242cb402f8cf2143c285850d002257bc03f93ad005e043c01682df247101fe03f82132bf248b46af864501761e5203fc1c1134100be00895ef009a03d433987470cf201fc16085bf005e1bc41628175097a434c03d8099817628a2017c0112bde00bc4d0902326a500be10982c7299648e418a802f0302255c5d7407fa5ba0e1c4d881fb2475004622481f50b3d001607a877b0aa2143c0048005021e004435a809a802319cc3a392730de20042002c70b03f203d43bd85510a1a142c2ad850f001219cc3a38679000a02640d895ef00fe0e7c9878339041e4a4491e85bf0585083e4d8915b03b227f491d41b18c160fa422491190b9a26841528ad281333e6c144400580124eb40fc80f50ef61d1c0029533073e4ef4251930f06721bc48c0958d0d9e0b3c161400580124eb43bd85510a16156c3a380052bde3e242df820f21a500160fc804d0aa2142c2ad850f001200140608ad2800b0fa407a877b0a161d1c0d893c7000a0ce44fa82aa800b156c10093ad0ef61544286850f065a0c641638099139a001418a8af913d907e600485510a1a142c2ad86730cf22d0422a84590e0e4f54928860b07d207e4a5f8205277a055c167893704f2)) (q (ReplayFast.packedGroup 6 0x14342928f3d071a015a57cd1f11e3d2b4e0e58ad295ef0f7c1ee8b6095c718ac12f84cd294216a4b0a4ae1a20e53da56ad2af0d06025c1ec95a0869f072c1a7921295a709743148230959f1b5438b4601830a4812267cf13099e46fa035d571068a01ac78d8f9d0c012b0e79e912902e21d3255fc6f52a452aeeabd92ff2c792ae60bd92e88e9b192c3a6485f8682217a516d48b2941224636c8890945308b44284601861e18024fbc64313ed27f624388e791ce0a7a188c34f062127ee36e862e93f312448b249f7871a27da267c105099d27de376946c93eb523c17849f3aa2e54c2116c629045925ee35f897a93e342a43a78635141d27be12e89ed8b6226d24f4c45f0d0925e61bb84d488131c0437092aa811302c47af89a90812105c31e8089083518ee31d8745017602a4103852b01121a6c4bf89790835279e198965c80ff14ac03f49e58f1a22cc94749e38f164a3a4b9c9731d950c46a918f3706212786146928480830284061804086e757ac7c4837293bb3b2c1b28eae93b73b841b28ec293b30a344ec49cf800e0ddc4e749d992860caa4bdc6b90d9a1b2c4bd41c183821cea4eac5632c65175e35c86bf0e7517562eb85d500f5182e30586130d391bbe31e86ee847308e41ae49cd919600a49d249c5938a04d4b2549c59cce04fc6d349c193822c7c70f81431c291cb630686150d391c96392872d02264f9a4e0c135026239124ddcdd5027239122fcc5f91131255e3308956936716e444542658c8a09923f6c2a10fda1d3a4d5c36f266126a6069941722760bba4cfc6c1096917362d485cc9333189c3158a16932f19dc4d9498d8e521c84368441d8de248ca0afc15f0839262e797866692ff56e493d42438c6a090a4b5c6d912ad25a636a91b292af1bd47fc8718929f194cab0851c9293189c329896a928f18d44b543079e6a1e2c4dd4305860e0c124a2ce3b0272371a48fc1d5006123b6a8787050dca41ba46cc2cd2ba121363719164903f1b6c972481987be2134aba47518f1a1472345c68b0ea11ee631f8ff488431084345862087f7001c1fd83f518091e5637a83450502560c78f43f1851a0fc4175476b8236408a1f8c11b26764d5c49883f08ea31a4431047399c2204e46cd471f8e3e04ec09c8dd28e3f390c09f8d928e3b392409d8eec84e3007c00e804d009e049c05c426d9bce04cc737426b84d609b403d426f84de09c403d46efa49a1a7234ac63d2a851a1e1a09598860b0c1403d46639fc21d4445490031e2e227a121c62d141d08ee862823a847308e412186208c9b1af417445fd8bfa368409c8e188bfb04cc0988d8e8bd727044c5813d169917362d083148b87039c8ed45bf9cd604d4776421b862a086c73845bb8daa3f222c5c653123d03ae36780ea85cb0ec4172458983663f5a26ac62d157d134e29b919284b718ac12d43ef8c520fba25ec6ff28e506660cc8370895b151ca6444a38e162c22153c739054d118e02688188463195c11844498dce45c2205c1a308150b2e32282ca888718b440f4431809e1a52209c65115a9101e2038137028631ba203ccfd026a31f21f9d545027e04ec6c243eb826e05046d242db85b604a20cec34703390e7e4eb89d887030d0cae3415f837a057a1bfc6d52c790dc630b860f08b10c761e383a485b71d248c842c58dda49da152c2a51e1235c41fb8efe857b2e8415bc98d14e214ec53f428987d60a22157cbcf055e14d42988b9c855f2e9429d8bc285573eec7e285b685534f7494b93ae854b0a946b483f51ad90a961fc83fb1df50a6693c8682851f18943158a0e810f021c5074013802604dc09e8e1c8517033c8814289a6de2e32108c2111e0109de1ea8f9a84cf0cec19c820d058509960b8858a84a7189c3148a6a8483189c9e9963c843704dc0998de8842310c46f04205918a04a20fcc0f50dda4194586817108c507de325821883eb1814ac540f181e2070e09989f081e3368c0988d9081d329ac2308a7a81c712242fe40d784823e5a017c4ad005d03065a881330262363205dc207292d02ae74182991c1102664d581330262361202dc0c113521622020c3270675004e73781311c9d00162ad8013000a126c25681190a8e142c129876f1f0a0102002c00503ee004c3398ffb025101063a386d11eca07d2016d43321660026093893716f900163bd81f7000a19e40fc81f7002600142ab850f0a1a156c07a80e3005a043c00486f1095252e4a4d833d083203a40b1805b024603c2016c005002607dc2ad80e30aae19cc33c8205067600b41f090e321b652cc20c862306ee12a424c8f8924a23d9402085a9276652e45618abf12fd01067c4870705b64efa016c1f70ab614342858679005a1ad435e86f10dda010405582a70bc21674176402d800a081419d801303ee156c071855701ea1434287850b0ce61d1c33c821b01ae094c3b794b9005a4f440e1887127b20b244a78099058900b60268211005a1b3c176899f032a02ec13c402d809a03d425e86d1272227e41478b39127e02ec01642118bd208440db86cf05d9094e00981f72601086e0fb855b0155084607a84bd0da24e447c4828f0015081600981f72939035e07a850f0a1619cc3a380d708aa11645c984d3133e357c029860b0c3e0f9c1f485cd160e56342df89e683ef151c00941e587c2438a0a4c8a72592) (q (ReplayFast.packedGroup 6 0x15942b392b7042a02c403983a509d24f6a022c54f001a4c6402080550102233c06885630ad247ac2b280a126f21b2c35f84ed000e0ddc30c86cd0ace06fcab483d7008a0eac429837105e20c849ee40818082003498c80550c32181c10a92b7270d01569d780b8808b028435f860f0f123ea41ad877680832e8405085630aca153c10e800d015e256496782b90082008402a937927b613040228beb010252e427c8789108a19e440e80c3000e0ddc07e81af269611aa061cd2d028230aa022cba1018606c405080070ac601146138c1b254e30520d8cba107a1030e00380391a4e30ac0228f9480ab0ae44ac854f038200841804041a59e0ae400a8ba10142185c30c85630aca02540209379047e07a406181e927b6130402a40c3800e345c4df8c0680ab001c01c83771f2a01240f980548083186430392cf0572085c08889cf01421afc30786cb0d9a1594020833b067e4f6c274839123923fec01187890d3a16a48fc866714ca284455386a7151d02be2a7800d043a02bc9db88cf015e028435f860f0c32181c15a869d0f121ddc49280c303610ad62b385650d961afc276802106e20eac26393b7174218643038b37042e07043e38b9d173502be05080af056a233a057cba10c1e181c05782d70d3a2d9c050932c85af1b2c35f84ed000e00e42b28567166e20540e0933f098e3e5462d813118ed08760069319043a149405d421d814208740c1854f03820b5c00a808306030dc45d080a10d7e183c365860727b613042748bc70d3a1e243bb82df17350b5e2a7852527ba17aa15ac1bf0be102be15980ae843b0acc99d830083e72e5465841e983d206bc0d18c9e83d333940d08cb0833f001c1d783b71a19063637f84e08307158c2b4820d0572060a050c50d014105a6003803919de31ac5ff8c87196a32841dc81e900920632057c6190c0e4c6c0f940a181421b142ac897a81431b342b18565014202bc2eb8787262e15cc99381691726038498c893300fa3db496681bd1abe179401082510efa2e8400386cb0d8a25ec2a78509043905a605785d70d9a02840b492cd037a1e1c2b485632c6e186430393271726067c10c8b9901fe59c449d419f8d9a4b342b1856923d64e1a0b4c0af0bae028499b8169015e175c5c987870ae64c5c05182b50205059e635813118a502be30380a117264adc0578019000e0ddc30b841f0ac62c446768bff190e298c5038167137d05a600c800706ee185c303841f0ac62c446438a63146a05a450340af81461cd40508b930dca4adc00383770c1e1b2c30c8607060203445978525042a02ba065cc8711f63282050cba1000e1b143c3877d1726032c05085d7264e067c0708021126625ec03e854f06e22f1c1fe821d857a346c689821d1815067e5c980a10bae2cdc065819f089a0f2405180070c2e1df430786cb0a9e142422982bd1a36302c6708c97034e26fa0cfcb930142175c065819f014507065cf8f15034a32120cfc6190c0e2cdc10b8787262e16a400383770c2e107c3be80230f061afc30786cb0d9a15942b3854f00820cec0cf84ed102a114c26382bd14de297c54284611a35067e19f86bf0d96158c2b293db09d247241c8866723f22a645518aa708862f12050c0cb17261e1c3c193b705664adc08b86190d9a1b14303833d259e02844bd82170a9e06fc9b285ea81972e4c3be87870196028c2a785d7166e1afc35c81c1033e1b2c30b86bf0c1e158c16b84e908a60af467083651999067e2eb8ba10e26001c01c9215033e0054041837126be2f1c3cc83fd057a348a065c6c505664edc967897b0a9e0c0406585ea9743001c1db83b91a2d067e0cf8b9f9e2a32ca5cec60f17ba233c8614b9ba6be0f4600380391f2a0f425ccc57304f52e4e00383770d9641da5c7c6c50a9e2e3a0cfc1a5033e32025c7c55112f52d4603280632c7d1cb62cd85e08d93564c5a888150e59137627284dd11891a3e13c84b881db1b24076812c8d131a2434793b48b3f0db4109859f1f6206025c6c13b026a384239cc739026604c46c349f593ea0baa5bec093024d2dae0378b63a376128a1ccc3b1073244bc2344b61804e007401281d90f1d2d7e02d80c107ea03c25adc9d71bad2d5e8b683cf096d2d46396859b2b25105e03b839681eb03d420b49c987422722597c02521ea2cba49ec93d06551c6e37a92ad0e352b061db94f908d516269c98ac107f905762c4815c969b14a432394b296970c6419a44bb871a1bb425d476b8e6e1daa590c48f16412d0616084b482bb0574a924b3da59e04aa59ac63d0e920f940f1842096671c4480a4b2f801a12ec35b93b4964f1d24a9d4835a812085a154c419292a0aa4a4f46bb8d6a1aec27640d988320f8c06c41c1840e21a40e095be84230844214842d1bbd171641a85c48577123c15d90148cf719ec2354b25a35e2d2a58cd1f316312c8e247957d2a4d2c8696784a709d92c6e1de8f949633075c324836d0b3e188220bc417096d089e0cf8226962f448425b4a298cda1c1c5144b158b523552587d0c925de07924a7c489129d14ee29d85350a622e6a29dcba30a762f02398c4930e6127de01389f692630bc4175935712612c2e29395a496130d24a918f9920f92c162b0865d0801002e4ca800a95ff53dc0c282f30ba5133e14684ce913b0e54415886f087222747d540578dc6) (ReplayFast.packedGroup 6 0xe4412681c1217a299437886ed25ee28d45318a5d05ea16e429b95e325bd06c629984890a2e3d64a7989888243151c2a281fa8077001c28f86d52ad622c443787470a9e00ec24787092a4e40541c8824d038242f428986d52ad60f7445490030a32047c091949b02c500ee36a956b1152400cafe88b1104600ec1ee821d0362146c090812303a2144a10ec5191eb2047ca4d8a4c8423001c3a3851f14d2153c1078a87091e1c2480a824d217a1b4c37886ed2ad6290c454884b14ae54243338909020e29e497b8314841f14cc81e90730f1a1b7436d88b314862a7443f915b142908160038a930daa55ac4548f170ca61bd4ab192ed2a8e059c19f8351143a123c527896d2c9a3d345478315299907ee52e8fad14bd07ce37b85b1145a58620f4cae10381079636a956b115e216c39e86510b624c4c466841329ee130c0d0924883a31b54ab588af10b622c443188a90c4e1cf432885b12626233420994ef29ee4a0c97580490342054c0e8941883831bdc06f41b18d52122c28986d52ad622c4437931308264b9c06f419f909625ba02bc0e101ce015a0cdc6bd0d862c8485e417781c2476202cc0590dc605dc85e8a9114ce2ab45428533207a1e3446088ab0efa2aba0bbc49f0efa2a445338aad155e14e40bb8fe51f7a29dc81688ab15464bdc5424177952214e48c140598efa01620b2cfe30032297202cc00702ee127c389851f0a9e016426083fd167a1c0c80a8391118a081412682ff0dca16a40b2861b080e0cfc0cc85410a7247e45389137151d066655a8a9714b640c49474165852e34946798ce309f60ae44238c990fea4e0a02cc007093e1b8c28f816901fa059432992f300b1063e0038749118a43b20c1d5d313c622ea0b2c0fd068a059202cca4f1492016452641778dc642f428f877d02d203f41a5816482d3059c5458533152d059e29c853f14fd059607e86530ece22ec3c5928f02ab2a545358059151103f655a8a6d15162a5c839903d0dba1b6c3c68a47154222cc8ad887f143103ae7cb8007019a08ea06fc6512ac9034600388d881970b7c2e8835c818704dc09e8e128177270409b8b1f1c2902e637a960c816302c40a189c48163271409b81411b3902be00392f28147194c32f8a768143287450d8a230d0228ba04ac4851495020e1df867a810311b415440578a020aea02ac531129d01163258056808319841a740398cc22c22006c5250019008e248884c80431b0407540198a423ef4808869f07ba1aa48368514802b0794107400d8c86254a003c0070ab60062003c015001a001c1bb81fb00320084011803926c60fea01cc0a10ac615944cd89930b5a263a011c04d00a60944006800706ee07ec0508b511a3e30ac1fa883f1309008600a804d00a60944027800d0d7e1b2c2a88d290996084427989a2802b003436280150ab625ea00ac021001a1dec01186b90f0a181c3ae91f3000e0ddc0fd80190aa201040228039002a0fec1fa93dd1a360664280853b0176097c6614045814215942b185e1000e0ddc9b5800d03f6183c30b8d1f008a114c3d480de808b15942b3831d000e0fd405085650ac617840224041801a1544003837703f602842b285630d721e142f086070eba1b2c2b38d191a5234ac01c83f718124f746148199085a010493e81832b19010605085630aca2ea45d685b11755008600c855b003215942b38055004100e605085650ac60a245c589ff1721008601c8041001a001c1bb81fb0032183c3038b8f0a02143c28580950cf21dfc34e8bb504d6449c01083fb07ea02ec67640218c2e183c229800706ee4dac00681fb0ac615940108d1f01063242010c007004220c4409837b01020da468a40958142001c04a83f502a9025630b860f08a60034003837726d607ec05085630aca011468f8d1b05122dfc5bd852f1709011605080070ac6159402282891a2a34b41b493cb0f9e0dea041c56d08f22e22040c023000e0ddc2b180811a260cdc5cb8b8281030284003836915820df464b82af085216b41cc40458142001c2b1856507ea00845c58b91106227fc409845b1a2900e600c85650ace0154050801907aa58fc0db819b0aca158c2f0818f278219e402080070072067c6238ca720960082020c0190aca159c0208551008a015628095ea808b00346948617000e34641db860f1a22114c1b48429008a19e43bf8469004620c4407853f21d101160068d19085234ac02280a10a0200143c44045800e0da4050856315560e642d68baa8083003405085630aca063c1ea8ccb27820d9466f402187ea11aa00cc0a3001b09c400640158142158c2b28a0f13fe277c57d400d8ab2155c2938041008a00842a7800d0032020400a80a1000e185c30c85630aca025402a937902ca08fc8438ced137e2ffa02ad2cf0142183c36685630c0e15a404192cd2aa658dc0f4869d265a0152041d2b705aa05a200cc0190103118c60e814119e1006600c92b70aca158c050817726f2005430b86190d9a0ca404a823f03d20154996877f233e0d745744055800e347c4df8c0c8043153c0068041008a059c67785670aca1b2c35f84ed00420dc41d5800706ee33b45888c1d19d61324629404580822e842b18569001a4c642a78045002a4b3c2928083052e01548f594970862079c16a80ca80ab00540418371270e1afc36586190c0e)))) (q (q (ReplayFast.packedGroup 6 0x3a6313958e817f02cc21b406b800e4b5a000c525000100264548f17116221bca8b800880b31bc4143893c80133fbc44b833f0c01000600380010e8e0024258849d095e01642a2870904e24f9480a405980121274000851f00b201ac2a7877f000e02fc5358a9515122964a5b83dd0c720d0c42a903921e20f3452240bf817e29fc5438a4d2062473a05fc0bf1522293c24294b9144902fe29980bf14ce52e409040bfa0e64214352917314ad01ae3be800080b30024257849d0002015e00393088077189c3198a668003002428f849d0076000402b8059017e01ac5358a95156229641ee86f5068a14e4a5b914a817f147c55a8a6d152e2acc52d86330daa40c43aa40598a3e14b42a18059047e2a545588a5914f61bd412840598a5a08ec55a4057800200ec28f81e500ae29ac54a8a89156229642988489068a40a47a991c280af02e40b48059152629a43c88a56800300ec00484af093a12c405f84c10a9e0ff409587870582015c0748a59068a2a540948539000103a628f84c102520e040008991041e4bdc31981b123c63fba000c0070e2605541ae82df27ca0b4490f8caf19c6349468e80010092068458d40578a3e015a05fc03b0a3e03a405f8a6b152a2a24298848920521e344608787298e2ab205fc009096212bc01d80e9093a147c2a7878702ce0ddc0b2871302520e040aa835d0e0a19dc05f83c306d60e9ca7682c0817f001c33b845508a602fc30d83e7176505567338eed1c0a05547774199a87629220aad25520ce2692074c51f0f0e015e0cc8aae8077001c00484af093a147c02b803b1e9a07940748155043b19840e840e983ca02e40b380e911761d941a481d083cb05a414441d1a392199a0b2c16514c22a4453f8a71043a574a0b2c0a302ca17cc3139111150905967f1816514ed015e003811f001212bc24e851f03a23d3402b41b18a722a3a02bc00702d20a240d888bb205a3d0c387805683630a247ef80e903622a52074c78b1fbe079407486d521a90aa61de84ff20ce48d2144ca8b156a29b454b9085156509c69288549164509ae57a946e843b3e843fc42118cd6565a102c2df09d500ee003803b00110746003803b895e1274979400980761dfc004419b827e38d207ed4e31f59015e86c8aa4801300ec2a780fd00122ad4003878715621bd45358a9507ba123c28f8539069651ac8a588bf117a22ec08f94b710de216c7ef8a590a2a1d2402b86a30e22593421a9015153e2914192819b2bae0b7c8408aa6833719642d6930a801303f401d854f0f0e00240e8848f00d7147c1c0819b040a2984524812300d5081628f863312d208144c841d1891e147c0cd81d113220814107c53914c1081631986d5091e147c97b853925622a3a0e8c34b0439066e5348a93042218cc1a5853925ee3ef40e8400980761e1c28f8ab314da2a5c36a90d5116222bc454885b200600244258a5a801300ec2a780fd0a3e015c54b8787091e081429b8a7d0cd24bdc00491c903350816003874914da0f743c38ab30a2a1464354811f0e2210d48e49015148e0c940cd82df2102575a0cdcaa910de2acc24786670cba1c44b269665261503f601d87870a3e03f455a8a6b152a2a2405c815509120f7429895d50cc2196428a8a7b145e2a9c3c688c10eca0d143fe8a5881fb00ec3c3851f033603f202cc0e90c6625a402c81e9868a293a02cd1492ae2016207ec0fd02ce07a20cdc78701fa083c36a80e921aa22a48018f1702ce544410286d50c6643544b488a906923c5c33387fd205a066a07ec16901f90946a5b951d11ad08fe108838112d2470c31988bb14c2292479a878b236d08ee5598a6d152e1a6452d421d92d2593496941e983d20e0410789690c6603a2107ca691526083c54340e981d22982108ca6915263f9453c420594e229bc8428a5c83f71ff433341e9956629b454b9085151507965348a93207a2a1a0e8c7eb12d22a920cdca83151e57f45324057850e066a004c057286600220e0c28505d906c628c888907ba2e02090ca49090a287a074ca6d15ba297a02cca4d15ba296a01dc03b155a001c02c803b1556147c36a8a9114ce03a43a381212ca222c4454882b200657f4542848f0e12549c80a8391049a42f437886ed14822a6c952884b1546295497b950914ee134c51541218a5a15148428a8481d32aac557853915ba3f948a48fbd150a29dc243902d0a864bdc551403b800e016428f825300762a545588a6b0f121d1c09081b11512123c3849527202a0e4412690bd0da61bc452282f503d22a9c97b925114f603a416885371dc106c61ee853309121454428884f105621bc431885b036229ec115957b29b20e444de8aa68363218c437867303622a9c3839251067e52e47fd8a2f15a629620d8c6f90ca216c42c981c12bae3f540c28391148a285ca2895ef05b224da090ca6b07ba14b42a3854514f603a454483131f5a28a4553403b800e147c01d8a9314c2081436a8a972ad61d1c458886f10c6048453f848f0a8a1c24a939015072209340e090bd151e1bb497b8a8d11e629c2090c6d52ad622c443188f111ea0484547866d036252e47fd8a25090a293a0d8c66d0e0e14b42a3822d14e100ee3c4803b04210486a7781e48077001c28f86d52ad622a480188af10b622c4437874704a600ec09081b114be123c3849527202a) (ReplayFast.packedGroup 6 0x183e559860794ae50ec5494601880e0cd22ffcdb9026639522fcc851117e227a2fbc1c7089117c60988e3e885b1444216440d8bd6093420644598dea1162021c653068a010c7ea45d787ba0152278c30109e116b635a899e8b130ef43cd457394c2048c524456993222a5c29b8a7c893b13741e188ee88af18fc24e43b7876e115a02dc05b063237222b1c5032bcd102620e82851339038e29980e2802f151400b434d869a58f21e1c04f217d0e3e6a781351ac9034624785010dc60e3c068824d0b110e3e24783fd0a02013c26e86110dc640fc25a83c31f220e3c20482d52905153624382888a5f0d048464517886e20acb02404387de010a187cf5502460d0c18789b889973d5478b85352c75131e36d963c889318ac12f87d710c611220d3c749080d010e329862b039215d412f888710360d9c34181a7077e010a22cc79509ea0a042ff87e90db20bd44fe86b288a31b5437a91d4886326cc976441b89ba1572047d143011e032215bc7030dc6123c09040a1856e288c9638a1d114e0d0c0508a2b2c7a22a45128149891214cc4dc40a181421dfc51840a1a58e0adc51192b5114e22ac05088bb0f1605243a790a90c66289c79f8a1e856f4b1c50e8a2502460adc28b8a30856f0adc51292c70e8e1dfc3848a2b0c4e106c13f82ee856f28749638a1b0502289415b8a310efe28ac313841b943a229c091914e856f50ec50e40018eb6155c0004207949229a451a879514d905e632a8876828f106c54840a38a021dec29380a3023e05a428685670f0a13d40bc95c11306081c5458ab3155e2a5c50c8a4704be3c7c17a8899114620e44069017028e0d9a103c207056e2a442638a92856f0adc5558a870912531c45e883b10c90ade86c88bd1076216c78f8a3909122192103ca1514062be42654179823e159c27a8451083614241c08fbb117a216c0918a571e3e28cc202817881471dec2a8855b0f0a149c286850109ea05a415b81291cc6114410384050146106c2188a8b14b629b450c8489068644b2218c4052876295c0bcc1791409106e557943b14a9028e280850d0a4e1e142ad85510ef605a427a82b70252398c22882070ace10c420d8aaf14aa028c959441b880a159c22c8a8b1566296c50c848908360d0c86e44598ace0e043298fb9117a22ec42d8f350a5e0f7c02a8562840f39ac737874b09ea0cd4103845888a32a4454b8a9308a2293a103c1e707da148c42c881d0f4a027c6a7820d040e3cf472c83650106397c91e8e70856f13d4280850d0a4e1e142ad877b0aa2142cae0854d0c8e10c44d682b7155e2aac52080a30696159636c82f50e350ade0b48567056e159454b42b78ca60adc3b088bd10b615cc78f8a930ad22a1a2b9ca3b147215a61ef80548a9b57040b4854d130613143758fdb28ce0e3c19f82a514da299c534942f14c515360b4845915222a5c5498a0d098f28ec1a58653098d11662b3854d155e2a1455584591481159e05c8a8b0df22aca2a6c5650ca61d8445e885b0a9a0f7402a8a871e3e28e22b2ca8b1566291c244841b1e3e20f428e42b7814629dc53c8a09146e0adc1a584c68a9b28d478f8a688a5f29e45258f1f110e28dc2028a0888a3194c3ca8345147650bc976840508a22a3445f8a0d0fae218c315825f0392112640d8161089105e612f862b0ca6079c3a284f51306293429894c72c1e22fc52888632026190426694a1089216a4529817902e6462424c89b688370f641ee852f14da2a84323854d0835158e2028a0b0ca6191c4d68a4d068a17dc486454d86ee20da297c3d907ba438c53644598bf23c7a228c405141a4b6c8098a61151a0fbca178a4f067e1baa218c7450a0211b403f82b50aa2402c292846d07c2114422c940d1eea184430a84312929146e37e853125c9145e29c87fa8a2b076448f440d881a35f40998df6881b050409b8d748807103420181548a133acc52d44ff8a9a137227dc50d09b913ce3348b3e817727040a180ba89c319841a4864e82cb18fc0b244df8cde44dc97b83a12c82125c49b408f811e055226ec5270001132e86c8a1489933c6497644c785ea097c32744c380e206e4b0444b3891e549a258d061049610a2257c95f1519127e06790de800315640004007800e137224ec00716c1122e003868881db001c0764479800e2c9a234c0071669118e00390ec8113001c0444239800e08e222ec0070e49116e003897e88ab001c4c6444d800e26a2225c0070d15110e00387b8883b001c20e443d800e2802210c007084100be003802e85b7001c16d4435800e4f9a008c007002110c60038b06801f001c007442d800e1caa0efc00703bd10a60038986849b001c126412d800e04b20fec00703f9107e003845c880f001c21a43fb800e112a1fbc00711d10fd600395f6859b001c166417f800e05fa1ebc00725a90f46003878e879b001c7f543ab800e40321d3c00727f90e96003953c8733001c937437d800e50f21bdc00709650dc600393f486d3001c462434f800e4ed219bc00708790c860039064848b001c122431d800e4f62084c00702110c0600384de85df001c8d842d7800e49ca15dc0071e850ad60039270855f001c9254289800e0f32138c0070e4d09460038f4c847f001c177423b800e2ce2107c0071f2507960038fc082cb001c7b94155800e1882090c0070da1)) (q (ReplayFast.packedGroup 6 0xfb4054803312c2027c0258529018a07640ea86e901461762062c5290e8a100c23f409f8cf214a4324874501e64b3c051855d0eae11f404f80c502aa100c1f284b5121e16b4072817f21ea0bb40ae82ea818b1d140e981d9018a103204fc1ff047d00ce4b080330e22599c02ed2cf202900ce019804b8146106a019c3ed01520af41038613066214a432481e70e8a0e0410d8423224200cc099804b13820e3c126805d1c09012e309835d0472092c2f58dbd05a20d946e240339cd2399c6a7855b009608e4019809f1cda39643d183b304c21e5a10dc67907da1e0c19880a9057a081c106840f282654b4058835d120e178410d4207866204a20cec1c30a9502a610392db169a029405483310e8a0e641ae8129056a0674050825d0bfd1c365188a5b156650ac52346d18a9e279a05ec67701791b3605190f6840f29b4103896106961e0c521854f0d9a2d0ca1d8b488d9b192419881d70f262c92103c20706622c2a103ca6d040e1b343c18b648d9b50ec3c18b86840f1c4c14b8a49040e0d1427a84dd0dd211621f4c1d907d20552365c2cf11691b16388841c8d7f0d1c11846bb8a0a106a026c65300991ae60b0829c817f02fc3d846b38daa2aea356c78b2c791aa636e863309051a9e2d486a1a47e0282005c3a100151a6630a860d019e08ea347c50308591a2e0eb833128691a2619f91528d0f534c98a467b898a153e2a785598ab2155c20d44ff8a1e01ea00ec01d09fd009600e80248ccf0074561441b803a106a000c01d0001145600e851489bf007426f44dd803a137227dc01d09f5016600e80588bb3007434740d9803a0362022c01d0089175600e89d88ba300742ea4305803a0c12137c01d04dd07e600e81f88b9f00742ec4575803a265226dc01d0e99133600e879e801b00740064495803a25421e8c01d07a1120600e894c870b00741c24477803a252a227c01d08ed0f8e00e848086eb00744a14303803a250214cc01d127d09ee00e849484f300741ba4273803a24e20e0c01d126d061e00e83e282ff007413c4031803a00c203dc01d00f5054e00e894306d1049636a86270eaa22bc42d88b110c621bc2b086510b62233498986f7294253dc09281ab0cfa0f64a0c88750f8a08840a98186824b19442d880df260a19f2032c65713dd018e0bf8f7e80c3194c14c405f8c8e15d2029c6fd2a81014636a825d0481013e0e38b04809b113c44084cc803f0d44aee401d8382007c4728355003a42cc02f401d803e2394146801d03ae42cc194401f803a0704026804f003e248c3ba8d88803f50ec47b401d8382007c00e812500a2246c030891300c61de447281c100a6248c1ae8f1312061bec32c92b311ed018e0e0805112360cc41aa805f91aa017c026804f00c60284139825901310186027804d0bd60704030877512450186028891b00c20cbc472804f009a17ac29681c1067e470c45d8f3521ae23da030c71300c2017c026804f00c6019446e830905ea1ce20e0c04d009e42cc4e1405180a2242c13d81c112460d2cb0088bb0f163cd418188e5236e23da181d0b300a2242c13d81c112460d2cb0088bb0f16490c46f805f009a013c03194a711aa09f412f809884f70704181892280a30134028804f216617aa028d0b304f60144481427b809a013c4e1833f0a5a0704491806100a6007c3f588bb1e6a1e2c13d88ef0f0e244c47b85510a9e136c8b491b7281e040c47294a711a9014602980510a0f1994901427b898214b40e0892300a623dc2a5902111d618ccafe85210f1a25a446089130fd6173c48141c183821dfc48541c18efa244c36a93d512061bdc2d880630cf201942f486510c4e017c028804d009e141c050827b04ba041c95f801b0ede237c17981c08a0f1df448986d527aa240c2d887cb11aa1944028804d0cea174412b89ec89d3197c4a34497a49e45a425b84e905831bb416041b7963a04f40988e5e801746b47f681b70e1a19bca8691df2aee125c283800a878746b47f681b70786042c4ca84de887f02d421f465d84b2284a297c25d014102ce12e86270e86195c0e583410cba1d3c35086a50a5e1a1c05987ff10c621d4a9583d91f9519760e586570e8622c445487df10c63d549cf952b2a3202cc22f94b485df0a141774621a462115221fd5e9087e19541ed8461086d145e2a0865f016a145a30dd5fd0a421e8230cc7ff117e0e6a30bc3df0c1d15d6329862b04be0724227857511022b52307c123061e0d0c4548f1b2c7a200435187508c0313ac35d848f2afe4452210c9eb168908ae80081b0804b0f940128515014a1082007c24d001e13b20d5c1ab035e19fa0e1c3d70a4e1ba405191150a8a14b40e18783282a0e34307822b0a4e1ba4051911506ee599c07986010c232a4ca1d8ab28c031d143088a970c2e1802308c58728762a32307c52d0a8a070c3c185270dd2028c88a838d04560ddc52b8a5b0b0e29420e1c5450f06070c115c785028d070eb3380f30a8a150c296860f0c22070c24796670c1e558c45d8f35117e20ac0518745049a435c5308a710e22465411541c38a861514b3380f30c22070c57b8a4e838714b4ab188bf1056194c3a2824d1496292423084370aa6070a308ca5b152e29f453685270a5a195430b86111431185e2028a4705021b6417a830f0fc918460e483dd02460d0c4e386ad1219) (q (ReplayFast.packedGroup 6 0x19e4aef88bf1176230c3eb88631e6a20340218a570bba07fa026c62b04be16dc4408f172bbe013204fcfcd084e194c3af85292392047c15e8a7f0ec20f7cb2c404d8696027c315825f0b6e220478b804d055658047f786fd02da08ac525896d14e905b62948a6f0ffa2a0a04fc62b04be16dc4408f170fb6194c0508349038e46940a0823280bf027c0b685b90dea1c4c329819d0142551c0e3854f03aa22fc224805e833b16a4389820b02da16c42d486f50c56097c3298fb502c207c40ce8fb9117e1f5c43181ed03922b8a0f8c16d0b5216c412f867b247e28fc17a834b099107560b685b90e26153c809805e833b48fc5ae416d8cf21d7c3898788813f1bd4315825f06960aaa02fc09f14a20fbc02f8a62813f1bd4315825f03ce1d1404f82f305ea28f4146832f0dd6011c45a833f049a3e0415582ed0e1e0c5204fc6f50c56097c329809f147a1b6478892bf014216a4105409f8dea194c4d681d50dd6191c08f833f14c60aac7dc85a9062a22fc431900f14e646b454085d71519003e04f87830ef61e142a7800f155e067450c862b15660bd4523816d14b619ec2ee8aa1014216e40ae836482db1dec3c187850a9e067450c8ab3155e07c4550816d202507c60e487430e8a0bd4523840715160a14179862b04be157c2dc87d902c20b0c0f88a6d03f62aa4387837b152e232453e865507be51920fdc6512942218444283771f5e2324b138a7c83e3072412f94630ffe07248178a9682db1d643bd87830f0a153c0ce8a1903921d0c55982f5148e003c557862b04be1ba4051929303e229b4296816d0b520a0c38a8585014209d46638161152e206c1ee89710fa105b6557825f014605b4342817988be106a0b6c74505ea291c203816c813f1dec3c18785155e153c0ce8a1904be18ac00781fb02f20b6a007c6e901461d1437985671ffa123c15d841d013e003a0fdc7830ef62acc3c28aaf0a9e1d1436c86d7148e2a8480981f1080e05a20cec6e915662abc5858961066206720bccab3155e05e4199867b154216e40fd92be82f32acc557874514b60cd45238405080e286454b81c906ba028432b8341124e4afc1b386af0b72202c403817908022a8453e900b14d90d7654b8ab305061c6444c8169061d0cd65598a5b155e0a5c38682832bae4afc44d85fb1e6a0e044be43339566291c17a8aaf2b8228641ae825f154219045578a190c562acc52386d90dd21d1414683d70ace0b6c3878121092207ec95f85a921ce16141c59289247216920fdc6550cae07ec53e42db95662abcb318aa90ca24afa0ceca4705ea1b640518a5b0e1a1d0c1408283033a2aa42b094f70dee224444d84870fce239a0cec33501460ccc3878ffd091e54dc02e82db03390cce91f8f13079224d405189071eee10ec20d42838b5248fcb3141f18ef6028c3ac87570a9e1e143c18745066626b49498a1914b629b431587430392101c2b381f10b52598c2c2923f02c22a5c050881b07ba195c1a085f70fa225c43ff951883e31d1452d8407052e07c40b6c88502da220a0f8ca5b039218ac12f94a1155226dc54b84870702271a0b6c85b15160724315825f124224742b58f350fa607b40f886a505061c6438b82f709ee47fc0b641f38a522a2c0f9877f150907ce2958529151629342ff8a870a9a10bc0f98a0a8a9b14ac2ff8a870a52293454486272752177c45787e910b615322ffc5290efa2a2a295c5290ef62a2a03fc52b0cd211bc1f0807f0c7622822efc6271152490c3a990a914722a042ef85ff1415177e45490a91502189c3a987d104be07240f681610bbd17fe0bd85df9e7a297c2908a7e885f2a24545837f115e22a43f4885b0bfe2934217854d9516177c34e854d147110be1bf878b11060284a77842f15051a76a5c852d14fe0d0c4dc45df95161c2c54486d5000a50ac17a8281014253dc14f835b150603cc78985df275a2c5a2ffca8906fe1e2c44188af10b61b5431381d729fa0d5c2088a3914de0bd432a94f7150651042f0d4f1014110be33687070bc202820f9c70b0142072c1a087430cf2079c13a81f3085e2a0c2f0c85f0ef62a22217c62b04ba54bca5041f38c56097432b86730cda1dcc3b88a6f150632e475a85b103e610bca3244318a52450419f8431117e059cb004431886214a44af8a810c4a0cb4143874910c60bfc3828f2f00c627cc05044318a52257c540862522820cfc19682870ebe2a1c2b384308a532934a1d8a7e89871e1c5578783156a185c0358a5a88ff1b5417a90a909aa22bc1bb87e910b612dcaeb80f30d55103e2478601259e125a201d5d722023c821fbc63f0a1e142c2ad826f0d390e3e13481d32ab10d96442825a86bb2abc559882d14310bbe33881dd06aa065c81541798e820f7c0bc42eb8b7226d2174c5332c490b9e50182f51429086e1ab821a847f124c14a8120847328ec5068f111525086e2ea8056840f075ca4c944d098606020ffc28d23920d544b6943328fa01d47f4939705ce444c17441d58a9e260a0e1c3e107ed0576197828712e904b651982ef14990396b11877d025a03945b9861b16e904b63be877b16f21dec52c80e5a9721514526852d210a293a062c65b29ba071444e40a98fc2436204fc1290385012e29495c107da02a40198129033900ce96d86490e8a0cc4019804b025a03bc07086cc8097) (ReplayFast.packedGroup 6 0x37c1c883951512140425941d5812a017c020819d0e8e0fb40ea81eb150e1c24280848f09da09342ac849683d714f421f950283ab1d7c32a86290b621bdc36a80df29b20e441ca888510b62b3c27a92a9096610bc50540df8c5216c406f948b29b106760ce92d9154a2a9c36a82bb12121484547419d833a0aec32a81d5154a014455341d58e0e19b4928833f04ba072c3a183db0caa18a4807823111061ffcaa7419d94b2295c07286d5014224242908a4e81bb010c50a40418dd2149c3c1805f012a0104007874b0caa18a4021804d142a22fc4f3886314ae57a433e85a90d422a9437d92b30339010602f83db0caa025431481eb001e013402088bf117a028443788630fd2403c33e82610b5216c42e081d503f6258406e829da47e28fa06ec6f50db20bd4140896501ba0a7a0fdc04d117e218c0218283142107ae02f8095001e19543148043009a22fc43195e9201e19f405082570b5216c40f58a05084a28420f5c9e72c2907a688a8f911f8505b62aa84dc813f28340218a9680bf027c53d81eb02da29f402f816d013e29ec53e896103d228da0b6c09f14f61d7c007409f8c52027c53c816d03f629f414e8657057752e4050429d813e29e415d85b9053a29ca15dc095013e29e4314867d11061e2c790429d812a027c53c86d52552282431485a90b62460453a8a37248622c4119c863050507ee36a86530dea0d7c021804d045658442dc8a09117e28dc5258a73065a075c946409f813e14143be8a7d02da02541f68043009a08ac50488bf146e218c37880e90b52460424783fd0a9e2d0204fc77d14fa194c04f8a6e82db14b404a8a71003229f40b6854514dd05b6290903d20e621443c686dd0db6208c4598a3714e60ffc1bb915b10fe282204ac09508c207ec53e816d0efa08ca04ac46114e2118404a8a6f1152400cafe816c812b11840fd8a7d02da0fb438485450a0229c429085592c46123c20780a106d20252119ca790daa5944538422b8066490a0fdc46102da18a402688bb0f161edc3a9416d88c229ec0b681eb8f0629e20b6c46114f605b451b800f03d31bd4021804d141222f43f4885b2bae16a42dc8a730dce49ac0b0829d0da2292a0b6c46114f6003c2308a7b12c2017e02f8a08813f1ef4538403391521e2c78b8032809b00cc7ef804d014207a41a586531fde3ee437e809f02d907a61a58fef009a194c3b380a10ebe08ac2b4404d83d201344c891a483d3551c37e834925da00cc3c58043150e282c21887831472490c544404d8ca651a41a48fef25da469429681fb036100ce0f5804d057614b40f488830086194c3af834b28d24bb47f78233014254ac3148627006508ce29f8427043e05b4035888e83d70aec0f488830ca608cc141834b03d50aee1a596008467189c31480430ebe14b415d853500650136329804d04660d143b3852d03d2220c021875f03d60a0c314862705763d6c019ca0d14c200cc54a42bb941229740198a7a850719f4a9586a68467577c525404d809a194ca34865303e21d9c2968fef25da2a3c0fdca9300160e841e1940a809b194c0f986fd009907c63af838083d73fbc53a8f5b151d07a6329834b2bbe51a43b48a7f14e2194c1a587670a5a3fbc22f81b10016137a0eac599247e24020d7c50d0dc90676549878315290136a6381e91f71010e0ce86530ebe0d2c021880705063c5c7dc87690ace1e0c54440438696067412f875f03e2010c544836705e6013434f81690b1501360ce805f150e01342d491d50da61434ae840438696194c3b4804d00be010c1a586530ed222ec3c588bf10de1f5c315825f0dfa14fc03083bf248642a41b381eb035e0be43f988330b8e406a021c8bb1e6a22fc43187df0fae07c41a5819d009a16a402f825f03ce2464558804303aa296411982bb2ba21b94370833d148a2a7c79781fa85771d242164233851a1c1417689e1030a0d5443e80a083e31e0c1a5819d0ca602e47dc88bf0fae07c437886e7046507c602f819d01720134543853f0b5207c418a86a103da22b453c8185246d08ce02f8a9d009a0c542d48a43247e07ee3e680a083e3017c1a58653033a02e47dc88bf10c624443eb88bb1e6a010c52b804d0b52079c33c8fb50c8219ec199419d809a16a402f81e70ca619e40ce834b03e216347f788bf1176230c3eb886f10c63cd440685991f6e010c22f81fb04660aec18a8a570cf63ed432086e70667058411282db83fe028215dc05f033a0d2c0f88fef0ca622fc4318fb708be07ec3c18233956229ec105c5430d7507ee329834b03e23fbc45f88631f6e21bc2cc88c3101a22ec3c587d7009a16cc2da819d0b52017c315825f0e96425c43f81eb06ce1b4c1798b3b0ac60fb420a41f18696067402685a900be097c32981fb041608cc0f8854305060d9c17986bb0ac6117c36992a88507194c40488070f163c5cb239130846701342d4805f033a1e0c0fd420b846606741058a4a8467017c02685a9033a07ec32989470f0607c2105c05f009a16a40ce806b03f729e48d68aa483e329ec8d68aa6833b067405081edabbe3e648dc419d833a01342d4923f04be0d2caef88bb11861e2c406878303aa158c36986e122622a7c2d58aa683ab0bcc1b3419d809a16a491f805f0ca60c540ce8ab1128e593452b419d809a16a491f83150c821b9c02f891103ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3460e28745148a03440f88a3481a327440e287450e92187430480d103120ce4050826904e506260e2874914662744a5887450c3a182435b8189148a01a452382730406088c316869724d628f2139c37708de29143349407042a16a42bf84d514790716068866900d2291c3c28a4503e228d41b883e10f0e0f3415781c5148628cc05086f50daa0d1433082230ec618b444c8667147907c60c88a3b00d2291c37a87c881a303440c8c787148503463c28a450daa01a45238a0308e61e1452280d11476064451a95cf1472150c0c9c5010835064631e90bb23de210a068c7871486034445d878b281d034651d8069148e54dc51c8531212a470c33080a1147601a452387871486421451a83e107ea07c2025c0430096280a05fd24f097212dc16085a080d301a43be8a4280d301a43bf8a4080d3034451c80690a6628ea034c77b148a153c3af8713017e034451c80690a8e28ec8428a352016064404040698ef6291436a854f0ebe1c4c05f80d114721d1c51b80410caa1acc51a92eb147e280c383866d03261dd451d83a1146601a40f28293147a09cc26d86ed0241064e3bd8a45146e034451c86b3147e19b451d83a11ff628ca068c0d10e121d7c3bd877d0efe151402e854f148a290428080bf091e103c25d84b7032325e451e40d18efe1dec51d80d1146a29142908a410c521d7c0cf8a33274e028432b825d0efa290c05f85ba81a31dec51d8549067e2914b038a3302460ab45019621201628f205fca430b5216c405f829d014102fe2d48a47148616c451f87070cda168c2dc8a3d0e8e087c0c986450322065486492dd0dda0e1c51a8041017e0fa428a817f01a1064e52185b1147e16a452387070cda16e451e825d140656a40e3862b148a4ea435f88b080d3064c5238a4300d222c443784048327291c05081930cda10244418fdf051a0d5c7fd852d001e15142a38325147228dc51d811f294510263128a430b7254c20c9c625148616e45238193110a54c20c9ca3f0dae3ebc42d8aff29fd01a63128a47148619d479791c900d2064c9d48a450eb21d5c23c827900ad10160348185032e53fc51f43fd94d6010455643ef8b4e50dc2d143db814214bc32e43cb8de20c7402343c9818e19a411d43c39ef6076423b82ec85df1ff417743a18a6e185a1cac54307850e2e388840886cb007424e435f8d26116a110c6bd04410d763a48b188523187434c423f8e9208fa102c2910056039c4fa400b9fda0e840058204866f187c364433586aa133a07ad05501e907f60fe844c811344ec04443338d6a1932189c525071a438c3219135089d0ab63258747095a0ad42a3855929650a662808600850711142148699066d096e0dd873705623e7a120c3f9137e4f3c417826108d508d6037810113ee3d7a119c6430dda0e3489a90c907c2108c80f89d101a63d7c1e98235004e17a42889515020212da118c95b277d08b633c83ca844b123c24b42218d860ab423141fb826a04fc6cd41eb81660aea0cec703091e160c1b492ce831f1b8c3a48703091e0adc2818583222a08fc1b4818f259e43d41c6838900ea27242f2950e81cb4bfc89840a98152503a068c70f0522048205fd47f0e620a6204ac225111a096a028c6550daa189c02880bf2c7a22c441588630cfa16a42d880952552284205fd2a91431014632a86d50c4e014406880bf0b5216e4a8d40d18caa189c06885a90b6216e48c08a99275222c4415809481a3195436a8627017d017e42d88170de25614367897480a3195436a862700be014405fc95d0cf901462d885a907be195436a805101420a7492188b1048220ac12b8513017d014632a8050812b0f7ca9983910a6e10ca02fc7130c4e19e4523924311622dbc43182832cc50106314809500be195402080df01a203940ce8ab3152e1b542909651082622c41198aa8833b19543148fe515261b5437a835f0456027cb0885b9147612bc52740e58caa18a455a8ab1152a1bd4af988bf10c619f42d88283154d03462a7819d0082037c0728ab5012a0fb40f581fb0e06034480a41fb86ee2a2c54b83ff104257f20f5c50d0082037c0728ab50dc6445454581d58c362a5a0cec0e501be017c2a5852d09862a5a072c04100be0f6c32a80950c520394381848f033a3f940ea822b009a28ec45f83691056293c21b81330ff507562a0805e833b067429a8a94833b1c0c28686e30caa013445f882b10c610cc21b958f072216a41fe8fc32bce107c16889ca81cb010402f809503aa06745448fcd252a22fc55388630e0208b433880e483ab037c15e419d80be02543828fe514fe3f947e69295117e2a3c43180e90b5219541ed882b08660e4489280e5abd2028206fc77d01ca010455880df0a5a017c04a81d50142151454381eb104e3f7c0ce41eb8a5a0f6c32a843307220e547898aa483ab07542a28a8683ab1cf429683db0caa18a40ea8aa510f20e542198829104a3ebc4408fab04421a0a0eac52d0e0e19b41168851033b40f454940e581be010402f8095033a02840ea852d07b6039455383130a8a2a22072c6750a5a0f6c383822d10a2151454a8a8905d203920eac09500be14b41ed86550c52151479088b1115220ac4319003086619f41c885a90b6254cc54195fd151d03964b680e4833b037c296843f00bd037e020805f012a06740ea8ab10dee) (ReplayFast.packedGroup 6 0x55c238821325e20db4a8783291c7a08a47ff88ec82af075c00580a30206543c194955703ee4bc4109959b237623b2081c1d725e2084c0ad832306520b44797828b1b11002e3a480a325e2084c0de83d303ae555c2f2870103ee509439481030d9e0ca419083230e6a055c46386cf02be002cacd837882bf04042ba82bd13b9055e3a480a325e2084c0de83d303ae555c2f2870103ee137439481030d9e1cd41b682c70b3e16f40af82ed06024f6c25b4103837a1d241b48620814750940eb955706ba1e22044c31526722aaa043cd3302723512040d1d9011650cc07085d880a3022450c80510efe284a028c089143214943bd8a1700a228243be85470102402c50a83771656283a028c08914321dec50b84270206021c86485a9125a1bb40448a19000a14941c684b5092616b44fc8f3d084e019c336913307de28540ab8051030e5642043c1030112286421380870e0e028a043c0871259028e0448a1902060014507877b142e05e4051877d1429028e2dc806707be028c0448a190a4a1d2c028860f08fe117c502803306d20dd43ba832710e625e420c417980ce022450c8103000a1df43bd8a15142e05e4028410381122864292848f21ca14043bd8a0f0efa285c50a85b908fe0a2401940a380ce028c29b8a08814714b4033846d0a66064c505408980ce14e40448a130a4a028c50b8999031e43242d48103142a402c8998a0914221b7c8728a0a820743242d48f3d071a194c37a95630daa22fc45e886310b619f438b912908be13d424990e3083212dc0c3823502e6040a0c7c0a3142e283c36d8089142607c402640a3831e283c05186d70f062852051c52500ce0224509818f01460a3c50786e90e96194c46888d307da1e0c50a95630b0e16e4b079051117e0ddc1dc8863222a19f40d58a0b271a2cec42c85232ba9063e96d8525031e28448998a15033a1b6401980a3252506760448a13031e28448998a152ac622f442d86f5219216a496d852520a21c5c27a929305cd063e86485a91e7a0e3437480890a4a163411987331412445436f8a0a8113019c292818f0112283c94e90c92b4628542d48a110cb2067450b848100660b9c4b5419d8a4a0224507838d13a2282494e8a150dea568c50890c90b52019c0c786d52a221b7c45e8a0b10b6123c89440898a4a019c0c787870111063e296853521762822044ca15011228148c68785142d0226292818f141227441c4838306ee210ca58866907c2285437a856b0c7a1d241fa8155069e022405081e106ea0d7c038866100621d8434a8295117e16a42f3859b20f2048488686e90c5a285a0c7c65f142a15ac3c28a170486389a03fc631103d019e03f8a9700ce1dec54a40d1a5120fba033c0671522063c5498a0d033a1b5412f92eb05d603420cec067152201fc54b86570caa0284b0f8a7083231b8c381819d03d1063e0338a910efa027a0bac38d1e7a05cc25b82d90202173a03fc0671522010c5064067941a149431e817507c211bc85d94b121c614b404b8a8d0efe2a5c0338a930f022a5436d9131251622a40508f171eaa070cb1d8a4e80cf1c4c506817508de14941f090e3151a18c485d852d0c7a01fc0338a4f0472070c050406788de0f848718a8d0c7a01fc52789ad00ce389c54a407f8dae46341a28a950c324b6c83c807e82eb05d43c28a9482eb283431a8a710efe2a5c32f8787152615a471340d18b5243245464069880e00ca033c7490ca6198432c865f152202845478a710c7a3dc2025c6f113f2192c37891390096076428a80ff0bb1012e3259139042a08640ba80a5014e05fc24a40338066019c3c28a410082012c51a406780aa28cc0198a37147601a45238a4509d2132c5018fe5113222a42a78a35215228f487280450ace290c36a8666809701a40258a4680ab019c52180550f06291202ac28d147606445208069148e00cc51b874b00ce290c068818f014207743a483df056e28e4a6380551176047c3c58329067a131c0228a3c83230644033c0d1031e02840198a37147601a452386f52be622fc45d886f0f1607145228203148219aca078a0304d256f42d4842500ce259c51f4203806628dc0348a470dea28ec0e28a450daa57cc0f8c6ad117507160e283d71471071651d8069148e1bd40198a372be622ec7ef818f014214d41ef9507144103460348a47147600cc51b8a35008229047f280d0831f28ec0198a3700d2291c0c78a45038a0f7c32f91111fc628e4316964d147907160c78a451476148451a8069148e00cc51b83491eb622fc45d88630f1607145208bc50b5243242638a3c838b00cc51b8a3b00d2291c1a4818f148a3d6c45d878b117a216c2908a350a3e1e1c52186f50daa503c5018667215228f20c7c069148e00cc51b818f0a3e57040f68a02831f01a45238349006628dc51d85f91eb61f7c45d8fdf283e047c34591b9140503463c28a448067153c0348a4701a229040e28a33006629140218a030c921e4c0eb87830662279c51e8a430d7a1a248d7403381a229040348a470ca628ec31381f10066146c51c4033947607c40198521146a1d2c0e28a3301a201a40c7878883e3071451980d1148201a4523865314761b6c36a8a3d1486402c51a80190f7a14b451c812b833a04aa019c0d1148201a452380332ad5071651d80692876291a0c4d1e30099)) (q (ReplayFast.packedGroup 6 0x1b6a5c91c92a12006c2a38b6b21bd00fe5c694a51cb9006e00d877d26760a34208803f018e437c1ac403f80361dec1468357064a006c3be877f00da40941ab803f0ee23ecc2a2855108220a34385933b26ae596c25f8931036a045c0428f2b032a015e385874722424464a9985790af60e9c02b832106de00c2042c54f096d01b601f87710a8a154c2a8877f0efa006c208828d0e164cec9ab83570a9e1d1c0eb942506564edc7ed90df2cb612fc1d18931030a01b412b91cb10d200444b68b7d01264fec438832108321b4c1bb81f9010a04bc2e6842101223934a3b89d313ae0aa46cb409195322184552408595462a4453b84bd150901b62a2877d26ae1dfc208828d06ae075c1958fdb07461c2c25f933b21be0a4c3b887470f62523c88c89b113aa2df201fc01b006e1df41ab8f0f0c2a181492894b929360a34385820526764d5c0939433010a27d4a90931f007d00de00d947b0ef60cf200dc06d006e006c03ed4b9082243ba039c28700f9006e03680bd006e0a1c1ab877f0e8e01cc00d807d849a0b0a00dc35724a24504378877f0efa1d1cb2d82d529723c3c01782fb04ea181420d8f291ec2006a039d4b9228203b2036c0bd006e0d5c8a086f1052e1dfc2a7877b0efa1d1c2a985470eda15143b8832101b63e347ed812723b201f404280f701da024412a81b304fa01cc1d1806d276e02de5808139033501b638f8073043e11944b68871016e04444e980f90f6604ec03641119bae36b46e78aed1aed02de21089d301f21eb43d987ab0f4a02dc60f8139085503de126965b08c903b613a83db07e5036e3b68152817b00dc143835722821bc43bf854f0efa1d1c05e92510cda1c1cb158f652c5215441908279244a3e340aa82b90b0212da05ec357006e012442e80bd0eda15140108368817b21748e38f8d0562174a024d4b906ae45043bf81dd0cea52340b9945b0572153c2a8876d06d209e425b85810749006e05083db0112006a01bc357050e0cac1ac91410de21dfc3a380370822450a01bc2750162270c20f81fb07b63a6201ac035006e2ad454a943b14b100de01a8a9514d60f7452c8b770e8e1dfc3be8aad07fa105412985470252048c01b80a10cae072ca158033080e07cc29982e918f23e9201bc77f2c3e0ff201ac0350a42292401b877f0efa00ec53384150daa4ea4454830f069a14b415d4037806a14840cc8a6c806b29845278633068600d454b8223014200dc3c384150dea1b549d490972c2222a4547865f1e2e29c48e1900102d100de54b8a610c662a440f18789009a08ac04f8677117600cc0e9878b0e9e42a434f8a8d157246040bd8645151e16a4b2482ab030a095c05e82172622093a01ac77f1522078c2a3867303d500be26886c4805b00bc0168eed06c20d8c770876b1d8500b6017802d1c1600d401b80331c920b444d382011696067473581331bc500d6017802d1c163b0c4ed82a7059e3c2c74a81ad006900de08281be805f34740178ee113b60d8477681bf0de20b8c16f82d707165222017c6f1005a34741588e85005e3b0c01b8eed0b7e04ec72482cd09a24ec201bc2d1023500be1588e8505f60bfc705829706c6069477682d1059e392474a80db005e00d4785402f87aa47943da80f6805b01240768ee106c23bb44ed8ee91a3a00bc01b87230e1e0b8415c8e951d0a00b4785869704ed03b677482b30065012614b8037a16e39ac96781311c9100b601b83611dda0bcc4ed8ee9034203b40f880d5094e12ac0168d6d00923c22076cee11cd603b417c83611dd21c547768f0716623474171802e81db053c3f787f10fee1f143df88490262062c9cc840b1c9216342c785af0ada3c0c77d8f890982136427e8f0680932fb49e78efa806b16a401a80ed1e0e0f0402440ed8b5200d4076804997da1ebc024829701f1012602487c11c9103b612d8e850b5234741dd8efb093212a4076829700920c7438e40ed829e03e491187ad0b5e4872024c2d51d2a3c2c0c2804902220f041da83bb1e0e3c0c77d84d9046101260d1804901d9044608982d51d2a0c2481182d103763b0c77682271d0903b601a87130e6e4d54783402d9a3a00b411081f71e0e0ee41d98efb1e06256c1bd402d8222046478383b907663bec781802d0d861b3c18d84ed22423e24a06866f01d900b608c8f0707663c0c1dc8efb06d60f0478583ad1a3a00b410193c506f5080e08c8f0707663c0c1dc8efb07823c2c03a83ad1a3a080c2f4402d81c200b47c882038b360dea016c669005907de7b686f11a3a08841d6849b095600bc77d83bb075e3c2c781827109ae166c1d484f3281a3d3c39641f1a76e39dc4ed41bf83e22cc208dce49037e046c1678e9504063c2c1ea81f68407053c724803727423c0c1e381f7934204e46f141f19c921c7409c80d51bc5018e391873700c507a609e8d3c83c729840208a9083b3010455740ad8e0e1d1c1ad8f13032e48fca688b130666219c10780ac838b1b8c21e870508aa1cea0e1c749218e033c1d583c883731d241e881e3006106760dc91e8831f0bec17e807a82f30f8c2ba844f155e0104536415f891e09420add01b0982211427c41579ff6245c2e9410385be3ce2051c0a50709002e005850d0145002e20d800b01461d24081950f056e028c005821325e2055c37282c682af028c005810303ae) (q (ReplayFast.packedGroup 6 0xc92092c00f0829048e00789148093003c024411d801e0cea08dc00f1561045e0078a948227003c50b4111801e2a22086c00f14b1040e0078aa681f3003c53d40f7801e29aa076c00f1559038e007891881bf003c55a40dd801e2a7a06dc0db026e07a206dcd4b0262353a068c00f0671031e0638143026e3982063cee7026a398a023c2d127b6011a05ece4501763f6c0a08d8b01163d9c0bb80bd093e11c4236855b22d902f6722855d0a0200140b4405b80b61c7a05bc68d0d260e9a059c65f25f251a2033c6ed00cd02b652e804114ed024e16b948881230724817408990c627a4a72404f8c6e013a042c051140d01f614184b080eb09e44bb83ca80bf017c545406d801e0cf2034c5610cb21002033cf3d29b6034202fc043141500fe55e896d15dd00e65368043140d003e007878300721e1455580dd16160cc43c186070073153c01f95a50072017c3c28a1280bf153c01f90130072019c034834525da283c2dc828f117a0c2c37a805f00d901a62a7803f2b49019e2a7803f2b4a153c01f90130072283c034834b00ce01b2034c54f007e404c01c8a0f051e1bc43ae860d0dea0a144d9956325da4aec568403f8a9e1d6401f89ad00722584502803f12c200e4032d43b141900fe03480650f0a00fc52a406580d21d5c2a7803306961b6417a84c9102209742d485b108b20192036ca0f051e1b5c2dc857706964bb4940872f285e201445f88bb04c20bd483c8f35158e24a42b885890f86073c0b58151061901a63ab80390f0a153c3c189e706961d5c3ac8a1300ce283c50182f50992097416d4067a5da22f442d88bf10de41e437a86d70c4a16e4940872f285e575c2b88257077a21b455b842529fe2b2a01cc0430f0a00fc01c80430f0a295201cc0430f0a153c3c18067007225b45514039814200e4788803280730a340f386f5098a26b419786eb0c0a188c19f803900d2222c2d48aa30e1e168cb1486ca80d31bd4aa391c30a722ca201cc1e7165a2f6401c870f030a58a42d385a328c24b32033c0430dea1e142a787830b1a19640338069098a26b43758623067e3ee445e8a9b01120572034c0331e220282033c0430f0a1e0c2ee8f2f0eae1d640f381ff0696290454d82f523e90196b0a80a080430a144db8f13032e13c4010405d863a0b3c164896302fd015e549903d156101260028788807f00141858146806f1b543a185ef1eae4ea200bc521033d00460918533029222a49d485f5007d001638580110efe1dec3be8747000a13042a294b901420d1c00b8a5914ae2954a13812c802f00142a294b901420d1c385877f0a9e1dec3be8747002e00dc3d38068806f1404247840700ba00cc11282c5112a006e3168a9a802f2ac45568407285600ca002c0110efe1dec3be81f30036001400b8ab1155a2a54a5b85b10a6605140248a7a802f004400d800502520d0c0f9877f0ef61df401b8289090e015c3ba835b0142072c00b91b5024614cc0a48f5d1cc6200c4548035067617cc85495fb1e7e2a7202bc3430e164eb4010818500ae12f40a48a7914ee22a41bf405795262a443598a70806f0d0c385833900661f54435803701420d6c730812315262a44abd93ad14e100de36e82810dfe038c00b40058ef61dfc3be854f002207cc00d8037155a00145538a95296e1224289804907fa29ecb2b80a1297250e405686ed13f1012600881290efe153c3bd8547297239bc050803504ba0ab48044037868600dc2a38673297202840e580b315562a4409184890a2657ec01fc5f3100500de01b8aab14ee1b54548834302921224a9a88a92af100de01b80df14ba0e840f14037806e1b5453c83a1152500de3138343069a58f405088b111520d6c431814914e2019c547865510ad006e00881f30e161dfc2a7877b0efa296452b8a5502c61b54002801b14a619b401b8a4b01be29244fc943907de02840c280b5068e097411786ad0fb900de00d80110ef629643be8a570daa1dfc52a85472972293c05085132b66097452482ad0676401a00dc0110ef629643be8a570daa1cf4471877f14aa238432886b30b62292c97585470ce6281409282ad0069005e5488065152500463bd854f06ae006c179803709460a343bf877d0e8e0044928866d0aa200fc19280e723763f6c9128b7d00ee005c19181552232191419e403f8e8e128c12685d3032a104438586f1086a01dc10d866d00ae12da008c77b06ae006c17980370ba6128c146870b0e8e01b43b8801100e62174024835880230a3419280e7007e47645be90f32186004419e406d8ef60d5c00d82f3006e174c251870b2972526c01fd1bb00ea3caa01bc5d309461d1ca848545021a093414992511ff6526ca3d922502ae217430285c30366085c232401b80da0d5c03e9251007e006ca5c803703ae1c2c2e98ffb10ba181404281b31e550216a1485c3042d00de01b807d80fa472401f877106ae01f40ee82551f66154400d877f0e8e02142f18093023a039c0488102812700fc1ab854500364f6c05b409196fa0042042c01b0a8a2d8a03ec5530aa200fc00d83570efe153c0368545016e46ec03b91cb0b8601f409f83631b6901f66e08ed71da63b5474c83bd1aba0fe417282411da23b3c1b5801680db00fc00d835703f639740998dc0807f006c1ab806d00fa151c2a2887b21de00fa03ec07d2935) (ReplayFast.packedGroup 6 0x4345598149154218b428495fa821b028430380970dea0d0455f83111176025c11186330ae6025c1a0808980ca50ec3c587d5215200cc79f8a8c80cb001404b808900ca2862044c089012e0e0418388bb0f0e001ca1d84e911563fbc0f98a7101d354dc54740898c6a025c0a38949013e067c0448034812f05440a780970f0e295204bc097149603a40f98fcd11761e2c0218a05012e0104524810d029e011408e40e9821a025c0a7878714aa0104524877d14b6439452892f90099025e0a9814f0efa296c08680e903e6025c20d87870a5a295452795ed003222ec524878b201604720a9c50d029d03a60a7820b012f053c3be8a5b02c6043422f847308ea11c452a809703e61414381822b009a00cc45f830510c61cec2d480e8812f053c3be8a5b08e62954329810d08da025c5244151800a296a0a7c00514b6293c52b86f5021a1b5429c946b015222f445d8fbd140a216c3c58a49028a04768548a5081b3029c03d40978f7a293a048c6ed071a099426d84b4811f1f5445d839b206a3cca028ca0d022614840424017818643bc195401186aa0282003c0df15661b54024854f152e005c53686330a420044ad9819f1516296c3a48007044a0934599400781be18cc290819f14b61b54ad98a8b2ca222a480188b110560f742a7852d0a86146453e811f0e2259348e48aa10142001cae684d280232a5c2808010802f153c06f80510a024394550808f00661bc488a837709aa005cb32408f80a2439455080df15664a9400b8aa8800f1d2406f84e5000e09342718033096e4a941bb84d5162a2aa2028ca9700232a2c55984c101be023c02888a91eaa0474559854f0092037c36a95a31542157c31680111432037c0488a5b12da02849458603012e52c453e4011823a0124ad18aa100a222c441586650e1e122455980df01b248fc6aa80a107220d1c269801114fa0f3452d411d823a22c4028411d9552012406f8ab30daa21bc08e814f14fa56bc45c929b14d9053e06f84c12016023a08ec86f20f22aa455984c10a9e037c36a8aa12cca18b4b13856f14fa0ddc4e8808f94da05a484240519566037ca0790a91432053c550401780a2101c1c98a5b011e24bc284815118da005c08e4151952e037c87281512c3a2a82047c48f02a90146247815500a2296c1a180330502023c06f86dd0262568c55085092ad90146047803301be59344b6806b154202845598347284e0bd45818aaf1126095c33295bd01b20142047c0330982037c536815314b61d24b26896d00d62a840508ab3068e509c17a8aaf112619941ce8a1902ca18fc9e385012a6e0d9453e808f219612dc05a8a9721ea14846e1415382a600ca0aac713015d054e1a182810616037c53686330dba142488e4151a31615a41874017891e1bc406f8149154218b40a88a6d002e037a0a4c0df029200cc79f895f14da296c3198017802e2a5a0a4c14f15162acc06f81490b524394536840315661bdc55485c90091052606f86ed091e43245368f21115e1fa40a4815184a2296a0a7ca9701be053c0198ab302a216a4864861b14d9054617a80df0dda1be436a95d70806226c53687e7071a3cf4292826502c2136c15180f30589053e06f8f3f03aa29b20a4d181161a1ae401941458a4a199a044c25f01be147c0a288b110c6052455086db029602242fd8fd482972a842d485b9020d052606f86272192402c2d494e914f9051606f940f248642a45598033154214340ba414387ba14844f28638827f2a8406cc0d900922abc38980210277034405740d98f0e2acc06f86db0b52153c85484d5115e0ddc3f4885b01b2140488a84b70de203cc01995d705ea1aaa06ccab30b52037c85488af10b622c483c945502c221bc26a83770d2e2a2c2b38acf2bae13d401982d90de212d436384910a2a5564245803128a24f0c0ed8185155208f4050402181be1b6c2d486f10cf201243898735015e121c36386cf091e124c4208a8b152e1284080813f1432036452d813b21520cfc1a088b1240a0284010886f030a1654554413f81be18b436d854f04be44c497584d5116217ec3eb8863011207bca4386848277037c52d90a9029222a206cc0df0a9e052ca5381bd02de047c0bc80d911b629b2083cab3015e06bc068ca97091e2a2c249850d0f0e2abc06f854f00661b7492188b11046034493f82f321ea12dc1bb81071542432453683ff20e6117c296841a820f037c92188b120f21b747468aa9247e1782068caaf01be1b0436786c70dc616a439a81070142034455084d506ee12dc967868708c5034606f85a9020e028492188b110c621bc36e848f15161b3c36386270b962aa432888b90f9619fc2c98a7d1432095c0c2867712c619140ef817e815f037c5598787155e189c28686e30a9e0a6c25a80f306ee04ec01992cf0dba490c45888af10c61fa438280af14b60344140829f05420bcc0b0873b0b52135455083870af2172c2ed8aa90ca21f2c33f8a1904ae0f0c10a413b9566153c28686e3096a0ddc06f8787155e189c09d85a90e420da452d84d515420e3454b8035033d04ee0d78ab282732acc536878703b1007e1408351241e1f5415f86f511760e5400f8ba4826b0a14382837b0b21030e0ee914280af030c2f88e62801f003c02b4035801e00d2098c00f0f1104be00783fc825b003c1334129801e)))) (q (q (ReplayFast.packedGroup 6 0x170c09380fd027e15a453880f913f6297205ec9bb027a02f2045c28d03ae0caca198f3900ea1d2415a808b024e0384073801f000202240af855d07e2005c3098597011205d441a8152816f184c0448749056a01d40eb90cb01d6055c10b94090201005e0eb87490252036400b4099a87e153ca2681d7286a1d2404480d303ae051c0fe80cb00ea22dca04815104f21d2418f812103ae051c9eb859680eb075c196801f00ea051c04c88c7294e075c1968f8d0de21d24439831c813301d4196801f03ae051c9eb94a680eb007ca538749013202dc0a881d7065a3e34a538749286601d20bac50b0a1e04720b9c043022505c6286841a82df01b479740fb90561f7c07d80ad072243fc006416b961e0e3408c400da136003205bc0b700190596283800c82c706e4006415f83860032098c679026105761e4800c82af5764006412f8cf204ba0aad5590019054e1fb800c82a305940064015802a00320a7c67904d5052e22b800c82930cdc0064147aaae003209fc469001904ee305800c82731bbc006413786be0032096c44b001904a6221800c823b09bc006411993a20032086c2cb0019041e1fa800c820356f400640ff9142003207ec3d1001903eeab7800c81eb210c00640ed9e960032072d4b1001903661be800c81a7513c00640d186e20032065d407001902be820800c815b172400640a58f0e0032051c69100190266346800c812f19ac00640918cd20032047c6650019022631f800c80e718f400640678d360032032c47b00190166237800c80ab11cc00640498daa1b745214045873e2d6a01fc133026e36f2013c005020d009629a8818802b192c00a401b8e9201ca001c003024500560148024801b00340028aae801b2a4429c80ed001a299c00a8fbd006a59344558a84801b003400ac0ed15361b6c00d8a910a7200d405990970e9e29dc55188a90ffa3c5c8d280a0801b003400a85251e7a05c426d82c4802b003401f90e51e7a43240de838d0a4a165c25b850d0a1e2b5c2278014801b402c8648027001a0f542928090801b3cf40138171219206f41c686ed0a4a136c25a811901b20032013cf3d219206f401f804521ca105c2928f3d219206f41c685e9004e16b408c8396804f149479e90c9037a05f4013838d00ce00540fa847d1ebd011687280450a761df45ea4045808a432489990e50b5201245788afb15ca2bac02880fc8093012401f805501da18d407686dd2266439486485a900b221ac45d877d00ca2f348168bc880cb03b40328bb9031a2ec2032c8b91f9a2f9202cc6dd25c50126899803f21ca43242d480ed0092294c5a38b7115b22da445c86dd01c9012689980f3007e439486485a91e7a0584076873d009218d40e4805916a62d545ac8b4f0ac2196c45c83df1ed1016631a80f31e7a058436e82810fd901260768acd15f62b9457586dd05020a8482b88b8807f1494011cf3d02e643240de838d0c86008c16284b709260f540c390e30846034c27f40239e7a05cc37680ff0202061c189400b81aa002a00fc6790091006602c8128801328340028a190696002400c80850a7218cc290861b12d21e1c54340198012021429c80190c362baa004c48f003e1bc41288008803f001401186bd00da019404486ed0da627c44548f551e2e090c35a8501091e2864aee9097007e007c56d90d715e5007e37a91c328d614b45688ac9003e13b2032c33f06960d1c03290f3158900fe01f8ae72a6e2bf201fc6f5157e51ac01f4023800a057c011408980d60022032c34b06862b7a020c6db23a9000e00188f8807b0fac136403b8c4e189406e4037a536037201ac0050047002406f80972876045a004c065006e1c4c0048427004600140838139008a04fa018c713000a04ea011c009012e0d1401e8023006608ac04785351521008e004842700ca025c011803115363cfc5338fe503c500c685488a909962a42011c097009a22ec3c583451e6a3c6c0048427008215cc04b804d11760d14044400980ca00f404c800914ee02b4026822b117600cc3c590a90145002604b8099068a00f4004803304560a0436e8681241e07cc37d95371545002601b8099007a019404b850d0a9e002400d82230076028401a81d30cee517c32594b30046029407a80ff0061006e313801a807702643af803d0312051a004c0370a1a026401e80651e7e2ae401a803b03121d4c0048aa281473cfc5394099807a00dc3898065012e028c3be8099155e121405080af020e1b1c06884930042517c0e089971541028e0028a7c81331df4557877d0a3e2a5c2908a6d008a052c94b8979154100f63c38037812e028c053943b14e2025c08e80a7068a11443af8147023a029c04b8541231a50ec5468065021a09a433580a7012e15043fd811f023a1bd446b88bd10b60d14ab88037050200cc228875f01461b540e9821f03ce456c8c0817b0b923e442d4838f159e1c6490b935905ee410406585eb0132061401e85532c9203c413188ff0fc61622051c0a3014f001400340a3823a01940868097068a55c422886f5006e09fc1408033029218fc13484730422153c2d4814f006a52c480f80a706ee0f3ca1d84d5151a517c0c795670ba2028c07d812c829f025c08e83450dea1b5449585ed0cb2463c0b39537036105263af8146823b025c0028610821b001404b80a100ca) (q (ReplayFast.packedGroup 6 0x1374008840d01e6005414d8017060600d200bc035002a1b8c00984dd00221034079924f016217ac168873b0b52029420d845f067e472400b94a7000a00c40b480a12c0222fc431825d0d09005e00885eb0026137420680f3249e0054371843500de02c4168873b0b5200f405284b7000a106c00d806d045a04d41f68161010a025405040158022004c26e8005007a106c00f805500ce0af401a91c9000202840288259007e3962009c011081a03cc2f580b1002600d4002850d0a020004168948905c60b5c03680250dda0564019816912e5004e08a86f1005e0b8c21a4011802614040098011049a137420d84eb08820a62009c0350022093400b849b003200541b4870b0022093401a80170032005424d82b5005212ac2ad85570832004c09280a702d2014415280a901ed00a63918368803314340004017806a106c4e68017286a0044126841b09ba02ec03e80a3000a004c00c801b01ae00aa00dc46d0072014404f85210086037a00cc011049a106c05d807d014600d4104809b06aa14ba008c035008a00440b68019017601f430690c70c0a006c2ad84eb0882028c06b802c80330044022816d218e0a3400c8017025a04ac00f4019a18e139c18088cb08820064014808d20c2092412583c5025a45fc394801e808b064c008401580da015a008c011002a011402b803500da05c40004045802a004401a804524da031c16e82d100660ca43068615048e075c11d800500e205a40be8972808b00d4036800109f61a3c2ae4015802200d44e680171f9e0054194807d0c0a431c01a806d003705b400089b103ca143425b89ab05350056146803480231bc42a78035050e529c008855d002a02940a7802d08ba006c25c804500fa1752022c4b9096e0dbc9fb402d802600ae04d825f00a100562a780110aba431c01a86f109720dd400f812c8023153c01a82870de2004404991c90e1e0b8c1b98015065500462a782b50a1a143c2858035294e02ec06d801300a2004403880cf019a00140b48057062e007c053802b0272034409f8157094a0bbc064402b824a02a40154011806a529c009805101760a1c03d8af501360964008402b805a0fe407b40258d7a1bc43718329000201b200ac6150c3e00548a140178c2a187c06181dd002b0a44229400ba4fe0712003c0a50003002c0008355067e001403a8045023e02842b480070066469445e88bb0fd23f7c00a811b152629e40248fe50166198c1ef8a69153a147c28e86b1099900568d288bb0f16198437a86d900ba005c07c80152ab61aa485485f50be600aa00bc6f5234a23043dd88bb0f163f7c45e885b0cc202d40a682f513020f0401281170262556c35490a909c217d42f98016804b0f7c0128a2109f212348e2405d8cc21592022c28d03ae0ca4005800106aa0cfc0028075003e02240508569014e468c33088bf11761e2c022869f0ace1bd437d811b152629e4552874f21520f7c2fa80fb1539011605385692346230c40688bd10b622fc41580330a9e007c0228123022e046c07180f922ea134c78f82f52bae117c1d884f506ce06b42ae815b0a9501168d188bb0f1622fc3ef866100660124241917b21521aa42fa85f30056049453c8a9d00ca45e412b8f3d041a0432015d1a31186203445e885b1e3e0bd4aeb83670782005c539814514b9005e0d691a3117e20ac3ef8661016a145c21c82370106163c2e24015845603e2005c01f03ae1d24094800b088e02241fd805501a2052c00e842700020a3403a8551002a016c0928017005601741bd804505a61ce202ec0f116be0304233883110260edc2fe402b802a075c005874901120fec00e814b01a21544094801700b604940008075096e00ac376805c8057049403a93c726ae00aa02ec05d0057011439c4017800201d418c81271ece081c0708954802b0004005855100ea4b3c16f801d051a005c0eb874902520f9c0688089002a12dc07e8963278d005e00083550142002c29680a7234a22fc83c866100ea00cc0eb874901120fec094844705be2db417182d1259e15441f3805501a200742a18427067e01dc03c83ad273a043c21a802b16ae1bb409d81810006095c00b8125008a193a00bc1a920e202aa005c01f00aa106c2858005003e015420d809103ae1d240688075051a00041aa800b022a0b8c16f854f0112047404c80cb22be16a400b803d056a0574122815500e205942f389630afa0b5c07e4017822a049428084350da602840538169008a255a005c41b0a9e0224000835500ea1d2400b815d00164cec00981b7024a011617a8032802f00042f5831902ea026200ac49322d9002e18c8749056a002a000c005051a075c19594331fb60004296801d002e007c00385530aa2022405780a1069219848d288bf11821f7c3dd8015008a152c0b1809101c203bc9278b57017e0812022c0a10a5a0a340eb832b1fb650cc08f87490e22150c9fd8151011e27d410281050216053408480b50da629c407c862f14b900560578089051a075c19594331e721d240f383ed01a200542a581270e2209ec07382f1040a1084277808f0b3a003402280cb039a0efc73b809d010d005e000801f051a075c19591d9003a50cc3a48089002e0fec05b4001851a075c1959433000a01d4019811f1e721d24045801f0002001c04480af01420d241a980bd01ce) (ReplayFast.packedGroup 5 0x3c444c5400f8002045c378800b000204440018091000a037c37a8539006a1d24003914d00a622ec28f8fdf14420f7407b807301ca046402c80d1275e04dcb2f81e1029208fc0b1400b834e00d2003c0350006001a000c003006a001c0004009823e0042000c0010016059c01a80170172453400480191f7a22ec3c588bd107622fc00781dd0006025c31a87490e7a503c8988a8714d21a8c08380d1066a0d541ec8a79018a2a9200cc0010016059c0548a92802f000c052400f80060284052800b001200040b380a9001d005609b80fe801f000400581670172469c45d878b1fbe22fc4318661001218d4543800f002e21fc534807f0a3e05ac54e4013914a03d2000c021006a0054005875f0002004c31a8a930daa02a484b80e90ad100560058539006a000c05280010026005437a86fb154a25b4a9b80170141005601a8003014a0004009800b0a72453401a88bb0f163cec0d380328017000c05280a680070014005854f006a000ca538013002a008c0218018802b00d40058003294e00e40058025005a006c30d809e8007002c012802d006a006c08f80270006007c8a0895f067e006400a86fd0081007e0058025005200b200ac9af1519000e0128169003e1434005802d0e26153c01a801b0c4e008c00c86532ba61bf445f88bb20f2218c3c58003002a010c1a584c7002623f48a0804b008e095c06a82ab00c2193c4a283bf03561e62013c02502d2002c016854f003600ac01181830033007c389800b0032009a016ca8b0862017a015c11f004a007c286854f001600d4378802922820cb4023808100b500a601c801b0286027a012c01f004301ac01a401b806a001406f81730016257c01d82870e92000419680630036028400280df009a22fc43189f28037001406f800b295a05ca005c0350036002c0508021004a04440148103022e001406f94c7117e21bc015812f01f257fc01b86de8057001406f8749073203dca8385d6805300d4002802101be009408886fd0016028408b94c70a62122445e883b0669009601a80210016028400d80010e92153c2828025025e064433882af07ca0bba012c0010a8604aa005c035003600043a48033006208ac026825d069222fc45d87df1fbe0a34382800b0bea17cc01d939f120a121c0a081330a3a045a005c03500360004018834904ba0134461880d06ce0bcc14688bf10c61d24a9885a90a1a002a00dc01b004300cc1158031003d006e002817301bd00660108aa0802f07b407c80a914f1005601a8043045600cc196800880270024089401180221d2401a40118026137420d8011081a03cc00a82250b06007c03240158026))) (q (ReplayFast.packedGroup 3 0x3e00080050696037a001c001000a037c1a58002801b593401a40038006003c08f80110002045c01a800501be001c08980550a86007408880190036183430f81dd014219843ce88bf0fbe005406e800d0206013c00980f6801b000400280df0142198400180ad0019005683c800300aa024401a87490002001c089855f0c621b5c20080f7002a039200dc001000a037c37a81170a721d940008007022600d43a4800301a203dc31b8117001e047c00c8055000a037c45f87d700d2040c00d80dd0abe0874200401b81221bb405680ec8033000401a80070226071c0e8400f801e00cc000800501be00d4003811300da) (q (ReplayFast.packedGroup 2 0x282004c0030002001406f811701f21bd4007957511763f7c0058001022e03e41ef800501be14e4088854b00122882005c001022e000c07c800f0016003406e400b800a000406f86f507be55d445f88bb1fbe197c39f80070226157c31888750022002c01a800702dd0046000800501be14e40888fa70031) (ReplayFast.packedGroup 1 0x400180170235000e0008117000603e400280df0dea001c089800f2aea22fc3ef80092372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35528 : (runProg 6 (evenMask 217) (s35528,get4 s35528 0) p35528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u14 := (R u32 (R u16 (R u15 Z761 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35528 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,(R (R Z4751 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1949,Z5998,Z1949,Z1949⟩,⟨(R u53 Z2735 53),(R Z7134 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),(R (R Z4870 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2073 112),Z6350,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2882,Z7546,Z2882,Z2882⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4031 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1429 91),Z5188,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6602,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3027 121),Z7819,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z914,Z4418,Z914,Z914⟩,⟨(R Z1738 u42 42),Z5678,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2605,Z6901,Z2605,Z2605⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1130,(R (R Z4773 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1974,Z6074,Z1974,Z1974⟩,⟨(R u117 Z2752 117),Z7186,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z257,Z3862,Z257,Z257⟩,⟨(R Z1313 u30 30),(R (R Z4893 u14 14) u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2171 106),(R Z6410 u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2916 57),Z7640,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4047 u14 14) u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨Z2356,Z6674,Z2356,Z2356⟩,(R u128 Z3083 128)⟩,⟨⟨(R u4 Z978 4),Z4518,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5724,Z1808,Z1808⟩,⟨Z2660,Z6925,Z2660,Z2660⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,(R (R Z4795 u14 14) u78 78),Z1163,Z1163⟩,⟨Z2010,Z6145,Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z7259,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1337,Z5070,Z1337,Z1337⟩,⟨Z2189,Z6469,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z7674,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u15 Z714 15) 16),Z4186,(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨(R u32 Z1555 32),Z5312,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u15 Z2421 15),Z6752,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z1015 68),Z4606,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z5792 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z6983,Z2683,Z2683⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2033,Z6226,Z2033,Z2033⟩,⟨(R u53 Z2821 53),(R Z7353 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3993 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1385 91),Z5136,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2232,Z6522,Z2232,Z2232⟩,⟨(R u121 Z2974 121),Z7720,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z864,Z4270,Z864,Z864⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5521,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6837,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u117 Z1067 117),Z4683,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5862,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2713,Z7023,Z2713,Z2713⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1117,(R (R Z4757 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1959,Z6014,Z1959,Z1959⟩,⟨(R u117 Z2739 117),Z7159,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R (R Z4874 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6366,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2890 128),Z7562,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z523,(R (R Z4035 u14 14) u78 78),Z523,Z523⟩,⟨(R Z1446 u96 96),Z5197,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2276,Z6618,Z2276,Z2276⟩,⟨(R u121 Z3037 121),Z7837,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z940,(R Z4482 u109 109),Z940,Z940⟩,⟨(R u106 Z1749 106),Z5693,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,(R Z6907 u30 30),Z2610,Z2610⟩,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R (R Z4779 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1982,Z6086,Z1982,Z1982⟩,⟨(R u53 Z2756 53),Z7229,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1317,(R (R Z4897 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u106 Z2176 106),Z6425,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2921 57),(R Z7645 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4127,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1498,(R Z5288 u109 109),Z1498,Z1498⟩,⟨(R u112 Z2388 112),Z6690,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u4 Z986 4),Z4534,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5738,Z1816,Z1816⟩,⟨Z2666,Z6930,Z2666,Z2666⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,(R (R Z4814 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2016,Z6162,Z2016,Z2016⟩,⟨(R u117 Z2788 117),Z7280,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3951,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1368 91),(R Z5080 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,Z6474,Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z7691 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4210,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1562 32),(R Z5355 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2444,Z6758,Z2444,Z2444⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u53 Z1032 53),Z4618,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5807,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R Z6997 u30 30),Z2693,Z2693⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1212,(R (R Z4846 u14 14) u78 78),Z1212,Z1212⟩,⟨(R (R Z2055 u8 8) u48 48),Z6250,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u117 Z2835 117),Z7380,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4002 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1389 91),Z5147,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2236,(R Z6538 u30 30),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7756 u30 30),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z882,Z4294,Z882,Z882⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6860,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3237⟩,⟨⟨Z1088,Z4692,Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z5867,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2717,Z7034,Z2717,Z2717⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1122,(R (R Z4763 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1965,Z6034,Z1965,Z1965⟩,⟨(R u117 Z2743 117),Z7177,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3835,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4879 u14 14) u78 78) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6378,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2899 128),Z7586,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4039 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u30 30),Z5207,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2284 106),Z6638,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z952 91),Z4494,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,Z5698,Z1765,Z1765⟩,⟨Z2634,Z6911,Z2634,Z2634⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (R Z4783 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1995,Z6114,Z1995,Z1995⟩,⟨(R u53 Z2760 53),Z7235,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1325,(R (R Z4901 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u106 Z2180 106),Z6442,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2928 57),(R Z7650 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 (R u15 Z706 15) 16),Z4154,(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨Z1535,Z5302,Z1535,Z1535⟩,⟨Z2413,Z6714,Z2413,Z2413⟩,Z3093⟩,⟨⟨(R u68 Z999 68),Z4549,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5743,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,Z6964,Z2671,Z2671⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R (R Z4820 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2023,Z6190,Z2023,Z2023⟩,⟨(R u53 Z2807 53),Z7290,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3977 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1373 91),Z5104,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,(R Z6494 u30 30),Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z7698,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4234,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1569 15),Z5371,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6800,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1044,(R Z4634 u109 109),Z1044,Z1044⟩,⟨(R u68 Z1862 68),Z5816,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2698,Z7003,Z2698,Z2698⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1224,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1224,Z1224⟩,⟨(R u112 Z2061 112),Z6262,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2845 117),Z7395,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R (R (R Z4017 u14 14) u78 78) u109 109),Z436,Z436⟩,⟨(R u91 Z1393 91),(R Z5168 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2240,(R Z6558 u30 30),Z2240,Z2240⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7789,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z897,Z4310,Z897,Z897⟩,⟨(R u65 Z1698 65),Z5555,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6878,Z2582,Z2582⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z1101 u30 30),Z4699,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨(R u53 Z2723 53),Z7047,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,(R (R Z4767 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1970,Z6054,Z1970,Z1970⟩,⟨(R u117 Z2748 117),Z7181,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),Z3858,(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1302,(R (R Z4889 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u106 Z2164 106),Z6392,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2904,Z7634,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4043 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,Z5259,Z1476,Z1476⟩,⟨Z2319,Z6658,Z2319,Z2319⟩,(R Z3074 u64 64)⟩,⟨⟨Z966,Z4503,Z966,Z966⟩,⟨Z1788,Z5720,Z1788,Z1788⟩,⟨Z2639,Z6920,Z2639,Z2639⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3716,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R (R Z4790 u14 14) u78 78),Z1157,Z1157⟩,⟨Z2003,(R Z6130 u30 30),Z2003,Z2003⟩,⟨(R u117 Z2780 117),Z7245,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z310,Z3881,Z310,Z310⟩,⟨Z1331,Z5061,Z1331,Z1331⟩,⟨(R u106 Z2185 106),Z6457,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2932 121),Z7661,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 (R u15 Z710 15) 16),Z4170,(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5308,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2417 15),Z6736,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3098⟩,⟨⟨(R u68 Z1008 68),(R Z4592 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5749,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,Z6973,Z2677,Z2677⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3746,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u32 Z1184 32),(R (R Z4824 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2027,Z6210,Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z7340,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R (R Z3984 u14 14) u78 78),Z387,Z387⟩,⟨(R u91 Z1377 91),Z5111,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z6509,Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z7703,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4246,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,Z5408,Z1594,Z1594⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6823,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u117 Z1059 117),Z4676,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨Z2706,Z7009,Z2706,Z2706⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1232 u96 96),(R (R Z4856 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2068,Z6281,Z2068,Z2068⟩,⟨Z2859,Z7506,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),(R (R Z4025 u14 14) u78 78),(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨(R (R Z1418 u12 12) u27 27),Z5181,(R (R Z1418 u12 12) u27 27),(R (R Z1418 u12 12) u27 27)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6577,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨(R u57 Z3002 57),Z7801,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z905,Z4397,Z905,Z905⟩,⟨Z1724,Z5584,Z1724,Z1724⟩,⟨Z2598,Z6893,Z2598,Z2598⟩,(R u128 Z3291 128)⟩,⟨⟨Z1105,Z4723,Z1105,Z1105⟩,⟨Z1939,Z5978,Z1939,Z1939⟩,⟨(R u53 Z2728 53),Z7066,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R (R Z4752 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨(R u53 Z2736 53),(R Z7135 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3827,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1253 57),(R (R Z4871 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2076 112),Z6354,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2883 u64 64),Z7553,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4032 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1430 91),Z5189,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2271 106),Z6606,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),Z7820,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z915,Z4470,Z915,Z915⟩,⟨(R u106 Z1743 106),(R Z5681 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2607,Z6903,Z2607,Z2607⟩,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R Z4775 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1975,Z6077,Z1975,Z1975⟩,⟨Z2753,Z7209,Z2753,Z2753⟩⟩,⟨⟨Z258,Z3864,Z258,Z258⟩,⟨(R Z1314 u30 30),(R (R Z4894 u14 14) u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2173 106),Z6414,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2917 57),Z7641,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4048 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1495,Z5280,Z1495,Z1495⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6678,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u4 Z980 4),Z4520,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R Z5728 u109 109),Z1813,Z1813⟩,⟨Z2661,Z6926,Z2661,Z2661⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3727,Z88,Z88⟩,⟨Z1164,(R (R Z4796 u14 14) u78 78),Z1164,Z1164⟩,⟨Z2012,Z6146,Z2012,Z2012⟩,⟨(R u117 Z2785 117),Z7261,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3886,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1338,Z5071,Z1338,Z1338⟩,⟨Z2191,Z6470,Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z7675,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u15 Z715 15) 16),Z4190,(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5328,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 Z2432 112),Z6753,(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z1016 68),Z4610,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5793 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,Z6988,Z2684,Z2684⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1205 u8 8),(R (R Z4843 u14 14) u78 78),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2036,Z6238,Z2036,Z2036⟩,⟨(R u53 Z2822 53),(R Z7359 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3995 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1386 91),Z5137,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2233,Z6524,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7728,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z871,Z4278,Z871,Z871⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5523,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6850,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u117 Z1069 117),Z4686,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5864,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2714,Z7024,Z2714,Z2714⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,(R (R Z4759 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1961,Z6018,Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z7160,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3831,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R (R Z4875 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2893 128),Z7567,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4036 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1447,Z5199,Z1447,Z1447⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6622,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7840,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z941 u27 27),Z4489,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1752 106),Z5694,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2611,Z6908,Z2611,Z2611⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z4780 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z7230,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1319,(R (R Z4898 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u106 Z2177 106),Z6426,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2922 57),(R Z7646 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4133,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1499,(R Z5289 u109 109),Z1499,Z1499⟩,⟨(R u106 Z2391 106),Z6694,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z987 4),Z4538,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5739,Z1817,Z1817⟩,⟨Z2667,Z6947,Z2667,Z2667⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1175,(R (R Z4815 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2018,Z6170,Z2018,Z2018⟩,⟨(R u117 Z2789 117),Z7281,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3954,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1369 91),Z5083,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2207,Z6478,Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z7694 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4218,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5357,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6761,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3158⟩,⟨⟨(R u53 Z1038 53),Z4620,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5809,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,(R Z6998 u30 30),Z2694,Z2694⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1215,(R (R Z4847 u14 14) u78 78),Z1215,Z1215⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z6254 u30 30),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u117 Z2836 117),Z7385,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4004 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1390 91),Z5161,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2237,(R Z6542 u30 30),Z2237,Z2237⟩,⟨(R u121 Z2979 121),(R Z7766 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z885,Z4298,Z885,Z885⟩,⟨(R u65 Z1689 65),Z5539,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6863,Z2560,Z2560⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z1097 u30 30),Z4694,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1919 u109 109),Z5868,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2718,Z7037,Z2718,Z2718⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1123,(R (R Z4764 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1966,Z6038,Z1966,Z1966⟩,⟨(R u117 Z2744 117),(R Z7178 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3837,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6382,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u128 Z2900 128),Z7606,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4040 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z5224,Z1473,Z1473⟩,⟨Z2299,Z6642,Z2299,Z2299⟩,Z3052⟩,⟨⟨(R u91 Z954 91),Z4496,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1773,Z5699,Z1773,Z1773⟩,⟨Z2635,Z6913,Z2635,Z2635⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R (R Z4785 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1998,Z6118,Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z7236,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1326,(R (R Z4902 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u106 Z2182 106),Z6450,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2929 57),Z7656,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R Z4158 u109 109),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨Z1544,Z5304,Z1544,Z1544⟩,⟨(R u15 Z2414 15),Z6722,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u68 Z1002 68),Z4550,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5745,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2672,Z6965,Z2672,Z2672⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R (R Z4821 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2024,(R Z6194 u30 30),Z2024,Z2024⟩,⟨(R u53 Z2808 53),(R Z7333 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3979 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1374 91),Z5106,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,⟨Z2946,Z7699,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z823 1),Z4236,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u15 Z1573 15),Z5386,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6812,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u117 Z1053 117),(R Z4638 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),(R Z5829 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2703,Z7005,Z2703,Z2703⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3797,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1229 u96 96),(R (R Z4853 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2064 112),Z6266,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2846 117),Z7495,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R (R (R Z4018 u14 14) u78 78) u109 109),Z440,Z440⟩,⟨Z1394,(R Z5169 u109 109),Z1394,Z1394⟩,⟨Z2241,(R Z6560 u30 30),Z2241,Z2241⟩,⟨Z2999,Z7794,Z2999,Z2999⟩⟩,⟨⟨Z899,Z4374,Z899,Z899⟩,⟨(R u65 Z1700 65),Z5556,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2583,Z6884,Z2583,Z2583⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z1102 u30 30),Z4702,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1933,Z5962,Z1933,Z1933⟩,⟨(R u53 Z2724 53),Z7050,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z4768 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1971,Z6058,Z1971,Z1971⟩,⟨(R u117 Z2749 117),Z7182,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z3859,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1308,(R (R Z4890 u14 14) u78 78),Z1308,Z1308⟩,⟨(R u106 Z2166 106),Z6394,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z2905 128),Z7635,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4044 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,Z5263,Z1479,Z1479⟩,⟨Z2320,Z6662,Z2320,Z2320⟩,(R Z3075 u64 64)⟩,⟨⟨Z970,Z4504,Z970,Z970⟩,⟨Z1796,Z5721,Z1796,Z1796⟩,⟨Z2647,Z6921,Z2647,Z2647⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1158,Z1158⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨(R u117 Z2781 117),(R Z7252 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z311,Z3882,Z311,Z311⟩,⟨Z1334,Z5064,Z1334,Z1334⟩,⟨(R u106 Z2186 106),Z6458,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2933 121),Z7663,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u15 Z711 15) 16),Z4174,(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5309,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2418,Z6742,Z2418,Z2418⟩,Z3102⟩,⟨⟨(R u68 Z1010 68),Z4597,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5750,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z6976,Z2678,Z2678⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,(R (R Z4825 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2028,Z6214,Z2028,Z2028⟩,⟨(R u53 Z2818 53),Z7341,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3985 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1378 91),Z5112,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,Z6510,Z2226,Z2226⟩,⟨(R u57 Z2951 57),Z7706,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4250,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1597 91),Z5410,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6825,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u117 Z1062 117),Z4678,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5854,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,Z7010,Z2707,Z2707⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3806,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1233 u96 96),(R (R Z4857 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2070 112),Z6282,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2878,Z7518,Z2878,Z2878⟩⟩,⟨⟨Z469,(R (R Z4026 u14 14) u78 78),Z469,Z469⟩,⟨(R u91 Z1422 91),Z5183,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2265 u12 12) u42 42) u48 48),Z6582,(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48)⟩,⟨(R u57 Z3010 57),Z7805,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z908,Z4398,Z908,Z908⟩,⟨(R Z1734 u42 42),Z5659,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2600,Z6895,Z2600,Z2600⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z1107,Z4726,Z1107,Z1107⟩,⟨Z1942,Z5982,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z7089,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1115,(R (R Z4754 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z7142,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4872 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2079,Z6358,Z2079,Z2079⟩,⟨(R Z2884 u64 64),Z7554,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4033 u14 14) u78 78),Z493,Z493⟩,⟨Z1435,Z5191,Z1435,Z1435⟩,⟨(R u112 Z2274 112),Z6610,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7821,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z917,Z4472,Z917,Z917⟩,⟨Z1744,(R Z5683 u109 109),Z1744,Z1744⟩,⟨Z2608,Z6905,Z2608,Z2608⟩,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1132,Z1132⟩,⟨Z1976,Z6078,Z1976,Z1976⟩,⟨(R u53 Z2754 53),Z7211,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1315,(R (R Z4895 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u106 Z2174 106),Z6418,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2918 57),(R Z7643 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4122,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1496,Z5282,Z1496,Z1496⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6680,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u4 Z982 4),(R Z4522 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R Z5729 u109 109),Z1814,Z1814⟩,⟨Z2663,Z6928,Z2663,Z2663⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,(R (R Z4797 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2013,Z6150,Z2013,Z2013⟩,⟨(R u117 Z2786 117),Z7262,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z330,Z3930,Z330,Z330⟩,⟨Z1339,Z5072,Z1339,Z1339⟩,⟨Z2194,Z6471,Z2194,Z2194⟩,⟨(R u121 Z2939 121),Z7676,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4198,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1557 32),Z5329,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2433 112),Z6755,(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z1023,Z4614,Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z5795 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2689,Z6989,Z2689,Z2689⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1209,(R (R Z4844 u14 14) u78 78),Z1209,Z1209⟩,⟨(R (R Z2052 u8 8) u48 48),Z6242,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u117 Z2833 117),(R Z7360 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3996 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1387 91),Z5144,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2234,Z6526,Z2234,Z2234⟩,⟨(R u121 Z2976 121),(R Z7735 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z873,(R Z4282 u109 109),Z873,Z873⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5529,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6853,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1070,Z4689,Z1070,Z1070⟩,⟨(R u117 Z1907 117),Z5865,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z7025,Z2715,Z2715⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1119,Z1119⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z7170,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3832,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2102 57),Z6374,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2894 128),(R Z7568 u30 30),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4037 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1469 u30 30),Z5202,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6630,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z942 u27 27),Z4490,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1755 106),Z5695,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,Z6909,Z2613,Z2613⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R Z4781 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1986,Z6102,Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z7231,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1320,(R (R Z4899 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u106 Z2178 106),Z6430,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2926 57),(R Z7647 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4134,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1531,Z5299,Z1531,Z1531⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,(R u128 Z3091 128)⟩,⟨⟨(R u4 Z989 4),Z4542,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5740,Z1818,Z1818⟩,⟨Z2668,Z6950,Z2668,Z2668⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R (R Z4817 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2021,Z6178,Z2021,Z2021⟩,⟨Z2805,Z7285,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z366 68),Z3958,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1370 91),Z5084,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2212,Z6482,Z2212,Z2212⟩,⟨(R u121 Z2943 121),(R Z7695 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4222 u109 109),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1567 15),Z5368,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2481 112),Z6767,(R u112 Z2481 112),(R u112 Z2481 112)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u53 Z1039 53),(R Z4626 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1859 68),Z5813,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,(R Z6999 u30 30),Z2696,Z2696⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1218,(R (R Z4848 u14 14) u78 78),Z1218,Z1218⟩,⟨(R u112 Z2058 112),(R Z6256 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 Z2843 117),Z7389,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4006 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1391 91),(R Z5166 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2238,(R Z6546 u30 30),Z2238,Z2238⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7784,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z888,Z4302,Z888,Z888⟩,⟨(R u65 Z1692 65),Z5540,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6871,Z2576,Z2576⟩,(R u128 Z3243 128)⟩,⟨⟨(R Z1098 u30 30),Z4697,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z7041,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R Z4765 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u117 Z2745 117),Z7179,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,Z3841,Z225,Z225⟩,⟨(R u121 Z1280 121),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6386,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2902 128),Z7620,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4041 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,Z5226,Z1474,Z1474⟩,⟨Z2316,Z6646,Z2316,Z2316⟩,Z3072⟩,⟨⟨(R u91 Z958 91),Z4498,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨Z2636,Z6914,Z2636,Z2636⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3694,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1154,(R (R Z4787 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2000,Z6122,Z2000,Z2000⟩,⟨(R u53 Z2762 53),Z7239,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3879,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1328,(R (R Z4903 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u106 Z2183 106),(R Z6454 u30 30),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2930 121),Z7657,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 (R u15 Z708 15) 16),Z4165,(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5305,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2415,Z6725,Z2415,Z2415⟩,(R u128 Z3096 128)⟩,⟨⟨(R u68 Z1004 68),Z4552,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5746,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2673,Z6971,Z2673,Z2673⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1181,(R (R Z4822 u14 14) u78 78),Z1181,Z1181⟩,⟨Z2025,Z6202,Z2025,Z2025⟩,⟨(R u53 Z2809 53),Z7334,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3980 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1375 91),(R Z5107 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7700,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4238,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u91 Z1590 91),(R Z5393 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2491 112),(R Z6819 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u117 Z1056 117),(R Z4642 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z5834 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2704,Z7006,Z2704,Z2704⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1230 u96 96),(R (R Z4854 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2065 112),Z6270,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2847 117),Z7501,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z4019 u14 14) u78 78) u109 109),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u32 Z1407 32),Z5179,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2242,(R Z6562 u30 30),Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z7797,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z901,Z4386,Z901,Z901⟩,⟨(R u65 Z1703 65),(R Z5563 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z6885,Z2584,Z2584⟩,(R u128 Z3247 128)⟩,⟨⟨Z1103,Z4714,Z1103,Z1103⟩,⟨Z1935,Z5966,Z1935,Z1935⟩,⟨(R u53 Z2725 53),Z7056,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z4770 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1972,(R Z6062 u30 30),Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z7184,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z251 u8 8),Z3860,(R Z251 u8 8),(R Z251 u8 8)⟩,⟨(R Z1310 u30 30),(R (R Z4891 u14 14) u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2167 106),Z6402,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2908,Z7637,Z2908,Z2908⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4045 u14 14) u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1481,Z5264,Z1481,Z1481⟩,⟨Z2321,Z6664,Z2321,Z2321⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z973 4),Z4506,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,Z5722,Z1799,Z1799⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1160,(R (R Z4793 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2007,Z6138,Z2007,Z2007⟩,⟨(R u117 Z2782 117),(R Z7253 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z317,Z3883,Z317,Z317⟩,⟨Z1335,(R Z5065 u109 109),Z1335,Z1335⟩,⟨(R u106 Z2187 106),Z6462,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2934 121),Z7665,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 (R u15 Z712 15) 16),Z4178,(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5310,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),Z6748,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z1012 68),Z4598,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5751,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,Z6979,Z2679,Z2679⟩,Z3488⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3763,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u32 Z1191 32),(R (R Z4838 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2029,Z6218,Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z7344,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3986 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1379 91),Z5113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,Z6514,Z2228,Z2228⟩,⟨(R u57 Z2953 57),Z7710,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4252,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5411,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6830,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3209⟩,⟨⟨(R u117 Z1064 117),Z4681,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z5856,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2709,Z7013,Z2709,Z2709⟩,Z3538⟩⟩,⟨⟨⟨Z175,Z3809,Z175,Z175⟩,⟨(R Z1234 u96 96),(R (R Z4858 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2071 112),Z6284,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2880 u64 64),(R Z7528 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4027 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1423 91),Z5184,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6592,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u57 Z3011 57),Z7806,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z911,Z4406,Z911,Z911⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨Z2601,Z6898,Z2601,Z2601⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z1108,Z4730,Z1108,Z1108⟩,⟨Z1943,Z5986,Z1943,Z1943⟩,⟨(R u53 Z2731 53),(R Z7108 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1116,(R (R Z4756 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R u117 Z2738 117),Z7146,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R (R Z4873 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z6362 u30 30),Z2083,Z2083⟩,⟨(R Z2885 u64 64),Z7555,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4034 u14 14) u78 78),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1436,Z5192,Z1436,Z1436⟩,⟨(R u112 Z2275 112),Z6614,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3036 121),Z7834,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z938 u27 27),Z4478,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1746 106),(R Z5684 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,Z6906,Z2609,Z2609⟩,(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z4778 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1977,Z6082,Z1977,Z1977⟩,⟨(R u53 Z2755 53),(R Z7228 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1316,(R (R Z4896 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u106 Z2175 106),Z6422,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2920 57),(R Z7644 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4125,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1497,Z5283,Z1497,Z1497⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6682,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3086⟩,⟨⟨(R u4 Z984 4),Z4530,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z5731 u109 109),Z1815,Z1815⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3730,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1169,(R (R Z4798 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2014,Z6158,Z2014,Z2014⟩,⟨(R u117 Z2787 117),Z7263,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3950,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1340,Z5074,Z1340,Z1340⟩,⟨Z2196,Z6473,Z2196,Z2196⟩,⟨(R u121 Z2940 121),Z7685,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4206,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5336,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2435 112),Z6757,(R u112 Z2435 112),(R u112 Z2435 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u53 Z1027 53),Z4617,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5806,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,(R Z6996 u30 30),Z2690,Z2690⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1211,(R (R Z4845 u14 14) u78 78),Z1211,Z1211⟩,⟨(R (R Z2054 u8 8) u48 48),Z6246,(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨(R u117 Z2834 117),Z7367,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4001 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1388 91),Z5145,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2235,(R Z6534 u30 30),Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R Z7738 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z877,Z4290,Z877,Z877⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5533,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6857,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1076,Z4690,Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5866,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,Z7031,Z2716,Z2716⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1120,(R (R Z4762 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R u117 Z2742 117),Z7176,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3833,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6377,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2896 128),Z7576,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4038 u14 14) u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1470 u30 30),Z5203,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6634,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z948 91),Z4492,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2623,Z6910,Z2623,Z2623⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1150,(R (R Z4782 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1988,Z6106,Z1988,Z1988⟩,⟨(R u53 Z2759 53),Z7232,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1322,(R (R Z4900 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u106 Z2179 106),Z6440,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2927 57),(R Z7649 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4142,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1533,Z5301,Z1533,Z1533⟩,⟨Z2412,Z6713,Z2412,Z2412⟩,Z3092⟩,⟨⟨(R u4 Z990 4),Z4546,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5742,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,Z6953,Z2669,Z2669⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1178,Z1178⟩,⟨Z2022,Z6182,Z2022,Z2022⟩,⟨Z2806,Z7287,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z3971,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1372 91),Z5087,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2215,Z6486,Z2215,Z2215⟩,⟨(R u121 Z2944 121),Z7697,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4230,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5369,Z1568,Z1568⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6776,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u53 Z1041 53),(R Z4630 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z5815,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2697,Z7002,Z2697,Z2697⟩,Z3517⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1221,(R (R Z4850 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2059,Z6260,Z2059,Z2059⟩,⟨(R u117 Z2844 117),Z7392,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4016 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1392 91),(R Z5167 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2239,(R Z6550 u30 30),Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7788,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z895,Z4306,Z895,Z895⟩,⟨(R u65 Z1694 65),Z5553,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6872,Z2581,Z2581⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z1100 u30 30),Z4698,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z7044,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R Z4766 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R u117 Z2747 117),Z7180,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,Z3854,Z228,Z228⟩,⟨Z1288,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6390,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2903 128),(R Z7633 u30 30),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4042 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1475,Z5234,Z1475,Z1475⟩,⟨Z2318,Z6654,Z2318,Z2318⟩,(R Z3073 u64 64)⟩,⟨⟨(R u91 Z961 91),Z4502,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨Z2637,Z6915,Z2637,Z2637⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,(R (R Z4788 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2001,Z6126,Z2001,Z2001⟩,⟨(R u53 Z2763 53),Z7244,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z304 u8 8),Z3880,(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1329,Z5057,Z1329,Z1329⟩,⟨(R u106 Z2184 106),(R Z6456 u30 30),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2931 121),Z7658,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 (R u15 Z709 15) 16),Z4166,(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨(R Z1548 u96 96),Z5306,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u15 Z2416 15),Z6728,(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u68 Z1006 68),(R Z4590 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5748,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R Z6972 u30 30),Z2675,Z2675⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3743,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,(R (R Z4823 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2026,Z6206,Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z7335,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z3982 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u91 Z1376 91),Z5109,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z6506,Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z7701,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1592 91),Z5404,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6821,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u117 Z1058 117),(R Z4648 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,(R Z5836 u109 109),Z1865,Z1865⟩,⟨Z2705,Z7007,Z2705,Z2705⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1231,(R (R Z4855 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u112 Z2067 112),Z6274,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2848 117),(R Z7502 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R (R Z4020 u14 14) u78 78) u109 109),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u32 Z1412 32),Z5180,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2250,Z6570,Z2250,Z2250⟩,⟨(R u57 Z3001 57),Z7800,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z903,(R Z4390 u109 109),Z903,Z903⟩,⟨Z1712,(R Z5564 u109 109),Z1712,Z1712⟩,⟨Z2585,Z6892,Z2585,Z2585⟩,Z3263⟩,⟨⟨Z1104,Z4722,Z1104,Z1104⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z7065,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z4772 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z7185,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),Z3861,(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨(R Z1311 u30 30),(R (R Z4892 u14 14) u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2169 106),Z6406,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2914 57),Z7639,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,(R (R Z4046 u14 14) u78 78),Z599,Z599⟩,⟨Z1485,Z5265,Z1485,Z1485⟩,⟨Z2348,Z6666,Z2348,Z2348⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z976 4),Z4509,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5723,Z1803,Z1803⟩,⟨Z2658,Z6924,Z2658,Z2658⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,(R (R Z4794 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2008,Z6142,Z2008,Z2008⟩,⟨(R u117 Z2783 117),(R Z7254 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z323,Z3884,Z323,Z323⟩,⟨Z1336,Z5067,Z1336,Z1336⟩,⟨(R u106 Z2188 106),Z6466,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2936 121),Z7670,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u15 Z713 15) 16),Z4182,(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z6750,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z1013 68),Z4602,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5752,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z6980,Z2681,Z2681⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),(R (R Z4840 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,Z6222,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z7350,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3988 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),Z5114,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z6518,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z7719,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z859,Z4266,Z859,Z859⟩,⟨(R u32 Z1611 32),Z5417,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6833,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3211⟩,⟨⟨(R u117 Z1065 117),Z4682,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5861,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2710,Z7018,Z2710,Z2710⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3823,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1235,Z1235⟩,⟨Z2072,Z6286,Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z7540,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4029 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1424 91),Z5186,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z6594,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨(R u57 Z3013 57),Z7812,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z913,Z4410,Z913,Z913⟩,⟨(R Z1736 u42 42),Z5676,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z6899,Z2602,Z2602⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z1110,Z4732,Z1110,Z1110⟩,⟨Z1945,(R Z5990 u30 30),Z1945,Z1945⟩,⟨(R u53 Z2732 53),Z7112,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35528 ok35528)
