import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 8486511167091189219358) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 1022420481854636088) (lf 5302214667) (lf 5302214667)) (node (lf 1657386792662171696) (lf 101160438923296) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403029131) (lf 112159112429644) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 1035923578652672046) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973385285) (lf 140746884251660) (lf 5973385285) (lf 5973385285)) (node (lf 2056379) (lf 7969849220534656024624) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 11677859886) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 8486430127586663841868) (lf 8120639543) (lf 8120639543)) (node (lf 6107603021) (lf 891794094777696276) (lf 6107603021) (lf 6107603021)) (node (lf 3359007) (lf 140750776680518) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870935) (lf 138552827412566) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228358177) (lf 1135033558256975974) (lf 4228358177) (lf 4228358177)) (node (lf 9076870068535266394278) (lf 1153022669743390742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473751))) (node (node (node (lf 1597579) (lf 14227767303) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 1144008871808253996) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 140751984681048) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 107757508788256) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 123154228772960) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524526761) (lf 102262634922038) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106587159) (lf 1153003977508569102) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358953199) (lf 127555160752176) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84023517546408279848181766) (lf 17046683702) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911276699) (lf 954876378217087054) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 1153022669609173012) (lf 69825498701903) (lf 69825498701903)) (lf 3457325)) (node (node (lf 104464276209806) (lf 983140) (lf 104464276209806) (lf 104464276209806)) (node (lf 13624729795) (lf 1022407285298987028) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 140747555454998) (lf 811051) (lf 811051)) (lf 3162463))) (node (node (node (lf 581639) (lf 927828393717252126) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 963864885774172204) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 6493947545257412608012) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 6936768495413189017636) (lf 8121131093) (lf 8121131093))) (node (node (lf 113811198828687) (lf 123155906297886) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685090995) (lf 123151745499190) (lf 12685090995) (lf 12685090995)) (node (lf 972895731106496662) (lf 7305658328797149446158) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3514795) (lf 7969885253729721565240) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 13690945612) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198956) (lf 1008922871206723668) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338137) (lf 693636811356061718) (lf 6510338137) (lf 6510338137)) (lf 3473723)) (node (node (lf 95119098552483) (lf 9297933719155262193694) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630151028807) (lf 124804904779802) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941613) (lf 792718202181648410) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 1187973) (lf 116557158711350) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 837765195719196718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 792710506539778060) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 6936804530807277813808) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 11543543852) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675520901268) (lf 7896161328929044070458) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123709622509721) (lf 1153030365788028942) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 882809985938522174) (lf 3244303) (lf 3244303))) (node (node (lf 102265185853586) (lf 139651802185806) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216705583) (lf 1135030259721961562) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 7231871356900223533078) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 1035923583015338118) (lf 8265060166213724373022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 17181925408) (lf 5436416071) (lf 5436416071)) (node (lf 8523751535) (lf 140753058873370) (lf 8523751535) (lf 8523751535)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 10603446277) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 1144001175227334686) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 140754334187576) (lf 13893198019) (lf 13893198019)) (node (lf 958563) (lf 140749836845088) (lf 958563) (lf 958563))) (node (node (lf 11476787339) (lf 963886877416013908) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144009971320176686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704818709) (lf 666610812324053006) (lf 5704818709) (lf 5704818709)) (node (lf 141304224653501) (lf 882802289357127728) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243006692703223812) (lf 12482723894) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638710399003) (lf 954875277229064268) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402709) (lf 7231862348601457147924) (lf 8389402709) (lf 8389402709)) (node (lf 3277089) (lf 17180639312) (lf 3277089) (lf 3277089))) (node (node (lf 52231030431771) (lf 15435874394) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094107697) (lf 140754333827084) (lf 4094107697) (lf 4094107697)) (node (lf 128108541313192) (lf 7969840199041750106134) (lf 128108541313192) (lf 128108541313192)) (lf 3227993))) (node (node (node (lf 7158066364012550996100) (lf 1089636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 918828888023990316) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 17181769955) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023651) (lf 108857020432416) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401540) (lf 138547391594608) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318457409680) (lf 954876376337989686) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 693632414249074702) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106302) (lf 846777890384609336) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224218816401005428890) (lf 9298122896727891165262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1044939577087213588) (lf 69825364451415) (lf 69825364451415)) (lf 3440943)) (node (node (lf 6509830169) (lf 15436021862) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 1022425976996937748) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 846761396367786010) (lf 1941731) (lf 1941731)) (lf 3375461))) (node (node (node (lf 1630343) (lf 1035914784774340638) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1144008871808548908) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 891789696731185164) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549845) (lf 846766896207855652) (lf 16980549845) (lf 16980549845))) (node (node (lf 7600842271574581174406) (lf 10604183582) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685041813) (lf 1135030259721961526) (lf 12685041813) (lf 12685041813)) (node (lf 1108003719927611542) (lf 7010555459613533536270) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 127555697508408) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 13691125836) (lf 14563877015) (lf 14563877015)) (node (lf 4228341791) (lf 9298167936022699835476) (lf 4228341791) (lf 4228341791)) (node (lf 53332689952801) (lf 1153006177068728342) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 1368103) (lf 783713204634501150) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 140754333941786) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194605) (lf 6936804518712649908250) (lf 7584194605) (lf 7584194605)) (lf 3408241))) (node (node (node (lf 1253521) (lf 138547391594550) (lf 1253521) (lf 1253521)) (node (lf 25841409253391) (lf 9298077843139431333934) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 7010591487311040937996) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 828759094768107568) (lf 16577781975) (lf 16577781975))) (node (node (lf 96766755192972) (lf 138550008840236) (lf 96766755192972) (lf 96766755192972)) (node (lf 34638441930803) (lf 954865383637680186) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008925627905638552) (lf 140747018584078) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195157) (lf 972881979425620030) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 14227898452) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 126451354222682) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 6936768487716607623190) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359055)) (node (node (lf 3825541159) (lf 9371873817837565493278) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1022425978204897318) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 91265773649952) (lf 7449927759) (lf 7449927759)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678031918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 7822203208151649861676) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 140754334236734) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 103360401735712) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 116557158940756) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1035923579860729902) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 675618011578810382) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609606910140) (lf 1153030368069730352) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14295408787) (lf 14362001462) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550600218) (lf 9298122895628379537484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846488993868) (lf 7010555462912068419604) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3260709)) (node (node (lf 52231030431759) (lf 17046683738) (lf 52231030431759) (lf 52231030431759)) (node (lf 1441185969646010416) (lf 124804099473422) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909421) (lf 7969849206241004863510) (lf 909421) (lf 909421)) (lf 3391835))) (node (node (node (lf 565253) (lf 1106032) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 7822347323339725979692) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 666609712812425228) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056371) (lf 6308888608) (lf 2056371) (lf 2056371))) (node (node (lf 81604190059559036492267526) (lf 95668115193886) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959873587) (lf 116554273030198) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 828740400520101902) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304359002337) (lf 855785089639366712) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1677910037) (lf 126456320278586) (lf 1677910037) (lf 1677910037)) (node (lf 8389107771) (lf 1008919573745631310) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451359) (lf 127553281589268) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 11208532131) (lf 17046683760) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 124804636344342) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958115) (lf 84667764310042) (lf 1958115) (lf 1958115)) (lf 3539301))) (node (node (node (lf 335897) (lf 837764097616855084) (lf 335897) (lf 335897)) (node (lf 130304812884133) (lf 1135001672419770412) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 7231862344203410636812) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 828753596270444582) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731791) (lf 11543167020) (lf 2214731791) (lf 2214731791)) (node (lf 16443220153) (lf 138546787582006) (lf 16443220153) (lf 16443220153)) (node (lf 66526963769429) (lf 1153018271159943182) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 140749837156408) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 116562057658446) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 1135023662652325972) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 855766396733489174) (lf 53332287299617) (lf 53332287299617)) (lf 3473729)) (node (node (lf 88859811084653856798556166) (lf 954849988058726430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 124806918242336) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 855768597904474138) (lf 8389500973) (lf 8389500973)) (lf 3539313))) (node (node (node (lf 1646745) (lf 102263507681338) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 9298086850338686091310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 1153022669072302092) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264353848) (lf 7231970450385677025328) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1812127763) (lf 112161863598126) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 9298122885732774887482) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087635) (lf 6789077440436839301140) (lf 6376087635) (lf 6376087635)) (node (lf 3326229) (lf 1044943978355015748) (lf 3326229) (lf 3326229))) (node (node (lf 52229017165851) (lf 138552693194836) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551866527) (lf 138546787582042) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 792716004097916950) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539279)) (node (node (lf 11342766245) (lf 8265105202209998159902) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1022420481317765168) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 846773490995822624) (lf 7449731119) (lf 7449731119)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 12483338298) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9297942734051098345516) (lf 11611234443) (lf 11611234443)) (node (lf 5436448781) (lf 15234482256) (lf 5436448781) (lf 5436448781)) (node (lf 679987) (lf 972881979022753824) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 117656670634070) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 954865381221548086) (lf 7583703085) (lf 7583703085)) (node (lf 1098997070630109332) (lf 7010438366023221690382) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544902529086) (lf 140749300170800) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47832447049751) (lf 15435874358) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648939) (lf 1144026463994593356) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034719) (lf 1153018271562596372) (lf 53332690034719) (lf 53332690034719)) (lf 3260711)) (node (node (lf 105014032031887) (lf 15033368672) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 124804099866638) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 82469680971798) (lf 909411) (lf 909411)) (lf 3539291))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 954857686519414828) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 6124994649384040972300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056518695862450) (lf 140751984590880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466531) (lf 1135023662652096566) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 78071634067470) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249059040) (lf 882806687403638840) (lf 17249059040) (lf 17249059040))) (node (node (lf 2214797333) (lf 139650460008506) (lf 2214797333) (lf 2214797333)) (node (lf 12685107373) (lf 9298194954321929224270) (lf 12685107373) (lf 12685107373)) (node (lf 69825364353055) (lf 140753058824212) (lf 69825364353055) (lf 69825364353055)) (lf 3522871)) (node (node (lf 12013887651) (lf 6420241643651337650206) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 1022425977131155478) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859755) (lf 140747823382554) (lf 1859755) (lf 1859755)) (lf 3457383))) (node (node (node (lf 1187975) (lf 94566926450732) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 95663551856686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 7010555458514021908492) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800679) (lf 1153030367398641702) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 12684927125) (lf 9298077849736501100602) (lf 12684927125) (lf 12684927125)) (node (lf 123709622509781) (lf 846754801579950094) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293453) (lf 1044953873422942268) (lf 3293453) (lf 3293453))) (node (node (lf 102815008776339) (lf 126457662455886) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 1135024762163855446) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 82469680578582) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 783718705347707014) (lf 8264979101420431556638) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 124809065988128) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906480301) (lf 127553684242458) (lf 15906480301) (lf 15906480301)) (lf 3539315))) (node (node (node (lf 1006739467) (lf 1144016568860000314) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 963865983809404974) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1153025967607234572) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 846773493277622320) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 11677679662) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 102262635266106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 6493947549655459119124) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 1044953873959813188) (lf 3277079) (lf 3277079))) (node (node (lf 34636831121423) (lf 14362116182) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044446) (lf 1135030259722092640) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108608413863) (lf 828744800177422358) (lf 128108608413863) (lf 128108608413863)) (lf 3260753)) (node (node (lf 11879653541) (lf 86868935524382) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1022425978875985968) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 972874282441244704) (lf 17114718415) (lf 17114718415)) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 9371954882630858309662) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 124806918438968) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510795824) (lf 972878680487821344) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476770955) (lf 112159112495180) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 95665028546606) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385237) (lf 140746884366348) (lf 5973385237) (lf 5973385237)) (node (lf 2072701) (lf 855780692532379696) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 11677925422) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 927853680941187148) (lf 8120639529) (lf 8120639529)) (node (lf 8389353557) (lf 81369229426708) (lf 8389353557) (lf 8389353557)) (node (lf 3178785) (lf 140753059233862) (lf 3178785) (lf 3178785))) (node (node (lf 52228882915351) (lf 139652339056726) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228325425) (lf 124803965255692) (lf 4228325425) (lf 4228325425)) (node (lf 9076870067985174806694) (lf 7231970436092025864214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135))) (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 7822257251347178405932) (lf 12550758539) (lf 12550758539)) (node (lf 129756131049668) (lf 15571116126) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007251) (lf 107758448312352) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 8926396516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526737) (lf 954875276826345526) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 693632410088325134) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358953151) (lf 140749300285488) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 118208171548823) (lf 112162668904506) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029098) (lf 9298113889528636407886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689936415) (lf 846758099175309332) (lf 53332689936415) (lf 53332689936415)) (lf 3522861)) (node (node (lf 104464276177038) (lf 16912449636) (lf 104464276177038) (lf 104464276177038)) (node (lf 14161600707) (lf 1022408384810631188) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 140753058840598) (lf 614443) (lf 614443)) (lf 3277151))) (node (node (node (lf 1171591) (lf 954849991347306526) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 1008900880974168108) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 792710503452639244) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 792723700679311396) (lf 8389566565) (lf 8389566565))) (node (node (lf 6420178585566483398790) (lf 10604019742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416606373) (lf 126450683035702) (lf 12416606373) (lf 12416606373)) (node (lf 1108004270019068054) (lf 1044926382544830478) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3547567) (lf 1044943977549709368) (lf 3547567) (lf 3547567))) (node (node (lf 5973155865) (lf 123158993305676) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 116555749474388) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 7969687076654419230742) (lf 6510338129) (lf 6510338129)) (lf 3506491)) (node (node (lf 11611185315) (lf 7527055295275178770462) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 124804905173018) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 792718203121172506) (lf 7584194661) (lf 7584194661)) (lf 3539307))) (node (node (node (lf 1253509) (lf 8926298166) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1044931879968833548) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 7010591507102250238000) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 126455380754476) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476094877844) (lf 954865381624414266) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 123709622493385) (lf 127552878936078) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260687) (lf 972881979022901310) (lf 3260687) (lf 3260687))) (node (node (lf 102265185853578) (lf 117661971955796) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705567) (lf 1144037459110920282) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 7305658333195195957270) (lf 1859747) (lf 1859747)) (lf 3227975)) (node (node (lf 1384489) (lf 927828390697353246) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1022425978070679588) (lf 5973286983) (lf 5973286983)) (node (lf 7584211023) (lf 127554354970656) (lf 7584211023) (lf 7584211023)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 10604306462) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 783720896786710572) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 124807186874428) (lf 13893197963) (lf 13893197963)) (node (lf 958547) (lf 891816085010481184) (lf 958547) (lf 958547))) (node (node (lf 13624270987) (lf 116557158760532) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1008901981559586862) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 6493920524759159963662) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609606975724) (lf 1044942877501194288) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981044251920580612) (lf 13690830902) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487963) (lf 8265096220299510841420) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402701) (lf 1044925283435839508) (lf 8389402701) (lf 8389402701)) (node (lf 3326241) (lf 17181769808) (lf 3326241) (lf 3326241))) (node (node (lf 34636696838159) (lf 917594) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094107681) (lf 1022398488803180558) (lf 4094107681) (lf 4094107681)) (node (lf 128108541313192) (lf 846759199626461206) (lf 128108541313192) (lf 128108541313192)) (lf 3277145))) (node (node (node (lf 106501) (lf 1106020) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 918828889500385324) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062962225558880396) (lf 639588115048153100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 108857959956512) (lf 2023635) (lf 2023635))) (node (node (lf 1171471) (lf 138547391594616) (lf 1171471) (lf 1171471)) (node (lf 97318457376912) (lf 113255738097718) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151174) (lf 1044919785474965518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061709118619838) (lf 846777891324133432) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 963853893275631750) (lf 12482986042) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1008919572671840334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938719) (lf 882786897133862932) (lf 52232909938719) (lf 52232909938719)) (lf 3457327)) (node (node (lf 6509830161) (lf 138553901154406) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 124804502519828) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056429) (lf 855768595756744730) (lf 2056429) (lf 2056429)) (lf 3391845))) (node (node (node (lf 204817) (lf 86870345056286) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 1008900882047959084) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855776895118) (lf 76971182915596) (lf 130855776895118) (lf 130855776895118)) (node (lf 2072821) (lf 6936768496512700645414) (lf 2072821) (lf 2072821))) (node (node (lf 7600842271574514024582) (lf 138549069316126) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12013838485) (lf 126451354222646) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 792711605111881742) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 140749837041720) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 13691191372) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 116555749556308) (lf 8523341883) (lf 8523341883)) (node (lf 6510288977) (lf 792716001010778134) (lf 6510288977) (lf 6510288977)) (lf 3375425)) (node (node (lf 56628540153895) (lf 9297942726354516951070) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 124805575901216) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501029) (lf 1044936278954934298) (lf 8389501029) (lf 8389501029)) (lf 3441009))) (node (node (node (lf 1384593) (lf 139646903238710) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 927837186790375470) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 7231952416195958210572) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 1044936280431329328) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 9298113878533520130106) (lf 34638441930791) (lf 34638441930791)) (node (lf 977398781112287384) (lf 140753058775054) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227925) (lf 127556100276286) (lf 3227925) (lf 3227925))) (node (node (lf 18144022454295) (lf 126458065109076) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 1135033558256894042) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 7010555464011580047382) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 3288670245) (lf 954849989938020382) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 124805710479398) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 127554489204768) (lf 7449927727) (lf 7449927727)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 11678048302) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 783720899202629676) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 127558584139844) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 127555965780000) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 116557159006292) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 9298194936729743179822) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771093) (lf 6493929531958414721038) (lf 134704738771093) (lf 134704738771093)) (node (lf 1139548161054703804) (lf 972874282441506864) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14295441557) (lf 737334) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124557991190806554) (lf 1008918473160212556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 792714903646765076) (lf 53332690034775) (lf 53332690034775)) (lf 3309861)) (node (node (lf 86441664369572614550798350) (lf 15033204832) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1441185969646010400) (lf 1022407284896333838) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 893027) (lf 855766398881218582) (lf 893027) (lf 893027)) (lf 3440987))) (node (node (node (lf 1155205) (lf 1089656) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 927836087278747692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 6051198665889813790732) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 15569911840) (lf 1859795) (lf 1859795))) (node (node (lf 81605370651179753903570950) (lf 10603642910) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959840803) (lf 1035944469373550646) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748119) (lf 855761998686978062) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249059068) (lf 855785090578890808) (lf 17249059068) (lf 17249059068))) (node (node (lf 2214797335) (lf 12483166266) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 9371954909019137376334) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 140747421122580) (lf 69825364418639) (lf 69825364418639)) (lf 3408183)) (node (node (lf 11476967587) (lf 16912449656) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 792716004433461270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958091) (lf 972862187813208090) (lf 1958091) (lf 1958091)) (lf 3359079))) (node (node (node (lf 598041) (lf 954857684640038919) (lf 598041) (lf 598041)) (node (lf 130303739076749) (lf 1135001672419835948) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 738667311011233804) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147495) (lf 1044936279760240678) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473615) (lf 102266124582956) (lf 3288473615) (lf 3288473615)) (node (lf 12416491669) (lf 7822338323837052616762) (lf 12416491669) (lf 12416491669)) (node (lf 66526426865689) (lf 828740403070435342) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 140753059119160) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 13825163342) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 1135023662652391508) (lf 4228243487) (lf 4228243487)) (node (lf 1843416) (lf 882787994900365334) (lf 1843416) (lf 1843416)) (lf 3522881)) (node (node (lf 88859811120682653817520134) (lf 86867458834462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 124807186710560) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 1044939577489866778) (lf 7315497005) (lf 7315497005)) (lf 3359091))) (node (node (node (lf 1646761) (lf 102263507779642) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 954858786031042606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916739) (lf 7010609501709550452748) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130136120) (lf 7305757426680649449520) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10134659219) (lf 113261375242286) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 1008908577555562554) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087627) (lf 6936651393026784149524) (lf 6376087627) (lf 6376087627)) (node (lf 3162391) (lf 107758448410692) (lf 3162391) (lf 3162391))) (node (node (lf 18144022421519) (lf 139652204838996) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551768223) (lf 1144052852273938522) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777095) (lf 1044931880639922198) (lf 131407277777095) (lf 131407277777095)) (lf 3178833)) (node (node (lf 11879653543) (lf 963857189192777758) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1130506872374657072) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 855780690384781344) (lf 17114718439) (lf 17114718439)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 13825531982) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 837764092583657516) (lf 11745452195) (lf 11745452195)) (node (lf 5167947789) (lf 15571116112) (lf 5167947789) (lf 5167947789)) (node (lf 111830139851395718072385586) (lf 104459913379872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797121270329483268) (lf 8926396506) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703081) (lf 963872580610506806) (lf 7583703081) (lf 7583703081)) (node (lf 1098995421161226388) (lf 7305586271203111387150) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902398014) (lf 972874282844225584) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84022336846697872777953286) (lf 917558) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648923) (lf 9298167931624653324364) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 6936804515414115024916) (lf 53332690001999) (lf 53332690001999)) (lf 3309863)) (node (node (lf 105014031999119) (lf 138553498501216) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 127558583697422) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 127553415806998) (lf 909387) (lf 909387)) (lf 3195229))) (node (node (node (lf 122887) (lf 16912539772) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 954857687056285740) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364581849158054887438) (lf 6493929530858903093260) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007157) (lf 15570026528) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 116558836432926) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466515) (lf 117653784674358) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 127552878542862) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249042656) (lf 882806688343162936) (lf 17249042656) (lf 17249042656))) (node (node (lf 3825410069) (lf 113263388508236) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 1135020364117442638) (lf 16980091067) (lf 16980091067)) (node (lf 105785658228184424664186910) (lf 693636808134836246) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 774706000950558750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284611965060) (lf 124804636737558) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2056395) (lf 6789194537325686030362) (lf 2056395) (lf 2056395)) (lf 3506535))) (node (node (node (lf 1253511) (lf 1135001673023848492) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 1135002771930923054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 7231916387398939181068) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 140748629082150) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 117659287601196) (lf 5435957261) (lf 5435957261)) (node (lf 16443023509) (lf 7822347331036307374138) (lf 16443023509) (lf 16443023509)) (node (lf 119311441764553) (lf 1044938477172916238) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326221) (lf 1153040264479834172) (lf 3326221) (lf 3326221))) (node (node (lf 102815008776331) (lf 13825343566) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576148511) (lf 9298194958719975735382) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 127553415413782) (lf 827491) (lf 827491)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 837756398820868126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 15234482208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371571884) (lf 140747823775770) (lf 138554371571884) (lf 138554371571884)) (lf 3252619))) (node (node (node (lf 1812045835) (lf 963882479369502796) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 963865985285799982) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1044942875085275148) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 1044938479454617648) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 123156980039726) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 1135009369001164858) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510305365) (lf 1044919785877618708) (lf 6510305365) (lf 6510305365)) (node (lf 3293463) (lf 140753059217476) (lf 3293463) (lf 3293463))) (node (node (lf 52229017165839) (lf 126458199326806) (lf 52229017165839) (lf 52229017165839)) (node (lf 139650795946142) (lf 126451354222692) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 7969822184643240591382) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 12416524453) (lf 1134993975838195742) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 124806381568048) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 96763331870752) (lf 17114718383) (lf 17114718383)) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 8560118009301034123428) (lf 9298194927933650157598) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 1022435875017654328) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792527724592) (lf 101161378447392) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 13624254603) (lf 1135019265209892940) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 95665565417518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 140753058758668) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050675347516) (lf 1044939578966261808) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7748434236364146507923) (lf 138550143057966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416516248) (lf 927853681478058060) (lf 12416516248) (lf 12416516248)) (node (lf 8389353549) (lf 127553281196052) (lf 8389353549) (lf 8389353549)) (node (lf 3211553) (lf 118753564754000) (lf 3211553) (lf 3211553))) (node (node (lf 34636696870927) (lf 15033172058) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325409) (lf 124803965648908) (lf 4228325409) (lf 4228325409)) (node (lf 15638249672) (lf 7305757412386998288406) (lf 15638249672) (lf 15638249672)) (lf 3178841))) (node (node (node (lf 1597587) (lf 15033171973) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 837764096207568940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 17180680286) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007219) (lf 127556502716448) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 8926462052) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 112156226453558) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 6493947546356924235790) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358887615) (lf 140753059053616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118208171532435) (lf 113262180548666) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150620029082) (lf 963883575995449422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 1044938477575569428) (lf 69825498701855) (lf 69825498701855)) (lf 3359023)) (node (node (lf 855771350710796430) (lf 17046683748) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161633475) (lf 1022413882368851988) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 792718200034033690) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163))) (node (node (node (lf 1237127) (lf 963857190736281630) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 94565516918828) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855776895174) (lf 846753699786391564) (lf 130855776895174) (lf 130855776895174)) (node (lf 8389566549) (lf 1153018272636338212) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600770206283894702214) (lf 126454441230366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416606357) (lf 7516930102) (lf 12416606357) (lf 12416606357)) (node (lf 9076770979996205891734) (lf 6789194530728616263694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 972878680488017976) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 13691027532) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 1135023662652145748) (lf 4228341815) (lf 4228341815)) (node (lf 6510338081) (lf 693636812295585814) (lf 6510338081) (lf 6510338081)) (lf 3522875)) (node (node (lf 11611218085) (lf 7600842271570151194654) (lf 11611218085) (lf 11611218085)) (node (lf 98530627489893313900199942) (lf 124804905287706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 1044931880908357658) (lf 8389533805) (lf 8389533805)) (lf 3285391))) (node (node (node (lf 1384581) (lf 8926396470) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 7822338317239982850094) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 1153018271025725452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 7231952435987167510576) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 11543642156) (lf 11879456911) (lf 11879456911)) (node (lf 1098981675118133396) (lf 954865382295502906) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 123709622493337) (lf 140747018469390) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 104459913527358) (lf 3326223) (lf 3326223))) (node (node (lf 102264984453258) (lf 14227816532) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638307647519) (lf 7517012058) (lf 34638307647519) (lf 34638307647519)) (node (lf 13134604257418382426180) (lf 747680006884605974) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260743)) (node (node (lf 2751782949) (lf 8265069173412979130398) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 124805576261668) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 828753594659684384) (lf 7584210991) (lf 7584210991)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 11543814188) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 7527055302971760164908) (lf 3959808043) (lf 3959808043)) (node (lf 927853687049044106) (lf 127558584074300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958515) (lf 103359462211616) (lf 958515) (lf 958515))) (node (node (lf 11476885643) (lf 1008922873689800788) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 9298167915131978907694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1044916486940033038) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445872513900345131196) (lf 891809488611885104) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1243039678253408260) (lf 13825065014) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 94905178124558541550665770) (lf 9298113888429124780108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389304397) (lf 6789194534027151147028) (lf 8389304397) (lf 8389304397)) (node (lf 3178789) (lf 140751984640088) (lf 3178789) (lf 3178789))) (node (node (lf 52228882882575) (lf 983130) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094042145) (lf 1022399588314824718) (lf 4094042145) (lf 4094042145)) (node (lf 128108541313192) (lf 1044938477709787158) (lf 128108541313192) (lf 128108541313192)) (lf 3342681))) (node (node (node (lf 172037) (lf 15436144742) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 9298077842039919706156) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131000460) (lf 6493893502061884063756) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023603) (lf 127556636950560) (lf 2023603) (lf 2023603))) (node (node (lf 43432789811215) (lf 139646903238776) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318323159184) (lf 1135020364117164086) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151126) (lf 1153006176531857422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118554302) (lf 1044938479991488568) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 963857191877664902) (lf 123157785346106) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548349) (lf 113257214591054) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 1044942875622146068) (lf 69825364451407) (lf 69825364451407)) (lf 3522863)) (node (node (lf 10625756950164884619280) (lf 983152) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926090784102505085681668) (lf 127558583746580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 882790193923620890) (lf 1941707) (lf 1941707)) (lf 3424613))) (node (node (node (lf 335889) (lf 86870479274014) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 1144008871808630828) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855776862350) (lf 127552744325132) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007253) (lf 1044931881713664038) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 139648580960286) (lf 1187857) (lf 1187857)) (node (lf 12685090981) (lf 1135033558256894006) (lf 12685090981) (lf 12685090981)) (node (lf 66526426882133) (lf 792711606051405838) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 972878680890736696) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 138552156323916) (lf 14563877013) (lf 14563877013)) (node (lf 4228309039) (lf 1035944470044786772) (lf 4228309039) (lf 4228309039)) (node (lf 6510288929) (lf 828744798566613014) (lf 6510288929) (lf 6510288929)) (lf 3408193)) (node (node (lf 56628540203047) (lf 918821190502891550) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 124805710135328) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 7231970438291049119770) (lf 7315693613) (lf 7315693613)) (lf 3457393))) (node (node (node (lf 1646737) (lf 918836587491065914) (lf 1646737) (lf 1646737)) (node (lf 91276186993368266130636814) (lf 8486430111093989425198) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107603027) (lf 828739302619283468) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583224) (lf 1153022671488221232) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1543675923) (lf 11677384750) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 963872580879171642) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 5682272796012252938260) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277077) (lf 140750239809598) (lf 3277077) (lf 3277077))) (node (node (lf 18144022454287) (lf 14227996756) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911243935) (lf 138546787516506) (lf 105015911243935) (lf 105015911243935)) (node (lf 13208400242012121219142) (lf 7231916392896497319958) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440975)) (node (node (lf 3825541157) (lf 954849990474891294) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 127558583894054) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 140748628738080) (lf 8523735119) (lf 8523735119)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 1089590) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 8264925065921484406828) (lf 11611234467) (lf 11611234467)) (node (lf 5436448837) (lf 127558584156230) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 140750105313312) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 1135023663256404052) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 1135002771931398190) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109380) (lf 6789077437138304417806) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089087) (lf 96763332132912) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 15033172022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 1035940071327088716) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034767) (lf 792714904586289172) (lf 53332690034767) (lf 53332690034767)) (lf 3162407)) (node (node (lf 87421577519247) (lf 126458870415456) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969645944864) (lf 1022418280012775438) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1007725) (lf 1044939577221431318) (lf 1007725) (lf 1007725)) (lf 3473755))) (node (node (node (lf 1220741) (lf 1106040) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 927836088755142700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 7231790286609372577804) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 17180524576) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590043142) (lf 102265185058846) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959840787) (lf 116555749425206) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 882783596853854222) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304291885280) (lf 1044939579503132728) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 3825410071) (lf 12483231802) (lf 3825410071) (lf 3825410071)) (node (lf 8389107757) (lf 113257214672974) (lf 8389107757) (lf 8389107757)) (node (lf 52232641437727) (lf 1044953870738587668) (lf 52232641437727) (lf 52232641437727)) (lf 3424567)) (node (node (lf 12013838499) (lf 17046683768) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 1022420479572934678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 84668703834138) (lf 1958059) (lf 1958059)) (lf 3408231))) (node (node (node (lf 598057) (lf 94566926286892) (lf 598057) (lf 598057)) (node (lf 130304812884109) (lf 1144008871808794668) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 6789194529629104635916) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 7231970444888118886438) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957263) (lf 112161729380396) (lf 5435957263) (lf 5435957263)) (node (lf 16443187365) (lf 918836584605384762) (lf 16443187365) (lf 16443187365)) (node (lf 103971162662587912732344344) (lf 1044936278149627918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 855787288662622268) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 123159127523406) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341871) (lf 117655261102166) (lf 8523341871) (lf 8523341871)) (node (lf 17181712600) (lf 82468741054486) (lf 17181712600) (lf 17181712600)) (lf 3547567)) (node (node (lf 127005338443943) (lf 1134993975837900830) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 124807857881120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484301) (lf 1153025968546758682) (lf 16980484301) (lf 16980484301)) (lf 3391859))) (node (node (node (lf 7379454317793767374980) (lf 102263507845178) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 954858786567913518) (lf 105015240155307) (lf 105015240155307)) (node (lf 14295916691) (lf 846753702068322316) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 846773492338098224) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 116559910174766) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 102262098313274) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 1044917586854330388) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 127556502814788) (lf 3211543) (lf 3211543))) (node (node (lf 34636831121431) (lf 14362034262) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015844126878) (lf 1135030259721994336) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805324288199) (lf 1153018271696814102) (lf 135805324288199) (lf 135805324288199)) (lf 3211601)) (node (node (lf 12416524455) (lf 9298122870339612098590) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 855780692867924016) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 882802288551657504) (lf 16040911055) (lf 16040911055)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 14227767301) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 954857684640120876) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 17181925456) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023669) (lf 127556100014112) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835723) (lf 9060614234) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 102261292744758) (lf 7583703057) (lf 7583703057)) (node (lf 1098997070629994644) (lf 675618015739559950) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093884496544365527102) (lf 1044953872617635888) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84023517438318590189256710) (lf 983094) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399583387) (lf 1135019264605716556) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 7010591491709087449108) (lf 69825498701911) (lf 69825498701911)) (lf 3375405)) (node (node (lf 87421510402190) (lf 139653010145376) (lf 87421510402190) (lf 87421510402190)) (node (lf 13356277955) (lf 1022401787740766228) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 140747555340310) (lf 909355) (lf 909355)) (lf 3277149))) (node (node (node (lf 188423) (lf 17046741118) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 9298113870836938735660) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 6936651388628737638412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 17180639264) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124955787) (lf 117658348077086) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824099) (lf 117655261069366) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 140747018076174) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1044942878038065208) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 116561923440716) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 1135020364117508174) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 6493947550754970746902) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391803)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 127558583762966) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 6936768489915630878746) (lf 1663147) (lf 1663147)) (lf 3359083))) (node (node (node (lf 1384583) (lf 102263507337270) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 7822257252446690033710) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 7305703363693911605260) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 140748629196838) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 11543461932) (lf 3288604689) (lf 3288604689)) (node (lf 846777896962130068) (lf 927843783860142138) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 119311441764505) (lf 855762000834707470) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 127555966058556) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 13825409102) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 1135024762163953750) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 140747554947094) (lf 843875) (lf 843875)) (lf 3342661)) (node (node (lf 1035920284480454790) (lf 9297996769550045495326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 15571116064) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 127553684357146) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 1812062219) (lf 112159112249420) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 963865985822670894) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973385299) (lf 1153029266142167052) (lf 5973385299) (lf 5973385299)) (node (lf 2072827) (lf 1153024870511509552) (lf 2072827) (lf 2072827))) (node (node (lf 12013723795) (lf 11677761582) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 927853679464792140) (lf 1515577) (lf 1515577)) (node (lf 6510305357) (lf 828743699054985236) (lf 6510305357) (lf 6510305357)) (node (lf 3162395) (lf 127556637032518) (lf 3162395) (lf 3162395))) (node (node (lf 52231030448159) (lf 14362214486) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228358201) (lf 1135033558256894052) (lf 4228358201) (lf 4228358201)) (node (lf 135805189808295) (lf 828744801116946454) (lf 135805189808295) (lf 135805189808295)) (lf 3359063)) (node (node (lf 15637749925) (lf 1144001175227154462) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 127558583975984) (lf 5302214723) (lf 5302214723)) (node (lf 16040714415) (lf 127555160375328) (lf 16040714415) (lf 16040714415)) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1134993975838375966) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 127558584041528) (lf 13758980235) (lf 13758980235)) (node (lf 974965) (lf 127555697311776) (lf 974965) (lf 974965))) (node (node (lf 10403045515) (lf 113258624122958) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 1135002771931217966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433477) (lf 5682263785514463297550) (lf 7852433477) (lf 7852433477)) (node (lf 141304224719037) (lf 1153025970023153712) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1220629) (lf 139649654702126) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9298086866831360507980) (lf 1531963) (lf 1531963)) (node (lf 6510256205) (lf 140747420729364) (lf 6510256205) (lf 6510256205)) (node (lf 3244321) (lf 15570026576) (lf 3244321) (lf 3244321))) (node (node (lf 52228882915343) (lf 819290) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228259873) (lf 127558583681036) (lf 4228259873) (lf 4228259873)) (node (lf 15638249640) (lf 846759198686937110) (lf 15638249640) (lf 15638249640)) (lf 3211609))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 7600977387255553949740) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 17181925470) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 140750642249760) (lf 2056439) (lf 2056439))) (node (node (lf 918828891447050372) (lf 138547391594596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318457409704) (lf 1135019264605519926) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106488855) (lf 7010456380421731205134) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118619886) (lf 7231970454783723536440) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 711652314142883974) (lf 116560715481146) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150619963546) (lf 963883577471844430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 855765298430066708) (lf 52232909938767) (lf 52232909938767)) (lf 3408175)) (node (node (lf 6509830175) (lf 15435956326) (lf 6509830175) (lf 6509830175)) (node (lf 8338874188302428700867) (lf 1022418280415428628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 828746997589868570) (lf 1958125) (lf 1958125)) (lf 3514795))) (node (node (node (lf 1368199) (lf 86870479110174) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1135001672419590188) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813011087502) (lf 882782497342226444) (lf 113813011087502) (lf 113813011087502)) (node (lf 7852564565) (lf 7231952429390097743908) (lf 7852564565) (lf 7852564565))) (node (node (lf 7600842263877932630150) (lf 10604118046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685041829) (lf 138546787336246) (lf 12685041829) (lf 12685041829)) (node (lf 1108004270018969750) (lf 6936768483318561112078) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178761) (lf 101161378644024) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 126457528238156) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 1008922872280514644) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 1044919786011836438) (lf 53332690018385) (lf 53332690018385)) (lf 3244349)) (node (node (lf 774711505958748292) (lf 8264925058224903012382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821732469624815622) (lf 127558583795738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 1153018271965249562) (lf 7584194637) (lf 7584194637)) (lf 3375473))) (node (node (node (lf 1646725) (lf 8926462006) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 918829989012013102) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 6936804511016068513804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783959) (lf 828759093828583472) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456909) (lf 11543707692) (lf 11879456909) (lf 11879456909)) (node (lf 1098981675520786580) (lf 954865383100809274) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1008925627905638600) (lf 127552879050766) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178773) (lf 127556100161598) (lf 3178773) (lf 3178773))) (node (node (lf 837756402512576650) (lf 123159530176596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672815) (lf 139646433263706) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134604257418382426148) (lf 6789194535126662774806) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375437)) (node (node (lf 3288670247) (lf 9298086841542593069086) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 127558583877668) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 891803990382395424) (lf 8523735143) (lf 8523735143)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 11543085063) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 7600842279266732589100) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 124807321092158) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 972880879511109664) (lf 1007735) (lf 1007735))) (node (node (lf 13624369291) (lf 116557158842452) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1135002771931299886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 5682272792713718054926) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609606975676) (lf 7969885249331675054128) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 117108257235091) (lf 14227767350) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 963882476483821644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567305452923551820) (lf 6936768486617095995412) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3195173) (lf 17181769822) (lf 3195173) (lf 3195173))) (node (node (lf 52231030431767) (lf 16912449626) (lf 52231030431767) (lf 52231030431767)) (node (lf 3825606689) (lf 1022401787338113038) (lf 3825606689) (lf 3825606689)) (node (lf 15638003880) (lf 855766397941694486) (lf 15638003880) (lf 15638003880)) (lf 3359067))) (node (node (node (lf 303109) (lf 1089648) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 9371864818334892130348) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 639588118269378572) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 118753162035232) (lf 2056419) (lf 2056419))) (node (node (lf 43433863667727) (lf 94568603549726) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 963886874261880886) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 792711602964267022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678910) (lf 1153024871048380472) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 963857191810515078) (lf 12483067962) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124077) (lf 1135020364117262414) (lf 4094124077) (lf 4094124077)) (node (lf 52232909873183) (lf 1044943975133790228) (lf 52232909873183) (lf 52232909873183)) (lf 3309873)) (node (node (lf 2617548835) (lf 16912449648) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1022401787874983958) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941675) (lf 891797393312579610) (lf 1941675) (lf 1941675)) (lf 3457381))) (node (node (node (lf 598033) (lf 94566925910060) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 1035922479812231212) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 140746883858444) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 1153018272770555942) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 95669054717996) (lf 1140973581) (lf 1140973581)) (node (lf 12685090965) (lf 138546787516470) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769431) (lf 1044931880103051278) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 127555697623096) (lf 3326217) (lf 3326217))) (node (node (lf 14564139161) (lf 139651667968076) (lf 14564139161) (lf 14564139161)) (node (lf 4228309023) (lf 9298194957620464107604) (lf 4228309023) (lf 4228309023)) (node (lf 6510223393) (lf 846759197344530454) (lf 6510223393) (lf 6510223393)) (lf 3440961)) (node (node (lf 88858040197222780681601030) (lf 927828389891850270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 124806381305888) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 7969849208440028119066) (lf 8389501005) (lf 8389501005)) (lf 3482023))) (node (node (node (lf 1384601) (lf 954865384510095418) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 927837188803641390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1044936278015410188) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 7010609521500759752752) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 963872582355566650) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627771322520) (lf 675621310113693716) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293461) (lf 140753059168318) (lf 3293461) (lf 3293461))) (node (node (lf 34636831121435) (lf 14228062292) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 139646433362010) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208400242012121219110) (lf 792716003158392854) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490127)) (node (node (lf 3825606697) (lf 9298113863140357341214) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1022418282294476848) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 828759092217905184) (lf 8523735087) (lf 8523735087)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 1105974) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 783720900679024684) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 124809065988176) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 104458973855776) (lf 811059) (lf 811059))) (node (node (lf 9887797105876965343236) (lf 1144030862511161428) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 1135002771931463726) (lf 7583703087) (lf 7583703087)) (node (lf 972894631594852500) (lf 6936651389728249266190) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902529118) (lf 127555160637488) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 819254) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1135019264605634636) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1044931880505704468) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 105014032031895) (lf 15033303136) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969377509408) (lf 1022425976594284558) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 892971) (lf 1153025968278323222) (lf 892971) (lf 892971)) (lf 3490139))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 9298086849239174463532) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 1044916486805815308) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 118753564753952) (lf 1728691) (lf 1728691))) (node (node (lf 113809185431691) (lf 112160789856286) (lf 113809185431691) (lf 113809185431691)) (node (lf 1532083) (lf 116556286296118) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 78070694543374) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304291885280) (lf 1153025970560024632) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5972893719) (lf 138550948364346) (lf 5972893719) (lf 5972893719)) (node (lf 1423205656064114732) (lf 1035941171509903438) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 69825364418591) (lf 127553281703956) (lf 69825364418591) (lf 69825364418591)) (lf 3473719)) (node (node (lf 12013854883) (lf 139654889193596) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 1130506870629826582) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859787) (lf 127553683849242) (lf 1859787) (lf 1859787)) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 94566926385196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 954858784151748654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 6936768482219049484300) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 855775194034716710) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 113261241024556) (lf 2214731789) (lf 2214731789)) (node (lf 16443187349) (lf 918836586081779770) (lf 16443187349) (lf 16443187349)) (node (lf 103972048137830297584074776) (lf 1153022669206519822) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260685) (lf 127555965943868) (lf 3260685) (lf 3260685))) (node (node (lf 10404368998033136959498) (lf 13825245262) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523341855) (lf 1135024762163773526) (lf 8523341855) (lf 8523341855)) (node (lf 2097377) (lf 972859988789952534) (lf 2097377) (lf 2097377)) (lf 3195205)) (node (node (lf 127005338427555) (lf 7822257243650597011486) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 15234367520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 84668704227354) (lf 16980484269) (lf 16980484269)) (lf 3424627))) (node (node (node (lf 1138699) (lf 1135009369605242938) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 9298113871936450363438) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 1044939576550342668) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 7969840213335401267248) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 117659421818926) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 1008908578629353530) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107521051) (lf 693635708623208468) (lf 6107521051) (lf 6107521051)) (node (lf 3227927) (lf 140750642348100) (lf 3227927) (lf 3227927))) (node (node (lf 52229017165847) (lf 123159664394326) (lf 52229017165847) (lf 52229017165847)) (node (lf 139650796044462) (lf 9298194964217533874272) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288167) (lf 6936804516513626652694) (lf 135805324288167) (lf 135805324288167)) (lf 3244369)) (node (node (lf 15637749927) (lf 1008893184392773662) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 855780694478536752) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 96762392346656) (lf 16040911023) (lf 16040911023)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 14228168788) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 1135001672419295276) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 127558584303704) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 140750239547424) (lf 2056437) (lf 2056437))) (node (node (lf 112711552868493) (lf 8926462042) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 102262098051126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1044917586451677198) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 1153040263674527792) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84023517546404981246148614) (lf 16912449590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 9298194953222417596492) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 1044936278552281108) (lf 53332690001951) (lf 53332690001951)) (lf 3391789)) (node (node (lf 104464276209814) (lf 917604) (lf 104464276209814) (lf 104464276209814)) (node (lf 13624713411) (lf 124804502126612) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 127553415921686) (lf 811083) (lf 811083)) (lf 3342685))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 963864884297777196) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 1044917586317459468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131109) (lf 17181769760) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198697611) (lf 10603937822) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824083) (lf 1135024762163740726) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 1044925283033186318) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3416479) (lf 1153029269094957112) (lf 3416479) (lf 3416479))) (node (node (lf 3825475609) (lf 117661435084876) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 963886876006727764) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 7010456384819777716246) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 10773096719422698307588) (lf 8264916051025648255006) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 47834058006599) (lf 140754333909014) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023323630321834) (lf 7231916395095520575514) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391851))) (node (node (node (lf 1646727) (lf 112159112134710) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 837765194242801710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418129) (lf 792710505600253964) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 140753058971686) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (node (lf 1098981675520901284) (lf 9298086856935755857978) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 123709622509769) (lf 1153025967741452302) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 140750105591868) (lf 3211535) (lf 3211535))) (node (node (lf 86871821664394) (lf 138552290541646) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576082975) (lf 1144031961552912470) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 6936714444521079078934) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 1035923583082487942) (lf 7600977379558972555294) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 17181728800) (lf 4899528773) (lf 4899528773)) (node (lf 7584211047) (lf 140747823890458) (lf 7584211047) (lf 7584211047)) (lf 3408249))) (node (node (node (lf 9597722763) (lf 112159112331340) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 9298122879135705120814) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 127552744718348) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089211) (lf 855780691592855600) (lf 2089211) (lf 2089211))) (node (node (lf 14161207443) (lf 126455514972206) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 8265069198701746569292) (lf 3825655833) (lf 3825655833)) (node (lf 8389402715) (lf 882786895388737556) (lf 8389402715) (lf 8389402715)) (node (lf 3244315) (lf 140750776565830) (lf 3244315) (lf 3244315))) (node (node (lf 17044242358287) (lf 14362280022) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228358193) (lf 138546787582052) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394310) (lf 1044936278686498838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424599)) (node (node (lf 12416589993) (lf 1008893184661258270) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 140754334122032) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662171728) (lf 140749299908640) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p30348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf62355c67f0d551ab633f86ac8d4f19fc35346af8cfe1aba0efc04703bd071e01b81c686571a04195468f8cfa1a3a053c033014d028e01980a28377158c0dd43a78ac20e9a08ac0350229031e02180c68197010c06545838abe160a094c045025104ae022812a825f0114097412d808a04b2064c0430191030e02180c2818b010c06240a580660292054c0330151049e02281268b03157c2c0457f8abe15fa1dac03907690ece01c83b2877300e41dc43b780720eda1ddc03907750c8e3408322864b1a0419243278d020c9a194c68106511a4633e86908d1b19f4346468b8cfa1a2a35ec0470f7d004635e8010a04f030c0449025811616fa528ca51052e0a6450c4a51952a0a4c528447987ae15841d1863888ef11dc23c8028a04716e42db80911f153abe7258e6105de35a273ece151d5e0e3c73e5021804a0074206501f8bce15ba80ec043008e0a225bec55b0aba2df280dced1071e38f280cc5210a2e2cba809d0131299405e201844aa02b006400d815ea02725c4280898ea023232c0d3899aa01f3c4c3d4473b8aba17ac33081cd0add1b16362873aa01b190c2e586858cea1a12390c7cf0e41402e1068fd0a01308e42df50078a521a5a7d0c6751f421a12802c4b10c71400e105832f1fa1400639587409e5b3cb430d47258ffa1c927ffc1e517d93fbe7f780569ffb015c7f7809a9ff716d412d4ff99e521d2a3dbc7b70fc61db23d7c7cf0f5d3fde2f3856c8d971f6c36580568e171dec0d687490e153f9e02b8fe7037d30461c28c109feb09e40ed4ff3896e068a379c7eb0de51f563f987d50c353fae0d68feb0ded3fc63c386e98fda1ba27f7cfe90d912d2627f8b4896272d042868b12969314142818b0a963703b408e4b17962e3fbc58d850116913fbe27d84fd16192c5e5b08b170a0e2d127b2c149024d1b4e7b286d28e6b1f8c39a47d78fc61f5c30d4fed8e061b763f586dc8f1306b43c48feb8fb61c1a594cfeb16522d5a7f5c5290a662cba7f4c7ed0da53f9e38786c89fcb140c4c34f159e2a0e420b1c14f00e905860b1801d02c12ca62968b289fc7082c1998310893b0c443a284f8892f125c311849c9fc30e8c1ce84949fbf0afc15e8f969f3719fc2fd8f9a8e8b1d143aa87988d5319fc33285f30d513e0633d835d1f513db633e8f6c8eff1f8c3bf47bd8b4a17fc7c087bc8edf1e9c3b74fdd8eaa1d127edc7370f731f3c3dc4f718cf60d747b84fd9852609c27ebc67b05620d6c18646998cee1a6430a830c9fab3ca43f74fd385220a1a7e8c67b068a3dc27e7c07305593f361a48f169f9717247bc47698ffa1da27e4c6590bce1a5a7e3c0e501893f161e1856c9f87100c2114fc187e601d237ec7eb0df91b3636680569f7f11bc2564fb189b23ec27dec68106de1ab27ddc5790b151b16362871c9f73178434b47c18f8216923f8c6670d4d1afe35f87f09f6f114c3014fb58d0208741b785fb0d5e18b41954fb38182112a7d8c47109853ebe340821d06de17ec191862d0d5d1e3e3fe878e8d3b19dc34e4fad8bda1a727d5c7f10fe61d327d4c65d0d353e9e07d812e89d3192424c44e789ce01c427444c788e611d401442a98d020dc435742a7855201ac15344c1898e18ac2604fa58bde19dc32e83670d313e8e205840900513e863968f9f8cee19642f386988ae315742b84f9d8abe17d41e886690b053e6e1b786a88f7f157c2b181da8f2f1b143de85a48e4f169413787bf0fe61c9a360c6c10f2d3e663f987909f2f101c20280289f2b00940af4f938c720e9604783a5020600a27c8c2990c013e3e32484d909313e367bb88009f1715842b180289f13196c29986969f0f1fc43f987c89f0b3c4c3e34f758b923dd43008f838e4a3e063fe87c69eff17647a84f7d8bc23dee33b86989ef30a643014f6b818208741b6828a8ff70874145472d9ed61fea361c6c30e591ca63948f778fc61eda7bac209052a09ba78ccf190b493dce07382aa9ee30ac41864f6f841a0ac418946978cee1a5a7b6c6490d153dae3fe87ee8e571f3c39546cd8f8a1b32173c39d07a90b7616e862505cd3da602381f304f20762050c033049202827b3c6e91ecb1fb43824f6381f203dc31c4f61856e0c8a7afcdfd03de381a7a1c57907de3d0a2bdc55f0af616fa7aec1b1038d3d6e16e8f5983fa162a7abc2e10c9a0eda7aac0490742100c1e94f539c4a0f947194bd597aa0f845eb4f518d02085c2df4f4f8bea3d3620185be9e83084c7a040018016000424483ac9e9737ac0f28de29e87011c7a14f498012000411581be9e8f011c0fa80749e8b0dd42fd83789e87077401383d69e8317dc1444f3f80920fbc03a4f3d8abe19fc33286389e77093c79b4f39860a01c42c64f3780660282387c7ed0e1d005e02380169e6b07c402381b103b93cc613c8f309e67011c0fa801783ba005c03a4f31808e07cc0ef475f8fd61d7a797c7ef0d8a1cec3e9830d0b42186a2c9c5930b2e186c1868f2d8fae1f8c39f4f2b8bfa113a794c7fd0e753c9e15b82e48ea71b0c3a94f2582a60c4a790c30f0c1a3c82791c7ff0e7b1fcc39e46938cfa1a4a790c3110b2e1a1278fc6dd0fd61dca78ec6770bde082434c8f1b8b4a1ffc78cc7f30f7d173e31e85cf0d093c5e33c815306213c563a58f138ffa1fea788c6490d25161e034806f055916162c280730b0d) (ReplayFast.packedGroup 6 0x44c6076810aa25f042c86b87cc85b70b6c7b1512d83e20762895c49102291b66029804f00aa06fc38986ef0db204240038094a243014c0278009001a4482894c4b70255449e035858aa24b15d42c5512381ea0452890c0952196042a88fc0ef0215446688c80988f471b8c3d1511d8102028a88dc0790166025c88ccfe90dbd445e03484ec8dff03c40ab811d0dee1bfa88ac48f076d444e03d809502ae1bf4368511180fe038c06246999e263ca434c510f8cf618443d2874110061a62308c6110c2e44367bd8f230619442e7d190d4a21307ec0e351078a0a250a882c173026643e407886e10dee04720e9c1af03a615ac2c54fc180723f02881c37701820de23f3c79f0cd91e0e3c187e6a20311bc2358b44a1ff195c32a8abea1fb1b243ee50fb81a603446fb50f980fa02ca87bc0df01aa32ba684c02d006200bc68450f587d2306a879c14b05c943c613e837aa1df120c08550ed80e201cc18250e980d643a2875c14706093e3632c8f9f1f1a1f12874c0690609439e10682708ffb0fac3fe50e58cb23e7c3dd90e38f3e2002870c1af037d437e12281c6a1bb008479b5069856e0ca48348324a1b7085c19350d985220a2286bc6e90de943562fa85bea1a702040af50d182fe32ca867c64b06760adc34685af065143361b7821d1f3618b419550cb8dae1bb2864c0690555431e10e832aa18b194434d50c38bae0cf434650c181f604a23f0c3310fc142fe2eb868ca17b193431c50bb837a159a85cc5f50cd20f442bf50b787ea163a85ac5ef0d3942ce1af820d0fa542c610985bea15f17ec1b786aea15b0c0433750ab863618e22d2c6c30b4942a63348638a14f100c82dc5f520b542963348582895b046426684aca147051409350a19f1a1cea7edc661039a1cec7ed82f6a13f157433087d6a13b0adc192509b8f3e19ba84cc0af0be209c26c8c16b02de364284bc6cb0dc1425608c8fbea12716f412e50918232198c7df508f87fe02bc2f8843ca11b0ac4187508b829204b2844c1b900513e4e35286a31f263d42843c5a309f142161498390a10711c424c50818c9a0b8283fc2b705c141f618b8160a0f7199c35750598a72416283cc2510b7d41de03484eea0eb0cec3495073865e082c18850718bfa16fa837c79f0e7d41b610b8322a0d70adc31c5069843a0dea833c0890195419610b8f5ca0c70884830c223098d417e0418f36a0a71944829505d8386096282dc3d1088941661ab8faca0af19942f986a6a0ab174419a8684a0a70d5c34d5051899619aa827c72d0d0941362ed85bea09707241de8582a0930e741e950478d0a3f5418750458be619941f683f50afd410e2f986650b0615fc820c1f70b1d40fe2388494a07b07dc0ec4057875a1d7402b503b8c7e159281cc7db206f19ac81ac77d0fb940ce10e828ea0630bf416f502f810e030a816c6bf0fbd40ae0fd8304a05303ec813c147024d1eee31f866c8edf080c2c6443f87fe11bc3da87bb1f321dbc3c184f9087e05fc257501f85160a3410d81dc9ffb08741914ff7810e032a7fad01b1d453f8e0438fbc9f8f021c0624fc5880611127d4c5fb0fe13dd62fd86ac9edf17e43f84f578baa1a2a7a4c3bd0ad93ce62ea84289e4b03ec0934f218a062b123bfc2010b191db62fc86a689571db43bf84aa9637039406444478b66111a3fec39d07ad1fce266866a8fdb00ac7fe449d8cf612723f5c0391ead1f8e02190268b2b0a547ba45938b2a164a3f0c6751e411f6e32f8fc48fb307fc79c47d38cf63c923e7c55d203d1f3601e8b1a8f8b15747fb47c3808e3fd23e0c67b1fc51ece1ac8f6e8f5b19dc7d447ab83d63d22188c67b062115962ad8564821300b4084456d8aba15b20dfc02f037d0eb601883ac813300ac04c40958056025204bc02b012d026e015809a823f00f408f411d807a0472090c03d0241046e01e811a816300ec05840b3807602ca05ac03b0169074601f81d083a700fc0e941cf807e073a086c02d0219042e016810a878f01041e343c580820f121e4c04107911a6e33b869a8e3f1fcc38f47a78fe61eaa364c7fd0d911df63fe87b28ef31ff43be47318ffa1cc2380c7fd0e011d6e3e2875a8e331f1438c47118f8a1c4236bc7c50dad1b8e3e286e28ecb1f143bc47638f8a1d923acc7db0eb11c5e3ed87168def1f6c37b46eb8fb61baa3aac7db0ec51ce63aa87388e471d5439147838f4e1e0a3d2c7cf0f811e863e787cc8f3f1f8c3f0479b8fc61eb23a4c7490f3d1d763a4875c8f1b1d243c6477b8e921dea397c7a50e5d1c6e3d2871a8e271e9438947918fda1e6a3abc7ed0ead00463f580108e2b1fac3d046cf8fd61c5230dc7d90c351b263e9861a8b4b1f0c2d240578d9e015a363c6c900ad1a7e36380568c2b177c2b7c55d0add0d8e298836302a60c3c30c86770622168c30a859d0d3e1ffc3f9879109f13eb633b8fac861b19ec18643138cf60c4a187c67b061d173e33a85ce8d3f19dc34f44f98cf213e22b3c55b0acd15a62ad85689ecb01147b24fbd80863f1a7d3c5fb1f791fc633f87f08143039c0504f118cfa3c42173c04905cd3dae2fe8f6a9f1301147d34f618bda3e227aec6811ec13d0e0f88f5c8f7f07dc7a141d9808e07620edc04703b5077602381dc83c3011c0f043d780920f5a1edc04907b50f5602483d487a701241e943d98092)) (q (ReplayFast.packedGroup 6 0x385c1c18e00a2d704646ac50398bc6157481c51699b423b44803c147025910963be87ee861723e4185916911f6104c48285c5232246c4342850511e2100c21288ff0abe17d47bf8335119d10962f0916911f6104c482916b061646442e291b1200e23dc7e488010f3e200c3d787ff08de196c28288f10806140c47a8685065a19dc40888130aba46e43ea82af236e12547e1842520c611d483085a701020c8c0af81990895401e20989050a0a23c4201900720b61ea447f8f13230546c62f0916911f61fbc7898fc911ee45ac3fb87af200d46be1e88669097d460e8c28f9ea00f104c48285c52322140c47a847109b212541d491b29f93196c803430ba2d223ec20989050b8a46444798fc911f246a447a847111ee3d843ff830b0d7e1a12185d1910a060c2c47a4fc9a2d223ec20989050b8a45ac47991af236223fc32c8fc9100620043d7879f230623d48dc91bba36e12528dcd191099619ac48151b7875246448d9c56511f946c68b488fb082624148b588f3236223dc32d8f61236618b448185c523221ffc35f8685065a464481888fca36b1e7c82851b3a2d6157c835c68120d546c62af86810cd241aa8d7c52d11f1460e8d488f8a2d745a447d8413120a193447c850311e945a68b589030bc2460c34b9169120a20043cf88030f420cec2f08f91235e175c46751af8ca2104c47d91910cd6134478888f49e9f157c7a751ad82a635228d5cfdd100e3dea8d4c50309f623ec8d3c413120946968b7866aa34719ac81a856ca3430aec7b182e48827192c209519f9ef616741864413882623e28cdcf91233319b48cac79f0f9541d614c82328827104c48089030d62241c8ca88ef233241d27c8c5c91f2146662f086510b5e17042eb8689119e0a6430087c71e263dec1a18f5ca32b104c48086b1120e1784481865106963dec40187a1232a17042eb8f91119d465620986b1120e240c32889010bc20d2c7bd87ff0e7a46542d18693065a13dc188519588261ac448389010d2646541059198a32b0cb48ca85c923330cfc467441392021a3c7ab88f1065a1a2c2eb88cf067623bc33d820b11fa156c46785c723360a642c291990c021f2438f8f19082608d28cec7970e39466e46782a705323a928ccc5e120ae241a8cbc3f3076946562f0834b221d464e0a981191a91464647e863f1205463e04c8900a31b0c041a2900323173fe41c8518985320e428c3c20b119d46161a888ec9edb1ac47b651838a2e23e28c0c65711d945fe2f0865122ce3dea185c7ff1f32200433a832d1022204c234847111ee23e432d853307fe13e40a8906111de0c2c3eb855b11f9418631b914720c20ca2818c80310021ebc3cf85670cda06f4818517d8c5a0b7a8bdd16d100545e615b8f2705be052c08a51778f4e1f223f3c7e7100145d62b39173a2de19b28b8c47109d945be3d387dea1771ebc85d516d8f4218028b5c65d11d945a627f88f8a2cf3e142ff50d582fe446a7aac3d707a63d5486a51658256458e07f80fd0c71458603f80e31e6e028c88880c322bf100c2fe914ea2bb1214898515b8b4e16cc213442d885a16b4212470b81be1c2c2325147857a0884194514587be0e6c08591470759450e06f87070eee06b42328169085e4442864c6f30d9e046c0e7816904c6030a2bac575096a0f5a786c0d7005600f407689cf8d8e1ba408547ed8b5e16f4214444d8046007c0b24447888e11320d4c5f30d5d026604c87ed00e201cc0d48ea3060a406a0d4c7ed00e601c403680991c7a0aac15685fb060a1ab476882791cba07a40d447ed813238f43f690570a7e3c242a88f0d04ea3c3a3aec54d1e19151e1d6875d0db509d64e7858c81331fb42a2809920ae14fc13a84ed00de163471f42758a8238e204cc09900e201cc8a28e351c7e151c1fa8e388133026422b82748133026422e82758a8a38d204cc7ed0132151429f8dff01ce38d42a38e3904ea0aac5efc073139f01bc276427597be19fc2fd915322ba1ab465e827904ea37b486484ed029e05242c38e091aba09340c682ef0b7e273420189cea1930fd471f4099813203340d58dff189e033c65e915d0556080471f40998fda450c8ad8545189e32f48b08e0922be026236fc06f2191026603c80b30dc21b7c37b87171fd2026411382a70b0e098c2fd9153025a1ab46ae8279026a37b40f482ef001b046c00681cea2c301e40ff915f01661b7c7f48099044e161c182515f82d2061c0c68db91f1235728adc0e522ba0aac1008e3f01ca4574155807320ae15248ad515d8bf609f4356515b8efe3c2a8acc5851e1d455e2fc9016a2ab18743158498a2a717ec1b986aca2a3169c2d98428a29f1764858511389ea444a8a3c75d0de11fb63f682971f523dbc8a38f0911e6145447c51478fda0a5c7d48f6f228d453678785491e15452e1fa858ca293053c1825145860a45128a3c45711e545161c78ecb0a92406a3f6cfa90fda38f42a18e34a23303ec7b247ed8fda320e75185491d311fb60d581a7054e089c88c82ab03c607fc0f985450353089c0d581a91e123b4472e845d08c20e2c01f87ed1dbe0924641511981ce03942a28f09190633a422b845d00f2446405951438a8a37fa8a0c073055544fe2d685bd04b144f62eb913b8c961a4a89cc203216d44de245848f0c7144d6080808106360592899c1010c71) (ReplayFast.packedGroup 6 0x343c02a805101d64a5473b848502161b9c3af83c7094639e294ace7b03c642da949ce61028e078c1825285a50a331a948c0c5198d4a3e07f82c28397078c379875f01d6008c253811f079215ac0e581dd1c954a360b9816d1ad203ec6de47a3873a0fac1d9453d81aa10d42a184f501661e8c29e528b81b6105c04b528980f6025a935c13902ee49fa918c66724791d563bb87750eaa3fa493583e107893fae099816b1fd6047290cc13124624862943c3f100e94a161418e6ea5070fb41e95271a4e239e2940cbf117e605a40b99161198d49fe076922aa4fb03ec095527780fe038c05152719be249c493ac0df1ce949c626c8df124e249d429f81ad24ee39d293dc1fd1e7d49e672581f71cf549de38286e90e061b7426c8df124e249d427184e50a7e11ec93b8e710922343c085911f01d6001c0768dbd249e35a46638195025149de38487650e0a1d5c1f284150e160eb4930842f07320f4c739527182d205c40bb9270a4eb37c426c84e5027204cc6878d6924e703cc09552719ad243046de526f89ea061c45f526d8bf21ab2897c4a9225d49ae0058096a4d307a40f28e6105a63902933c015003601d2932c013003201d2931cf6302290b0e16a82c30c7149861f0843108c9003e00780070836151c04b525f8836025a92ec39f0769496e0038096a4b301041cd8056a4af05dc8f95255873a1ff41e992538bea160288fc139223d49460818164810b020c04285bea49f10d40bd80b2a49b0fcc1db524b886602ca4e7c02d139d4926016813d07d2273a923c199205d491612582a6a25703d489552438c921a3a860c149218149060718f36a47f11c4264523d8bf21aba90bc447080611148a885fd242d2d261b981d8962f18f434246998696082c34c4b13867e44f2584cb49162e2c4c284850b16112d265a48b16a027404c91e923f0a1a250291fc965247b140c282893ca477110422185be84ff09dc13f85bea47303bc2449144a46f129c08e471b81de0422389c3f30b1d06fe0d7871b0e2606fc14981cea46b04cc078816b1fd6046a919c0ef027a120c7f8c10b1fe21352897c13101da060c8975231a1ae042a917c06900da13aa916c08904ee031a915c1ad1ece042a914c27b03b6007c063522780620f9c3664c7380fa02c2634cc6907160e146394c6998ce0e04634522584b2097c07380a2a447129c5de522181ae026a882c0d12209487e0218059051e0aaa90ec0d11731486e098921981da046a7ffcc1307ca306a5f3cfff17cd485e03f80c2a42b00dc019825e980316e431a862104ba47941704befa42a30041c68beea42b0e2c1c78bf0a4270514079811497a72f445e98389179d48462eb833f0c421a4a879d0f306093f9e0d78fe68e8f1bac3a3520fa1c63e7a906c0d701be2e12905c0e504fa0aaa904c01900b2028a903c1ff0609481603f80c6a4072ff40f38beca4031be408e51fb81ae01ec8fd51ff84ce2e6a8bfc5c322fd47f606b807b02d647ee04a91f98da606b28fbd1ed17b947d62eb868aa3e704cc08e51f1808200f45dc51ef8172112a8f6c55f0b09305e2a7854d182d204e408881300e9479601a91e4a3d7301c1c78bfca3d3077414351e78d9e1a7a8f2c0f501023e2a8f1c5e10ca23dea7ddc3ef1f7544a60a49128a3c311d409551dd829212dc8ee4fbb83ee3eea8efc39d076d47761f684ea8afb15f40ee44bd825612ee25d84bd0c71476e668838f19ad476638286e90211475e07991d5828a04aa8e9c6491ead47460738f36a39f0af41108322a39b160c81e857e9c93176412f4c7598ea39241168e78a39711bc27c509b86a21eb4180909b1001472632e8f7a86170c2c48051c7867644ea8e2c5cb2061470e2af8669217946c619d8690a17b11c485e4f4d871619ba3edd04f0d2d1e9e2ae87da861723e48e18f4d0f4e0c2c48385f911e6149c8d851c39e9a1e9c315830b120e0aa4458852b236346c447b4f4da3223d343fa879f11da240c8ddc657060219b27a6cf4d082624142e287a70c6618dc311830b120e464440888130d02415434285030a0a233c19688f511e2085c2ec8f5d08e211d4830837111ee057c476812f1162007c08c8f931b413d367a68902a36717e41544f4d91f61e9c1858907238624148d988f70caa133c8dd91c511e618cc40888130d0213ec27e88f511e2418c2ea8f4ca38b46442f184fb09fa23d447885d51e2219ac19e87e5119e47063d08f90a37719548c885f90be623cc81c88fea3671e9c8d8c4712361460635d8f6e8f4f1e9c8d988fe9e9341547c38f908f4f47044828903230223dc32a88f90616241c8c885df0f4e23cc2fc88ed0602141433688f10fca100c3dc8f4908891e9e2ef855d0caa17148c887db2072140c3da84cb11ea1e9c32691baa38713fc47d51c18676104c47d88f909f623d427e86490d26175447851bf9d060e0473c51bd89f623d28c0c903236623fc2ef830b120e199c8c088f9232223b48de86ab060219b43f287b90f4215b47c883bd119e12fc8df833d227946fe48286bb0a06136447a51bd91da240c8d988ff0bbe0c2c4838667230246441b883010cda1f943dc87a10ada3e441de88cf097e132410b8f65057e03ec8dcc339065146ce185890711f20adc8d98f3ca36f0f4485c91af0992160c7b281f7004607628d9c64d236346a447a51839bee))) (q (q (ReplayFast.packedGroup 6 0x315c08e80311ce20efc07183c71cee15447b18fea878f006c00a814d250d0efe08e8df100aa03cc6b480f51b7a05ac0ce8808823b009402a80f701f20b0c6f880df01e635a409980f51b7a05ac01e805101d6008c34f86dd0de6046c08e849f077e39cc1e38cc721f231cc217826307a60764038875a878f01540798d691be204cc01e802501ee03e416180df00a21a7c1df8e7301d603d46de815718ae006c00a80e3078e39dc0a684a387da01d21e3c05100aa03d46de80f31ad237c401280f701f20b0c099803d01be05ac36687090aa206b21dfc05501e635a40758df1026603d46de816b0de615e408e42d580fa492a161c3dd07c239ec1618e7282af01ec01580df026605ac01e869f0d9a1b1c37e87091fd2055c0d684fd012d0b0e5f88bf307ca0fa47388e77222a15d431c405580aa39ea130c6f50dd243ba0e9c6cd03971c240d640b58a9e06b2056c07b01b63fbc94540559a1e0b540e580ad00aa3904687802d00a203ac00d801504c239dc1fa8df1016a01d42be80cd01c6127c6638e75251a074c3e68d6901f612dc6de8e7300fa0f8484b924a83a71bd437986e90e06042c0d6847b0a7e13ba05acdf107ea02b4016805101d6008c0a4814f1ad2398408486e70dda1b7437986cf09460e147398e6f03a60b0c3b081d90d9a098c1418cc7251a02d41df87cc858703ac08486e70de637c4940811a83a7392c75781d284c3343c0758483015a014473a924901be37c20e5cd0f015a315c13082c3078e39dc09e858f00a203ac1ee81cb139d0f1e056805101d6006c00a802507ea445473885771ad204c408586e70de6129c03a80cd078e273a253c13100a2129c6f88e7307be3c322bed29509d515de1fa80ad00a203ac00d8015029201d406682d5139e0f7c73983c9896e4a548ee42d5827237c2161cd0f17e22fcc16a8131027a04ec6b48e771cc20b0c8b142d598ae072c6878261015a03ac02889cf07ba163a130cd0f04c211ec687802507ea12241db8e7084c3120c73b425784ae16bc130405580aa37c2161c4b9252d02b601183c880ab02b46b480ff004a0b0c738924d00aa0b52161c2c31ce90f26020803f1ce63eec72542c3815a35a407d8dbd1a1e037c1e48e7702920fd416143c981be04e407584850aa248ac0b88e788587343c0568d6902720b0c02880eb079211ec93889cf09da010425b8e72879302b46b48bf117e60b0c07e8d0f005a01448ee84eb1ce6127c25c8041251e39e434f8f5b08621d7c2b583c885872fc45f9857d1ce6047c1e38e70815b2fc45f980ad1ce6047c73882c3078f0f9473a42c3815a39cc1f78d0f026200f40168051004a0f1c2ba8577019a1a7c37982c3094637c2161c01d003600540118bf117e64a5c23b82c28aef04c401e802d00a2005479f8577094f37c40a784a381d639e408b817724ae046c24f87bf1d5d0f1e73b8bf317e202b4739811f1ce2343c098803d005a01448ae84a30dd9047e1f7801d003600540118025249a131c15d864d224a18e2056cd0f003a006c00a8023004a15f408f8e77015a39c492684c705ab193424c41cb81b639d2056c131005a0e6c8ae84a7007a0144075801d0dce1bb43af86f30d9a0f1491b80cd085e02b40b49290823f15f408f8d0f026200f4016805117e22fcc1fa80551ce20e6c3b0869f0ebe072c15d82d51eb615ac1e3849f21011d8608b801b002a008c0668075029e39847578df105da076406892848eb70c14757457d87c60f7c73b80551ce1047e6878131005a047c2bcc4a91cf1047e01e805101d6047c2bbc6f909471b3416dd2751be10b5615d83f5003a006c00a802325260b542c584772151072e15d83f517e61934170929d252d01561fa8025249a0aec93487ea80a3128c6b48e7b00a20fbc1fa83f31ce639dc73880550eb6343a02ac1cb1cc239ec0f68e4103d2392c0f1802317e22fcc02a40518396398473d81ed1c8207a472581e300462fc45f9805100ab15dc16d4051804a072c7308e7b0afa49347388d0f03d2392c2518d6900aa014402680eb05763d6c2b585791ce60e6c3ad8e772102127c1e387610dd21224085508189ce14fc6f8848924d639e22bec1cb057642020e5ce7b00360054011801d0afa131c0f18bf117e6044468781cb1ce60fbc7dd8e4b03ca390489282c2839715f423d84a31ad2015402881e301d6042c37386f10de61e3494d8e7124d239dc25381cb246e13542918e78a4d30fcc5f99269252d4a768e1858aa53715f42518d6903c62fcc3ad8e77252e0fd4934c58b0576470a2bed2691a1e39ec2be8e73094635a40f18025249a39c43ad929ca4d339ec15d81e300462fc45f980f905ae49a431c8e4b0aef15dc0ee475b894e0154028915d090a1b9c37686f10ebe1d6c3c6929b09a94a768a48e769f7715e40ee457da53a39dc7dd857d1a1e37c494f8e7aa3b347640d6529f894635a402a805101d600949268e71090a457437386f10de61e3494f91f3034e135294fc4a31ad23d8e2528e788afb078c0118bf117e63d8c934857d1c953eee311861d17e22fcc1618e4103ca392c7dd8e7aa53b078c8a4529b80aa0e6c1e283ad08a239d294cc3ef07ad4a5e0a783f525264a5693884eca527053c1fa84ea89474a4c73d81e3004607a472581dd0af239cc0128bf117e615dc8b1864d249a39c41cd856b01e6) (ReplayFast.packedGroup 6 0x170c8bd91e30522200c85d8258a2130adc884529d8c96473c15b9065064a442694e80f51e4e4424170529d856e45e40e3806f03f60454170529b87de163a94bc20d0562073494ac2f704de1cac39b517d8c3a45f282ec21520b94a460a38128a51f08747ae528d852e45ea803ccd7200e3282065cff701960224194528781e604a2942c64325033fac93fd195237549e632e8f131e523dec2ce8fd0956f194432e8ab685ff201c3a988010e6a0bfc1c9813305f13fae2f28feaa4eb17642155271806e019401a8063060a0b72879d0f305bd49ae01480491fe149a60e181baa4b3170c3d787a1226210542ff4fd78d0a3f547eb5099a2f619441c4924e8b4b0ffc2d29098a4ab48b48a3524f8fce478a925c2030b1d45ee2f085c322f6478a924c331041a40347ea8fd0a4830cc434287ef1e520d2c32e8fd10b3a413a309c53102a61a7434d859d0b36184c24e523787de0f4a916c01f0046057a8cec2950412467411a5199a3321802915d0e323c5413e8278f7a93d727ac2988b42a217157c88541bf83da06fa914c13324fd055e06d8156a43f0f7c92c521980ba487a600c5a91801426e328909aa40b04e4915443f8a5e10fa256c663095911e60248478a15319748544e41819e39023f5c0d70fd51e362e2878c9fd717143af4699865e1a6229ec0f11fd501f603e853c8afb19442be51fd8a8a49aa86ac0cf21a9428e07990a2a297080c8a5427587ea09d2308c5990c2116562f28594a12f0ac484b4ff18be63fc28e4c5e123910b5606a82d4a3f3035492751df87d649528eec137246d46ae09991fca31b0394914515d8272042a88dc0cf2235441e27f91068f77194c3dd424581ce091281cc14920711d5619d8754a2570534895471383fa1c4a899c667215d43860f290e0a263170c81d47a78bd21e9a86fc1f921bd43ee06a90faa1ef038487b47cf8cb21f3a3e6c1310f991f1632c87c48f8707cc3e147b38cf61eca477c30b11dd44b603f9240a24b0394916512187d6477a88bc0e3240906a633281a8a22b1754788504987d64122173c3eb05cd3d0e01b8f42a1df17f4060828ea1530d748d58f70a12f082c1ae830c9fe319948e64cd382e605dc6694cc78576331a09ec13d1fe1423e297908ea1130cfc3484b4187922d022c8c5910b2e4432840c3f509dd058e0ff8162814b0ed401080a4848b07e412282aca07312e40954fef8faa1ccc17b4fbb8baa1a4a7b1c3f30b153d6e0ca8fc69e3f008c0954f0d80e601b41564eaf8b5a112a738c1ff0dbe0c12002c0310eb21b2c00283ac9cdf039c37a4e6181ca40ba6c3c0cf00f210d42a4924f1e3e11926c1c5b50b7a113a027c04f1b060f946c34e4b80de163a36cd1210db1390620d911a9b13410c2c24bb589ea2ed26c2c2810b7d31ce0b68c729abf169c2da8258809f013c6c283e11b0d06e60dc822499e70f244c28965176f14244c74bb58a8a26122bac08f011a16fa1f4c39d0769047e047840c809f0e741ee83b5073a0f746c383e91b12363488a8575023e00e45db8bb5009e107c2108cf3226e46840248d5f010642226afc5bf0ae61612679c3dd23bd013e1ee804f23bd331e15c802897e70f244c247eb886a05ec88d404f823e30f46c383e91b12357c2488cf308f6103c6c68053009e0f7408686ed0dae026c1168d69036b08042c7411f873a012401c83dd176e2ed43f58d8707d236246c683b503fa15d49269137036a047c8a887ed038e3e5c2ec85be97e31c140d647eb9b0e0e743f5804900720f745db8bb507d236246c683b503fa15d408f9137036a071c04e80288fd749346c647db836244b23dfc32f23191e8e15c82bb1f451e3614c90550ec33e1c301475f852e18023adc6dd0de602cc003811a851b01b488b4285851a16d414242718bca09c23aacf5d0c961c6e2d786928af315e421146fd8ac20eda37ac0811e6d0f261e484fb09fe25c234fc65f099a40e22bec63d0fb515e62ec8f370859154607692188793266c281896685b704c489842c3a38604520abd26108621d5202ac3b30f460e7c222405180aa01cc03783c9093e15e40ab8d6901e6343c161848305b601542a881571ad203cc687805101d6273c01f927887930f2473b81571ad203cc6878483079239dc161855102ae35a40798d0f01d6042c378878d09aa150473c43c98afa0f2473942c3804a055c6b480ff01fa0b0c73a43c982ae35a402a806f00e60f222bec1571ad201540378073004a2fc45f9869f07c60f7c73b8e71222a15f425c91628d3f15440ab8d6901e6343c07d8dbd0e36015434f8cc700d6007437a80c5018617f421783bd00e60094373875f078a0e6c7388fc507691bd60ab8d69024a055c6b480fb1b7a39e427a89748d3f01042a881571ad203cc687802d01f636f4028869f0d9a1bb438d469f81aa39d22a8c1571ad203cc6878055027639841018e7a82af055c02a8073093e01bc2a885798afa39da2bbc3d324a60f5a081c103226515467b18156894f106403c80cf012d055e0ab8df0878f08fc2df4157807a014407580250266055c6de8103020203d4687802d1cea037c16186cd0df2495c73c415782ae39d21dfc1af039d055e07580df0a9e3faa08ec03107ca1b3202ac0551ce901ee06b807b23f2025a02acdf100aa03cc6b480f51b7a03e407b805101d6009406f82c302ae)) (q (ReplayFast.packedGroup 6 0x4afe2f185c30756114c8bbd13122ee17fa028d1bf12424afc8df805125af4ae447552d58b0e481a95fd1bf257d4a6e2c0929b0b05014602891bf127149fe2ef927e9fa707247e983908e5309bc394856ea317083414b918b06194b4e2ae86532561085615c8214a5a317cc3328580a59f1f7c8dd52cd8e7e4b2e3cf91ba8f3319ec3c987990fae3f742d0831287670fc41d952c98c0a1d028a1c6cb228510fe1e1843f0f4d4b1e8c58fd0a4d338ec65d818d1ab5085610a9268a58716b42de825ea37f1ac44d980511b161ac44c786410d6211b448f91bf13454ae614c87bea56f0a641ca516f8c820eac8dd916f2261473e0d48584a37f156c33d82b12571369e0a9898e9b171ac449b4d7d88960fdc3d244118822180a66cc32f11d133160108cc4999305ec6644b1d8b8e170c58e4cd3880610a2658ccb113ba0d1c4e54cc5804a059a658c34906a6298a510c3ab255513ce6fd8da50306352a25ec5d30f49014625e8a210d6201448df836f09e52fd61c68bf4873f0e7c20644f3935e0a5c482405189e6014464bc36f1f6d32561c58bf597ea362c0bd8c9697eb05dc0b98cd897671d1c7028d4d031a32c23a3ccd31afa05ec64a41079b4e38140c18d4c80a346fc27986b108f64adc18b832100a239c436f912305ba0714155806d0b1e1d1c0838d1e80a31ac4028874793660cde180891e80a30c8418b8371044e1ac423d8bf521d2491c19b8051119636ec07d8cc480a3491c0288d152586322a19bc14b2245014618b83070272232c5d980eb00a204243a3833697eb37bc23d81071a1a484c5fa88ca820f041c16e82e1135e26cc48f81bd0c76195c8e752c382f6232a95bd1b909e5473e8ba89a2a373085c15b91b8a37f13cc7dbc33920c9331681390e9205e36ea5d9cbb3204e049c734806902f640bc6624bb397ea2ecc87492469b7b178c7db4dbb9bf6352c0c68cae97672ecc0bb817b19252fde1808a55839a4ada390c38b1b7916966dd84f51cd113ce3588a5525861c8435885a50d4a0dbc1b888e9135e24144d9891f060220ec3a8839724aa13ca41dc5e5238113ce153898f0a0225344658839107613cc0af8f97010e2ecc297844b12bd2ece7348ccd204e05cc6b844f3931e19e44d789050bca26cc15380fb17ee05dc5d984f297ef03d468a84892556268a5face6902ee359a2d2c721251e4b0c39086b108f60a9c6f991cf11d226bc48288cb0b9217944c7820917ee2fd435885a512be46fc918852b1301473e8e78f5d0b6a0aa430e9108864f0dbc10e83269b7b39e40b88dbca5871c84963836f0d6223a44d789050bca3e443e5879f25854b1e19383250b6a4b1631686ae94ab23a414c89ae8e431c842fd8a55063a0c5c35882b708f606a4857861d258a161c8919207255a0b8a962c287039226bc4d989ab123e190418092b68e43295418b86b1054e29445fa8bf71d0613ce4748905131e13cc4d782090b9217943904a558d620adc8638a5114a9108620f84210b7d4b0e4d9891f258319048dd4a558d620cb44d9864114aa247a863c36f218d288651092bf96261aca8bac5c322e94af63e5879f2376248295dc6250d254ae632b90fd23754ad64da865712414aae2e1913122ee1802510ca210d654a7e2018fb2a53b039c05451a98b4e16cc2114f95a53e0ca2510cf9514420cec153864b146e11ec94f519b87e20eda7caca2106760a9c10e82b706513a262ea8fc294431c6c19d8a2094ab0c048dd8a4d87221d4c3f44a2188f6192c8848fbb0d26009c00f85c10772029c51089b1053226944a783ab18b628be20c8e88944329345178647075615943d787e514411c6e19d82b70c961c6c1944a2194aa46ec5104ecd8bca18025acc0211f29294e1cf83b2946f0db49474a198caa133433744bd868612f451b86b1256a419450c4a37897a26dc1a1847b25390f3e02483cf0051185603984ea897b0cec7668339068646a425e92b9123d12f610e85fb255a0adc195847b02b206a4857861d0c9e18a433384bd146e466c4d592ab039226bc2f48b590c8e18547bb87b90f961f947c891bb14a54ab67a18287051e2dfe0fc92a496b32dfc34f8b589d9b0cec359477d8efa1f1a142c287050a17f47e34ec1829204a26bdcecd1af612a47604b3d811e02042144ad18206057a50fc0450086068a50cc3430d6606a47d78a51255a2cf450c8a371f5e0d0c56881a9167a1a7c7ae85b50d5e287c3338abea56b1acc7d792b49cef39dc1c08df8a56b4ad41a6834f13954ae61a788caa56f194c2ef856f206a19b295ac9d506a6296a11ac5c904694ace216842900723e5a93fd27f1f214ac633c846d0fa92b4654b834d15a146a648f8a1f869a46a45434a198bbe0d0c91891b30c9e287c1a68a19152e172432083012331287e2ef8ad1143e2afc32085c9099a1804957d1950cd54ab654a834d159d2cf6549834d159928de5568b3d0cae28da955c287051e161c0728115055a07fc17152a9860a0b8a953c28f254b0394156519b959e2b445668abf0d3f190434f4a37946e2ab459d8b3d16720c0432085df233512f695181590d023dac0608587034612f42234427a242109a7d9c5fd1f6547261a891c8a54708741b6832aa5430d5c298869ca53f48b488450bb8102029a390cf910f2e1f1a302c5c30f5e1c843d09131046a105c30242598c7e) (ReplayFast.packedGroup 6 0xcb484b8fdd100e3e0410590a90bce17849bf863f27022cc44b68b650a52265c4d3897d166f11c49c24b31865a425c7ee88071f02082c85485ed0bce17841ae82b10cae2cac39a938116422cc459b830105f2045c5968529164e11c426c9372a70f237427e88d4a70b13648d75383a3860f4406087a31e554e06320937f865a0d7493c87dd23754df626883c8a6f70f442645379a3c63dec2f68b3aa14b0f44852524185620d7492053778cd217dc2c04237846e091c2df536f83924dba9a5c66926954dd6281892aa6e719a4261519f8bfa42c275dc6411d75167e295859e879f0f3c2c15179856e0b9407a9178966317842f68b3086cf0d9c8cf52d3a5a61f7c976447f88fe478a9b8c20b21514dbe39a82f685d30ba4336536d828e04aa3cbc20d0f2d4dae79a8286a36311b495887d70ffe1cfc7c0831389ea0c4a8d2d1a522611f4e19d8f5d0b5e46c225ec67b04160fe425e4799865a1a422cfc35b056219ec23681530f3213e42d1859f1e5a1f4a3ccc35b0562054c3cc53698ca23ee29b3c5e11f914d962ba8164a64b19042359324a6c7157c2c28c28a6c30dac7bd510d86c217bc106910c88ff156c32886770c82200c40087af0f3e11fc3eb535f818217f47d985bd05151e5e2f883f90f2d4c461ff9310a6bb16d412e5051a0a246ba9adc5e70ae14d6635d86a8a31b07cc8c65357925a4d56198899aa6a7199c31c53518d321c729a7c2c70c714d3639e86171e314a1e35d86aaa10b17949554fab9f5642120a2c145250d4d2e17c8117098547361e886690bea47329a2c355233d4cb69a288de87934cb41e45349a58a0caa393c55d0bd6073439353478d721a3a545c64b0d1d0f261e4894294972854525829315154d1619a899a95e717548e343c987922bca308c6770c2149062c89240943311ac50c93438cf61cf49a1519f8bde3dea8a0c1f103b53aee89884810cd52d8e8908eba87930f2435c8b338baa4d12595c73f16551846308861b0fae3f74595c801233d18462d086108e8b1d1427c49f793ee2ccc29c853116552cce5b1852f16652fce2f0857c9407068c0cf8087018d27de50189f70a5a27925b0c5d1066a413a579c47b19e5290e0f982a494331f7c50c483b80da45021e4cbf30d2a20ec23d8a4315e60f242ea91b112592bce5b08af30baa46c2521c997148611ec99c83c89487265c5f98a4316c14d16325868a97e711ec3418bf2a687185c3ea534186920c3299fc6670551421619a90849d27153c7494ac1a572245250ac299052e285241dc05126622b0427d898b09f61aec99f883aa67b0c041a2933d21594cfe48992b915a32c4c46e483b89f6134435d85d50c821aec495833b056e4cac568830b11ba244c856883b0fc94cf63f4875307254cee45a933386e648f2973c33b1f5d2b0602892e72665290e56092b91626290a973c99726721aea837d06f25cd1c8e2ba8722a673245499bd2b9266b2c4c46f533380a24cca832c3cf23992b46325867f242241948dc86a30d4a0dc42ba8ad0a6671aec23d8f9512594cc6028933109f6141c4a05331a65a250a997c33d20d94cb62808984a0df41bc8564f959626192c19d8755056e1a4c1b885af1f29392e84083f51c954cae1b78ffca65319ec158865721fa42b2993c5f30afd4c9632a90fd0fe542c62eb921121613b3614b8ecc87770fc41dd53238cce4c6a957c5df0ca64aba990c2970bca180a1cbc1a7069e0e5a98fc667097d4c760d3834f07254c6e2fd83730d5d42b632b90aca63305c48ec5317860224822b2c66b0902159298ac29104b942161a690849e5f02140534593866219d41a282b10cc6164c79786848da33ca430bc5a10c2e0c32008c0110da14c4e0a989908eaf1d5c3ba5305856e0caa940c34d11dd19be2fe844a89a705c403d405180a21a0c26986b28c8b140c4c844d380a24a0498284d3068a3c82269c9ad0a06246c23ec3310c8a11f42698597162d11f619886450602195c1588fd109a61cfc58b879f0b2611f433753118be21e92982c051260a4bf2987c5fb0d5d11fe335847f22614c1602892810a7e191419885c50d0a1fd439a879f0fde3ca43fc8753260a4c362818912a617011c02485828e3316f412d41cf839e1c6437c5309852e179497490e702da0e52983c5df0c014c16180865705620d149738a1907260e4417c829d0a79134e3fc87530fde3ca43fa879f0e6a0c0432b82b125ce3f4450c83930cde0be410884d302d61bfa981c50315e94c06522829315054a06940805125ff140c4c5528180a24a0497ec50313194bee1a79188a5df06c40ed456f8bbe194c2b75281a5de014449592811225462682a8fab23114bde2668974a503191494092f725f34b2c3fa52f78b8a4bdc58b4ad58a1a2b5297bc32d1f5e0c2a97ac0b325e73fb40d652f1826605dc38552ef8a0601428ecc0ef027247627b3cf6703594bb6329866ca3130cd48c451bf868606a2028d1bf00a226d2975c67b0562400c3318f2c80a346fc02889b0a5d30d1c1068310a59b4b3480152e7868a42323f9c6410fe54abe9578f909433190450c52d38c824b4a972c5e325b14b8e1d59130a5c3007408a52df87120e3c70947f38caa1fca636c0df0a791ec6636841518d51c8e0818164846717242b387b10f361c8c3e5823325bb167430052db8b8617fa96cc4530bfd)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfe2f986650fb61602367c6c506191a3603690768c830304795459985fe46542f184570bfd11f60a4835da2c6049a17cc55b21fa0bfa108c35d05f20f2427d82110662263a189c20d06190be6346831306020d140aa80510b320d7417c847d0c822db2346c33102aa01442cc835d05f20c04158868d0c821b3c82b89aa8c832cbc320905716d6295434f8a871f522d5a367c64125a51a36198835d135d18462e38dbc8b330d740aa86110b322dca308c35d02aa140c4db435d86ba0f24108832d151605541ae83c904220cb499885a18baa44ea1b3c5e308ae4b6a1aec2b10cae0c041a2836702aa01442d0868d0c2219044ba8fa906ba1cf4186820d08251a3619781ab11b916860aa899106cf055427d83c900a20c4c1968a8a8627055427d83c900a211b41a286410cae0ac41b342f98c8211ec32b82b10cf60be418983c90d76134439784fb04221f7c19885a11ede139c61087d508d62d5a2d0c3130792084417c8155066226da189c31305f20d1423e815500a2190423d8b731ede415c5ab8b6b220213342ae93288b330d1423e431382aa01441a286410cae0ac496087df0e7a4ac42d0831318490be632081550cae0ac433d85990792134439787df0fba1cf480184fb04220cb417c847b0d9e3dbc2738c210d92192c235868d0bae28fa367c1ab14910be62cc82b10cae0554180834507921cbc3ef87e50e7a400c27d87dd0e620be408b87e90ea61cac33e933111ba262c908915f11f217943d9829721ce05441cb80ab033a22fa108c4fb0562195c1a283010e5e1f7439882f90fd21d4c3ef873d09a21904308931d267a41bc186813304221bfa308c641143116662cc815500a20d1418086410cae0ac433d8a8b065a184495c918b0d9e3dbc50c89748d9f19f45248b67151248448af916f163118465b78b651ede156c9928b548b3311b40aa8051068a190432b82b115160cb41b3d34306bb1f7c85684cb0aa905560aa864106ba195c4038f7b0b321674158867b23620d7440391e31315083e334937a82ab0d7432b880706ce3e7c7c091e30d9e05545a18b4d13d629cc29480c1167e0f442234155906e1b3c10788071f020d7432b8f7b0bba0d9c8f1815505623c442d785d70602270429485310c222cdc53d8a4113e6400c3df80c10e7e0a449b782888c23201c7c0820f02aa0d748f18f9f1e22175c4e086570562293c5bd832f0c7e18424e0c35d100e478c5b28a450c7e4b3241bc35d100e3e048f188371686145c5a3483782aa083c34a84608d9f0d7440391e30cae3dec2f68b21041e05541ae8657100e3dec2f691e31e222cd42eb863f259a1b3a230c649268d083e41b84610c820d7432b88071ef617b42ee85991f3e3e048f1830116760d74158867b16da2e0423685291fde083c5ae4461906e201c1ae91e313822d442308b6c938320dc403835d1f02478c5b6851716f118462788610900f1ffc39e9003100e227431f88e0900f201c0aa85d7113a18ec349489da596200244dc5d71e21201e40388378662226a403c8010f3e268c3e2c63f23751cbe32084d121591bee22b86028df3171c51645918932126c27183b488c30d7432b8f811f3e369c9bc4363a2620bfc1d484cb09290bfe31f866a85ef19f48cf429f87e2126a107c1c9214907461d4849a8357175c84441558f8a055429f86950d6a0cb444d835d060e0d8c107832d06ba0ac432b815516561cd444d910d0f8a05a40d58b390a2e3e043ff88070e7a1d4c7b882070602241417b83910bfa03040e490d883571f14107832d06ba0ac432b815516561e7c39a889b0b22443480c81d11f0217b440187ff100e1e8439e8753211a0c0417f82f905ee0e441c9803d01e2079c0d588370c2647cc37d86f90e5e1b3414f84610bfd184e267867086c70de48088e1e83a30cb444d87c512bd05563e2832d1136266c196835d0562195c5958735113644343e28695060e0744107815506f2263c1b189c113960c0493c85fd04260bdc3a58fd286c70d8c791861282ab083c44e81d1065a226c3e28169167205541ae91e31f023e7c6d3c52916ba11c426c91af17012ce6196835d0562195c5958735113644343e28a87148e0c0493c85fd0182084c17b874b039243641c8420f8f8a0c1c113834083a30cb41ae82b10cae2cac39a889b113a1f1459c87ff0e7a42346d38155865a1ffc39e8f71041e0d7484688070ea60ac432b8b2b0f3e3ddc39a889b221a1f144c7830105fe055417c82f707220e4c06e81d096730d7432b82b11ef63e047cf85ed16520c0459c847109b24d2a598c30105f128d62cd84f8913b1f149c0832d12e2226e32b863d24811f1634a889b0f8a14fc35c833f113a474c9c347c591360cb419f87c511be0d7418092790e960e4414883930562195c595873505ee072417c8695060e28d40b4816b02ee0de40b08dd0946b195c158910d115e239420980c10bc217f4144820721511f161ae8301065a49e43a5839107260374158865716561cd417c813305ee0cfc44d879f1eee443436787ff0e7a42347b880f102d6083c0e846cfa3c63dec2f68a3483a306b40f387030de61b3c0e887c523ba19c244ec89b27020cfc46c489b865a195c158910d0cfa4e04105909721523f742f085e70bda201c7c08b31134e14742928517165a2d0c5aa8a83113a226c9c189f89663) (ReplayFast.packedGroup 6 0x12043dd8a0486c3172c328856515610ba6168825916e21944325863b0c4618744fd8b6b0a6e0dac558889d16ad0b46534836116e20ba47f285cb05a20554328863b06620d2c7d0900d209e2b0c3fa85ed0f3e41445554a6985d21f3e28182d686c32dc417482d102aa0b5c7f2863b06c22d1455e436185d20b4412c852906960cc41b047b9a4560bfa1b0cb7105d23f942e582d102aa194431d904f0bc22b12178c50312e90ba65b882d704b20ba429682d102aa19447f2864b155a0bc4553929f14b617bc1b08acf1d763dea174cb710c964c94168c2e905a21ee23ddc351241e46ea3dcc64b16e2194431d8ac706a20c049278b6c85d30b4459082590c9614b42948ad905d20bc43dc92fd14d11ee612c85290a5a192c31187b9253e257a3dcc36d043a2c1c5888b1f1ed643bc85c91af03e642da178c50105ad0ba659082d115b20b5c12c85290c960ba453f8b29253e140458842e984b214b416b8b711fca192c178850105d10bc62f38651155a0d441808f7b21c61eea174cb710c760ba4178821d06da43bc0e487ce85e30ba47f28b7105ae19442ad864b0c7619ac3e787df0fba4ac47898f9f05e2296a174c5e71fca2dc416b86510ab6192c31d86230c3a132c25f83bd0ada1ed47bb87b9256220043f28b63253e296c32882e91f3d2d8e8dd8aa695b30b5c12c852d0c96298c56f929f0a022b62168c2d70a0624ac31d8fe516e20b5c1688b458b9619442f08b23201a44341bf90989647178432887f70fea1fbc3d0879f1e261804336838323c50b4659082d1146e2a0a168ca8305a22dc4325836d158a1a541a883010d663ada590c2d716e219447f2863b1642172c9a28565900620043d7879f0ac92c865b886510c764d14400879f23762dc47f28b350c962b3a558c5ef26c1227644e8f8c93d70d441aa8a56913b0ef440091b5097d12062fe86230c3a46bc1e890b909be41042c142d7a5d22dc412c8fe50c96193416b8b450a5a14c459189ef253e29dc59a8b5085af0b5c12c864d090222742f089ea890319341ab835113a10b5e31d864d16e219447f285cb05ae120496d889d06aa23ba44ecfe50b962dc4328864d0c764b5c827448186620d2c96d904e85af09645b8864d253e12040aa82d689034a7c12c864d09020db4571852d15b512063268259253e0b5c1a8895104b22dc4328863b0bda14b45b0848085af2ac42968aa884b3096497482d71fca22745b8864d0c762c842e5857d12da42641be87e6964317842f692db253e2c82396c64b0e591206240892a85af227416b930c89033edc46e42d785ae2dc444e85030c764bdc84d42d796c60b5c5b8863b21361934311861d0996120424184bf224234aa5b1cb710c9a18ec311861d0602426c265848116c612fa44ecb710c764b341a8889d21894ca61e4932789f62b1a992c155158d4b4e3268ab0954b14345524a3d8a0a2b4a12ccfe516e209649698a3d0c9626ba97eca7114fe429c54952d39d764da251ecb7104b219447f28503147a2c3675d898a947b1a6c1ab835111650f2e1e5844484b32dc412c81550c9a243a12cc2590c9a249a12cc64d0c964b4c7f28b71147a085c19c8fb706862d449b485e104b2200c2ec9259161928f69698b710c96193451e8b5126d217848e08802a5d3192c3269012a5b717842f78a72a5a7193445d8b711fca193431d92d30ffe1afc806835725af42644b652d3a0a62dc2967c65126d2438c17f52cd8c96247a85ac35521691cb63268cf28d3b1cb434e431186be0c42965c2091e314b062de8441051d4a6e148828a9f5b08349884b7196e2193497e896e8b3f198c2cf4f718a5a3eb2796c67705623cb47b84b71a536192c5b844afa09612ba94dc64d12de192c28189b2a51b1aec7cd4fd784160ccc7eb443f8cbe10fa93cc7cb1fd547ce2e18331201a1fdc8eec7a11d99471602886ba9f573eac82a51b786624ba47ea8b169fcb3f943268968a0a318ec311905087df0fbc0fe858ea36317d48db51958fb6071494d50378a120f227f2cfe523291f3e32990370f9d19661de81c90cb1467e2f6852d0d2d465632589a2a30f0dc43554ebb900620043d7879f1d7544362e1910c8fcf19443f39368a21b180495587cb09021e7c17f51018f423faa86cc6950c96193402890a512e142c63cf91bb15714296326896d12de25a430e86af0bf623d484bd285121d4236495821112253aee3288ebaa11317e42225077888a41c61f683d6a0df0a5c3085031a1960b6a6d0cce902e63682816c2990c213ee632d8fb89fcf194434b4f578d623d5a38bc35712711bde0f28fe6801b1bdc38b800ca03301e40585011849239ba7f7c3f10072010c07281629fa70cf444d4f93870e3ada7c0c0e705593c8e02883c89b7b15d40af4da7814e42ec111832899b308748384c2589fa253a5c0cb8102aa26dc610c63d168e4b3a5c0cb1302aa4b5c4d84b79892e11cc1da4b7381da273a5a3c331168d2d9e1fd87a496cb11bc2c94b4d8c7a42b43ef8b478e7a1afc7e885970d092d0e19891bb205a403259cc33119b12cd61aa928c80fb061c03e46598cb24d6a595c6670d552c7633e90b09633171458e4a899e7e01d4021844694931a047c94a418c86471251fc63f206128b6035858e9433280c07281a2938308348c348378cca4c9a403c3f109d51f563538f450d55)) (q (ReplayFast.packedGroup 6 0xbc41e485390c96064c27d89fa832702bc29184fb06ca1cbc18081a70fba1fa4380875303260e5c0a882932372291a19bc2f106f6192c30e864485e30dec29c833304b22dc47f2861d05e21594396833706c21774326910d23e6194c49843378aca0bc429c833316e23f94325863b0f2e1f3c19b86228e5b0bc429c833316e2192c39682970f2d1cb6178853906662dc414b864d9e420844981456586f60ccc12c861d0c990bc6178837b0a720ccc12c8b711fca192c30e85650e5a014413186a720ae3dbc35591870b4e17742c287c1144213d46f087cf062e3fdc8868ceb05222944133905d03c2397a3e7c6530cae2b323e0cb3b140e14bc510472d8aca0dec29c833304b22dc4325863b238a415c5b58b6d17ee2b1a2b2c33304b20144199850306f614e45b88fe50c3a1a9c82b85dd0e5a159494292fe8acb159448d472d8ca6195c56142f186660bc43258b7121fe2afc29c8fe50c760c045ae86238b8627d229cc5390c460ccc1bd8b710c3a1cb453d8abd1f360844577472d86f6192c7d48a950e5a2a0a29cc33304b2014429c86230c962a54199825916e2192c02883c90f824c9c5b883330c96084449b47c186f618748574797959e084457d46238c462dc4199837b04b2192c30e91c50f2e3dbc7d48a2114b62a1c538852f0422272c8c38a628f2f29fc55f8f9b04222bc2311c63b16e23f941bd83330e5a192c12c91c50a721e5c2f18f490b8618743e08fa906c22964509865704220c0452f917523320ce40de86228f8329e455d8f9b04222bb23cbc61d0eda29ac7d48b248a7314e4199472d8a060cca37bc03f0ded19362f983608c8b1aec3b6461f86622d321c9c3490cae0ac4180839286670ccc39644278d760262199c6450c9a0ccc5718b710f9e3f942e58331084e2c5a1c9cb3102d60e4a213cb710fea1e7c31d91bb25a60cce5b887cf06663f942e5864506f6193431d861d084e4c6c4938331162e1fd43f7879f0f1e187c8dd89d08c3f0cc41ff834902a614bc44e9046884f19143268fe516e21f3c1998427124d1206237815309f1109e2ad86750b960cc458b87f71f5a23d2199cb711fca1f3c2e5842706622c5c3fa879f0c7646ec19992d2884f0ccc322864d15c50cce3e7864506f62dc47f2864d0c3a0ccc21389d715b64ccc52e8ae7250a2a62213c3330f9e0dec5b88fe50c9a18ec30e842726362d0c4e844278b96109c53983310f2e2c5a213c5cb0662492458b879715690cce3e7864d0c7605a43e0848108de28a40a983330b262aa2199c46f0f9e0dec7f2864d0c42187c30e85f9247a0d0c2828333146628442138a6494671f3c326863b0c42187c2c98aa322be2872514c7c10f9e19141bd8b710c9a18ec310861f0c3a297456d923d0686141454c8ae715a60c048af9189144512063e087cf0c8a2dc4326863b0c42187c5148a5d15b62b842408ae712622a6493f8a2322be28f2514cfe50f9e172c326863b02a628a41988349208e0ac45544a2982a63f943e785cb06f62dc4326863b0c42187c30e85f9247a0d0c1998331162e411c3f782b11e523f3410385051546100c2df85d914391f060b48fe50f9e172c5b887c102a646da3e0c2630c8a0dec326861d15b60dd491e44278806405c2ec844522c2109a199c3330f823f548064a21a0ae4562502c55b0bce1f1c97249f5852e17948cc49e7865e400c7fc931c913b186427c47cf8c9619344b847bb8caa0f0c2f491a28f730c040578119200d1e5e3fb87f50f421e7c7f591bb14ad1916322864d12d919165b88fe50c96193431d85c30c8a1e5c76690b10f951e5e5b886451fca193484b4645860e0dec32288ef06de4292322c37b0c96193430e8a7706de3e6c86c928c8c470a446af437b86f6193412c89728bcf19ec3cb4565852e443229cd03716e10dee12c864b136e0964322436b8b7a108a1b4c0e504f6290a1b0c0510d4d0ba62fa83d1041e065422742d7875619442f0913114421ea43d78f130fca3dec1c1866c85a319443dc42598aca179c2f7869505a20dec12c836b0a7214c45b886510c9618ec16b8b2f0f9e3edc1b442d796e20b5c32885650bce4d14400879f1fca2cd412c836b0a6e14c48288b5485af15942f3825906d614c416b8b711fca18ec1b082e88acb2dc416b825906d614941e485390a6e14c4325863b0aca2b1c5978b5709021eec5b545e784b20dac29c85370a620b445b8863b0c46187452c8a6b14f246c43dd8a808acb0dac12c853105ae14e444e8a0504b20dac298853716e20b5c29283c90c7619442b2889d06ae27d42f389e693eb14345b08a2886d32aac1b48a32913b22742b28b7105ae09641b585310ca23f9431d8b45123629141b4c36916c1227612c836b0a7214dc29885e70bc22cb42018b6920b62d522b2c25906d614e429886210c3e22742b285e713ea457c4a949f584b214e429882d713ea28162868afc93eb2dc416b82590a4a0f2429b853113cf14345878481162922765b882d704b20dac29c85310c42187c3e7915f15aa055455247cf9556055456e456596e23f9416b82590a6219447db8343161a3dea1b5c2d105ae2dc47f2864b0c760dac4fd8b4513f10dae16882d716e23f94325836b0a062cd4503436b85ae0b44325836b0a0627521b5cb7105ae096428b83c90a5214b4168864b0c761f3c4f389f51396) (ReplayFast.packedGroup 6 0x2d745b0804501e62f1c014807f17362d5c173826321be2ff48a08a4496c32f1c479c1bf162a157c5de88f30a7a127c3fe42d582da0b522acc55918352d760a0813f18090b9e01d81bf162a157c0b68b57035a098c38187090dba43e421782e70d7a1b340178be505aa2f8a35ec1e30d7a2f9a5abc16d25e631ca5a6c0df24392d0e219870a965300b40178ba0952b16c42db8445222d23ce5e38c1b177a31b4377cc1f244630522a8c91102aa24a21d8c2ed0aa106fe58a8bdd07e62a545438b1507622e444798bdd07e619145e88bcf03de2f5c0708b9f027600b42b0924d08f60fcc1da8043007216dc2d4856303ee07f45e68bcb007e2ca45ec842900fe00a4075810b0dda1bbc36681bf17aa0bbc53d8bb09653132c59048f38ac22f741f983b5249a010c01c85b70b52158c214807f022200a21d8c8f307612c8e2e1917691e72c542af842f05ce161460d84331829206e17785508b1710bc29089f687630ec42c547738b6216dc22546dba14612622c5c0ab162a2ca42db85b10156112458a86db07e6157c2c580ab0b6216e410081f717f22fa4144826711e51b6e0558b2918290ec61d885cda3da306a27bc13116e50ec61de83e1162a0ec427b45898c66158431083b916460ed22acc419170d13de2db85b10156112406a803b0abe2f0427b8b251762206c8f284ad173e03ac098855907e2298c23d89cf03c616245ee4559973e18cc310849917b2120c4a844f781aa16dc2d4856108522e0c1da80790832025c1f886db17b21dec2a58464876316dc1de85b1015611243b983b109fe254a1d8c5b7077a16c4055844912a61dcc33c84f709f613f42db83bd0b6202ac22485a91276254421483b112b6255c4af921111ae173404985a90c421a4c196855f12b216c42dc85590bbe46744798bdd0b121dfc0fb82888ee716dc1de85b1015611242b08773081e10641da806d07e6254c282895f242202a45c34b3b8a0a254a3b9c3e101aa11943b986dd05aa061c5ed4b2f81562ca62d885b70abe112c1734b25808a03ec2564b2387e21262590c6330ac2188424c924c963f0fb453d44c58c5218cc022804909892c562af858518252c460798f8a961f153c4a14b0da5c23cda583c99909fe26ca57ed107133613f44a6430986120bd44844af1931e142c4a04aed8a8a04cc0d64ac380862b0a26bc4d526fa135a256c5630ac200cc256427b83e609ec35e4ae384fa491a56fc41901352b7612482a695b301fc0504ad582e62e3a569c16b02da2e32567c6011f0e18ea563c34512412b160f981dc958700d42b18561010e03d40144abfa626233255ec6610bd60d6494b4abb936a2ac64908b8112712ab621782e6955743d460f4aa7829e0c1403984ee954b05640ad8f8a95470fd454ac2010c8929662b18a58950f157c1018f6295072e0c5e7822d17952a061fa8644854b019403082a494f7157c2b084b707ad29e62488a6294d7157c534c06d224d299632185df1e91298e1f886fc94bf47ac5ee4a5b97de2f4a52cc1f9038d291e003915c948b47fc5f64a4388e23e3a1e4c3c9133128f62e88b16946b169c7574a3387922232514c47109d1281e67284371dfd27ee7848f01086633a22f6c5ed1fcd27762f986652615272e1f68444937318f42e285e10ca226e44e5837d06fe46624e5c9b90c7a17142f0865123c6493c401838922d926e62e2863d16462c5a44ec5d125951fce01b927a8fbf08247ec47d7808a012426447cfa146130a3e0c5d91f851ee603c92f48947012425142738bae1a4a136c2730b3a09b23cbc1c305e109be2f5826e8e5f0cec947472d82da3372337c4030cdd1c0635181028da317447eb46cf881602f4227464d8b921b3c83a464b8cf61a143fb87ef0da23eb2188c20d062119162af858a8c77171434245818b0616041d0923684df0d6480581cd200209ba15ec2bd04420caa311c0850141177610482930e4d1596789878f08de14a451a8fc88a7311bc3eb45098d721a42256c08100510dee0cf808703450d960c98037006a0b8a199c19300ca00dc01a806325510bc67a1858307de160212cc2991371064e19983650a062dc41998193099a1954178837b04b23f94325863b0c3a19ac3f287a1238a142450385c31d9a272c7cd84ac8a130ccc5b881930caa18ec266866b0fba1de41b2852b212a4b321b2c36516e20ccc1e4864b176d0d961b2837b0c3a14243b689528a130ccc12c805086cb2dc41998193099a195431d83650f3e19aa1b2c63b1fca2dc4199819306ca14241e485cb0fea1a141968565085e127c178837b04b2189402883310a724cac06588ef0f72244a29cc3650c763f942e587f50a721a122b2c2f1117d12b64ee821113a90d967f28b710666064c266846b0caa0bc432582ff0fba1de44fd8535095a2b1a178cfe516e20ccc0c982f106f60d941b887f30fbe1afc281900d0a730cc4495436586660dec12c864b0c3a471435542f18c3a192c5b8825906f60ccc17883c90a72064c31d8051230e415c1b2821114422b1c2938aac8a7347143b64365899a24c43dd8ade85e30ccc27d864b131d064e5b8833305e20f242848192866f1aec82b41938326192c1998b7104220bc499441938c960ccc5b882f107924c9c178837b0c9618740c9833706e24a1a19bc64b126d064e32589370c960cdc4af8b710666))) (q (q (ReplayFast.packedGroup 6 0xbcc42f477b8ef6208c2e6885f002605543ec886c9047004c34a806500ce163c35c8815806600e46428efb082e3c2a3ecc2b706651e4601a8039092d1e1e0aa884e8ef717344cc88830ef6142c455477b8c921d223a6c35106020e422f6c5210bd91d2603180350072019c3a445cd806600e421640138b9a004a3a4c49722e2126a386c22f1c851bf61a092708de300d401c849a8dd7061c0bf8d588dcb32e40c18c908d8f35dc63391ab1b9117360328063060a0d9601a803903260d942cfc6370935121632486ba88d71874315849a820f36ac8688d50802f147c8b54013802e004c36340158182360c8774013802e041c00a801302c9041e00b810708d621bc4308063002a3ea48a9812b1112210c08c91ad111511ae235887510ce3ea48a988991096229444f86470b3d11ae40c82111029041e00b81070b9a21d443380511142121445085fb00ca019c35d858f08d62264991884b113e069c28c8e3a88d72294323855b08d6141c975888310b2100c58e4485910e018c033853f09de26b422b8345090a0dcc42581a70a4638c2242c03500723b8477184851a4d173600b81071e460194033858f002e041c03180670a7e13bc2688035007234d42448ef8872721a41088876824f218c1088870820f21bc4498063002a01942e6834306e62184182812710860c0415881070d62225444883310c7a2d1c2e287330e9a0e4c8234107908622340d381068b9b21bc430889300c601941808345060a0194033858f1d69005e40f85cd0bf60dbc10e806300c201940338f751f5e06a400b8287238a0184032833d0559143e19e850e8d8f21ac44b88ad042221e22e6c8ad10d60ccc5c082b710f1162643d852910f9143e10985d72429131602380430b7a16cc14743eb892e404a1f4c3eb07d1130e06a811c895b064c9314467891a124c31c43098792259a13dc27b124d0b9e49b82d589fe24aa13dc4fb1255073e9ba8926835f012c8fb404d8b6e16a4215404ba41a12b406f80cd169a2b6403f827b18162fac02581af009a073c1c08c0e835f158c86f8be521c2089c737404d81be2eec2568c1b169a09ec5f58043006601fc7c58ad91816033431985b90c6a2f0c1948105009a0c24607404d840200cc31486330abe158413e8a9525323cfc0a684c28097037c2b184ad21be2f9460d8b4d04f62fac0d78043006601fc7c580eb00960134066855f0e1a1c4437682d51776432417787d918050b5601982e702122eaa0e7c19b04fa030a0dfc1771789046e0e7811a81e73fa43748a47012d014e2d491ed098a2c540798a790b1216dc21485cd00a60b5402083e1037d014e029855f0ac6078c0ee9202837f06fc2338139162a03cc531847b027a13dc5e38b2517790b562338b1501e6298c23d83f1037e305453d82d4898b014c0df84ad81be03745fd4467962a03cc53c81bf00a62e941c78ba7150e2eb2029cb1501e616a453c85890b6e014c21442d5984647f45de41e581ae447c865928880a7014c0df854f037e119c029c6c720222c540798a790b12103c531847b037e014c06f8bab1786447c37887490a1e13d460c40538d8e404458a80f314f2162420781bf095a2eac5ce81e5171605b416a86e50dba1dec38181ad00a61194597843317510b560df816d162a03cc53c855f05aa43e45568ba883cb158c86f8b1501e629e42568ba117561b1c8088b290b12103c1f881bf007218cc31a804300fe09ec7f78f8b17462e9c082803f03ca04fc53d8ba907c2450a256c6c72022039c58a80f314c611ec1f88a79037e00e42d885b70c6618d4256804300fe3e2c0758105240a29ec0b48445018912b6363901101ce158c86f8b1501e6298c23d83f1037e00e42568163098a1bac3778baf162a03cc073803907e21b1c808814900ea08045e346ef81de05b490246eb837e04e458a80f314c611ec1f88b95171e2e645c98b8d03da29ec5cb804107c204f2262cb1501e6298c23d81bf022e1baa256c1bf02722c540798a6308f6011402484ad098a1bae076920515a62b52262cb1501e629e42c4840f037e2ee45c68baf07c21312363c56321be2c540798a790c6a188417244ad837e2d3458a80f314c611ec5cc8bbb02e648a2241c3e10d99119e2a28c1887e7039457143b98d8e3fa4944413d81de273a087c2031f8103ce0798b150b6e16a42b08429076a0fcc60f81bf021e2c542b085a901e616dc21483b507ba0ee423d8c17028204f426a87870f163fa43c88765037e037c58a85610b5216dc21483b507e60f741dc847b0abe2e1c2ac8947128a026c2888a6508cd04f60df8141021e2c542b085a901e616dc21483b507d60fcc1ee8589182e157c24f8c150dde15640a2894702d20f0c385410f962a15842d480f30b6e10a41da83f3183503ce0df8b15007203cc06680df01ba2d345fd804300fe3e2c60d8561249a2c84100810f1f8103ce0df8b15182e18cc2af862123da2aac07985890932103c37e912100be307c60d8c15175a120c4b5813d0dde0f0c5928465178e1ddc375911e827b120c09e923301d612b45e344c582da2d0a079d1ed01e62c948f284c500921bbc41140f3a3da2f1c52282d323da06fc60b80f285cf011458840f3962a2aac0df80390ac6158460f88f30282011407982e7005201fc5cd4a45962a47b455581bf182e00e42af85630ac2) (ReplayFast.packedGroup 6 0x6f417e82de88231784105829906960cbc34c889d221e1f1c20848a183fa080c17144998ba63de214fc29f09311b860ff81fb04ad151e16f82b903b1105e32885170d2d046e2f08fc901634964401400da516105c2a3400985320a4c533400783ce003437080b1000e002408d48058a2e20143d690c51239227e30c830e913b082c2f0829926a208d244cc6b11eda225e2d386a68c970d1c32548958662179414b85c522da1d043fb83131127183431d464b8662192a448c1f125dd223e33c8b668e3b0d1c8c547118d321c7440f4265805e00fc8f382648957438438886ed021110e632f83c30bd2149c1ff846f095610e2009c0131549128e00984a2911b004c544488b802641921e7c013079d2226009926a8f47004c3d148878026331a0b1c01302c5221600990629107004c83048818026442a43fc013149121f60099022874b004c1d2487b80263f7a43cc0131f4521de0098f96898f004c263487580263e2a439c0131e8d00a6009802880eb004c03a48718d020582437c86f083628ba437cc5f082a316a436c8d711c6237421f88ae83a318cc0e8805290d719fc9a9469d8d3a18ea434c6952661120e020848281e7035c07944ad829a12b2433c0d715d9219620c8b0e90c719d444e46f7805e1bda430c5c325c91eee31f87ba86c31a541b0485f8cae2cc23afc5c30ebd21763408cd8898700ec261458b8d2a162a2c0c5b30b01216e20191ee90b317f4960443f8bd210fa42bc52b2121205631f8814821304c408445cd856e173205fc40b017d0cce0c9833290ab0cd451e406387da018a428c0cf2031213e0c9907e9097064c83542df83260b7a172c19305c90b860c982e090870d7c984483d8326290241cc193147d20ce0c991088e430e3c39042338c7e08ca3afc5df0ebd20be0c99178905318fc8d248238cf24c4240fc5c920e9206631f9174902b194492748138062487a408c047243120360c991a08fb347e42a48fed0ef5042607681088067105c00286d5012e000c00580328907037c24140b3831a04c407684a9016648023dbc7b71c3e38f40c88cbc8f6f1edc776817919d11ede0be817b19bd1e469b4900f22611e262a58e308f0f094411e923a8ec70d0418d82e383260b8a26bc78909ad1b8e217858b13ee14544fe44f589ea10644a0453d895214f2233c14d08ce12b21dcc02b07710f1606886ee877f26cc4a58505131902ce37187630166002c1e2426583d609941df477b82f606b23a6c681056e470a367c6550bc60f0c320c56d0f6e10e223bc0c10bfa0db481943d1802617f433483d10b06190436781d71f4611dc09284c88e93035c94446fd87ca3bc22ccc5c30caa133c2cc46f18bc61e8496c46a988ea057a323c20b065e4d022f7c021004a05922e6c19306720b7a2bbc5731c3e0e0c7044573871e3e4a268c08702c90e4e0cb902886cb064c15d82e4817f087c05f809086670cec793406587a615dc1eb85730895018e25b9129004a0f5a030c2ed243500ce018841707ca015a009c013102200cc3ec881880671f64030806300ca0cc41a3839306660c1415783131fba1fe4806836500650e4e45280612492219a030c7d900c222ac0c98333072618dc378889484d7333c742826b1c990a960bc818b1a95019e1a186a880c349c4030806300ce064c19f874909de173403280670b1e004c15288331022203440f829309a23a722e6ca33114116262e18a0485e70f4c821426f841a09ba030c01300c6018403280671026004c030806505560bcc14b882e85e70bcc03280670b1e3a92179c2f30d6220f2287c32f26e10bce41782f30a1e2cd4414450f85e6143c7d288668a1f26b417988a50b864774401450d8b860d542f7875f1f0a3e7a27bc1931e4d0bce009806300c20194033881285af0d4414c8f152391049e32e8331248100e62f08600806f17847c84035807a13da019c127111d004e01a8833006618f482a87f50f3e004c8dd88648027004c01a8833006618f482a87ef1e2617848e486990fb22172019c035106618f400982f3006600dc5a28854806f215c019c2f3002600d441986830d2a018c01c80650d660b5c01985d91102228c1d5830510ca0c0475f403385ae004c01a8213106600cc01b825b242a0a4419688a3201a1fe43a9874d10c90b5e1098013006a20cc31e8033006e17842e282d704b64854148832d159d0b5e1798013006a20cc31e85d9168a0bcc01a850d10fd00d641982d7006a004c938833b067e1e1c42842d7806a0b5c0098033006e22ac442885b042639242ec825b11520a4419c88a710ee0d2c8bd4035806a089c3ec86fc806b20a42ad80350026143c449864724e20cec19688750416227c23688670cba3cb2287d2710a1e18fc0098651067621741808351249e21ca287c03500260554430801306660554157834b08fe219216bc839105220cc17983ab00ca018c182801300c20b5c2878227055a0c0401980370072391c635822d1cc90b5e32382d710c9143e108916f10e6143c42b42f3806a004c449886102aa1f644374035806a0bcc009869500ca019c359858f102900d601a80390c92126c31b833285e700cc01c82f3085a220a179c2f30b9a21fa179c77b006600e4216863f0ab6004c32887910996136417987dd05fd0bce43d80130cee3c4c3bc887d0b1211bc7df869b0d92)) (q (ReplayFast.packedGroup 6 0x341c04a8d5c971b16ac2dd8428941f0a6414b8a0e9717064c4508f3d0b1902ee05d80e8970734846c08c7115c6335a5b9c2911cfa0e341c48e088f2f18ac4ee8797098d2dc6765838f1c692db65068505142506ce02180890366131a5b4cc8719ee05cc6764b67843e409414441c38386131a5b1c0d3196d2d862c689dd00e92d7600e812a96af21ac2d886ae95bf19fc09586a322c5219e6ec8d3126323c1a369cadf187d08b606e8cf5186e342c69b841902ee08b43698866969b34c478391fd1b352d160a7927c968745240fd82e4966312d485e4b2f81ba0384719422d845a026a588cb2516221bac0bb8d46965300ec64d41eb989a03640f546d981a6036461541eb9bc6356c62681eb045a1b6401a4b2582723d9c0864b218376131a58ed04907a60e8c24d4b15a636031a588cddd1c761bac8ec453d9a6e33ec67a853d1a5d08be6ad8e1319763134069822e95db368c0b98cea845f08bc571c07901292b660bd81731b3d2b5669c8a431b452ab60cb8f64955701740e34aa5829204aa078c0f10306444a54acd05006a356a53cc51d0a262642521c4ed09de127c23d87cd21ae0b6a4f3c67f103f19f435a40ad87ca02b20f4c041007e379a0f3c1e9103e079c729481f9cd607a60f481ef1c991fa66f581e91c0d0e5e46a8923072e242a3d6cd3f1b5605cc65347a99166099e133818502de06046484267820e05b40b58c98800f099c00346eb8dca1bac0b5817119391d3e4608099118d1b963a786eb0dc91d3e6518d3b031a36d204ad03101291ce6244841b127902ce21b80b28e231c4420c841518f91c4677b841b190110d64fd84350862338236dc1ed03de3912219c41908664352364c3e50065184e5898612879717e41e546c582aa26c2309c6131235186e10889508c27184c4b681cf042226b2309c613039e246c47290031fba186c3588b811359186e48d81cf0cf60abc92182c9133e290c2ad897d135a262c331846f0c7e186a326c30113cd184e0e7891b11ca265c4d681550cae26c418090030f7e279c39f8293118e1e7c48093230c2625f2163c1cf058e193448d81551359193658982c7037a073c32681cf058e055458981bd072e239a326c5e111a2082c19787108c63145c4ba42c7837a0b1c4908817123618c40d586b1122e247448a863f0b86159c3cd87cb06ce3b3448688ed0f460bda318c2c7123606f40e7835b055e2344105832f0c990b1e16381cf037a26b41cb8b1311cd0e5e105832f20061b1440f42c7858e189434781cf072e1ac45c043978c6217541cb4631858e4aea1cbc6310cae06f41cb8949060220644a246318cae06f44cb83011032264a1cbc657037a0e5c180881909fa262a1cbc4fd130d0b5e5c089b4839f0adc49982b705ae248c4848935060213c44968657039e24dc1ad862d1626234c318829908ba171c3f287dd0fd21e847898753205a4c847be8397124a23bc99d89388c630adc4848a9512690b5e15b8909126a0c040e7893706b618942ea8b130d26234c196829907220b5c3a744f1856e24d40e78937121218b4312893309e224e47ab86b1124606ac3b688d3124a178c229849905ae1f2a278c2b7126624d4484835b23c6200416bc79f15290b5618082d6839f0adc0e782b7125e0adc49a863d12120b5449c865d0cea0d6c31b82af0c4a156c27887a90fba0d8c49944f18cba3c4c36487ad09e224aa2f8c505125515c61d7802885ab0adc2b882d5125915c615b890906b615c44928935126618f4180918911a624ac2f88a8911dd17c631a863122be17c22b8ca790d2a1a0c15b89090ae224d48e28933124e2a244778373056e18dc31686250e7224a47d884d90db51ce615b88b512120d6c157811910be1ce43f48a958f8a24ba2b8ca79056e18b42b888ef06e61f522f8c505124515c615b8933056e242415c905712620734330826303c217c41ad85c5052e39742b88e59086210dc9908f8304d915c649883bd0ae23ddc93c4a79856e242453c88ef12662a2649a9285125d29e6316930e86b70adc1ad890925020d6c15b8a790c5a24241a8931b127123c61a2891c86b718b453c835b068a23c2543c345068e23b253dcff1044a00841e948f1868e4c6c4764439921a245448d89111226246422b843886bf23e447d84fd11e10d6e1a2834b12410d661ac835f06b623b21acc8b106b222ca53cca7906920d144594a79856e22d41a789088f1f054c3c78f29210e3c5a508c299142129b643b8f7e8eef064c9a74775a1423e923acc0f521a502ce06780b288cb07e412182ac800310541f280db08ca1ddc3ba87591fd2000492f4a678c4a18dc24a41e5876e0ed423d840f03c9299607d92909493037c0bb841910ce1c0c38286f31fd2496c92b4a4781da495a375c16d0dd521b643688da948b32946d281731a7929063318920947f06dc0ee4a3d8b521a2a519c9770a522612517c0e500e92816460892d02a626124adc04703ee01d22c5c53f0b151c362f285e30bbe29b2191c323057e057a115cc750e1a08ac1188c608e1b1c34629445188ba11444ad49fd932e250c229895493c718b419148f3806200bc0158c508b17162c28b852513c522b6932926702c922ae6a28173195122a615c81c6914f3e246cb48a583260cec9a348a38c7212541d48052913b03d40af466d8c7e1e6c3cf85670cda) (ReplayFast.packedGroup 6 0x327222dcad908b6339a2c4cc9b0b111b2675e86c918dd116e0be81771b290f966ec91fb18fd00ce0998bc3186600ca04dc3a900a64974826400d83c6077c0f3400381be16140d687050e0e3fa400183e508b6026c63d40038d9600fc01e8003187200346b04cab81ca28bc15080c3019200840458c5587ae4222623c3691f7a06ec43c8444894f129c68241578952055a019ce6500663152099c133027e35fa619cbc3016a0012078cdad188e388c0788d52985b1d1c0d64bef84fa0dd25e1c0dd178521365e180e118591b4e5a68b9f035a1c147f486e91e621b4c42682db17dd00be016802f005630ca652cca501ba271c0be81751b3d32967508d73031e3a120f5cdfd03d6341264fcdf31bf6063c6a54c4b8b0a3d7c5eacdfd16c603645ea8c4a993b0a347e784ec9937153c2a28f06993310b42c2886f173232444f04c95871e3b1a649c3210c712f467af8bc317a237ba648cc9102d605c46cf4c919a8e05dc6ee40579ea637f47128c4d1ab62cbc02b4c8f888e0fb46014c8b95b22e6a644c08708950a7623d89c919120a7414d4c8988f627246fe8c8902ea2e9a14dc29b070e2d8a644c47b1bfa345c6208ba6939327644e4443f8e1a10fa22ccf5f16c6116461649d99c3a03744e3ceeb1a5247f46ca46fd976236ea312ca1514260a5c14c84fd1419062e65d8d5b031638721f0c3e10df90bd631081d085d70bac7588d8f05de395a175c2f51af20bac6b242f585da0bd472841e985da0bd46f2410783d2041a2cfc6250b3d16264f089d9138e27942c489fe86d716bc1b541ed8b0a07b47034c87826604fc6bc4c7d820a21d2385c6eb15b232aa027cbfb1aee013c09f870a97f704745fd8ea683972774420411d81be00f4099811d039526fe14c89be98eb356469d807d192131ce071807f162a4442423c84702d605c46cc4c6d90f216fa5b6c0e300fe44440638bbb2635130e2618c8c938b0a5c14c8b6c93870a5c4e28453138531ae58e8d8898cf2ecc522c38f1489318696f8e0698bf05ec6474c1398263aa41c68e6684b32e5453e829704b131766d28caf00fa37ea54acf531ebe2a5262dcdf71c020e247064c038bf2112c223840907ad12ae56c8cc3191a327c2558cbe909b34244228849969a120e06f81ad0e0e1c2436584830df9211e6eb81771a81211601e8c0290832124422884d10821eec4234c599c4632d4710807d1b592e5606e8b9484cf06a42fd901e820f041c1338ca3031634ea5eac0e117a9314e5b186d58daa2e52628cd3d02e235c2621c16b02ea05dc6e84c4185b603b437392050de6037c3e68e8d09523a5261fc38f070e34725f1cd0d0716343a5cfc139173d2ec65f18bb102f635c261dca431add2e5e68883851a1929f65cc8b9714fa30c60779204985735546818e311c5244bc6d84c198752014c12a824124ba16fa5f4c67f0d460c5431c4b63985638ca5b0c6a1226d1b560708b62877308045b040579ebe015c09a8e0680af11ec01e800b80621b2c36a841b24be002c02b40b5807a35ca04bcc191d2d001609f886f077200c400280570e0e1b5400580b5012e317a05ac13f006631045f480b48773316c1dc8dbe97a3310c6fa8d4b1ea62f446fb4c2f9832345c01a8c3b006a00cc6b64c2d81b2312a615ca9507c238b260cc3e51d15305e5cc83c498270e2c1c78e74981f4b7c1c58e7a98170e841e944c585420dcc2628074980b0fa41ce8f549807010401f8d62816b04fc06f80b497f7037c72a8dcd0a9e0bbc91a41ed83da378a5fcc04703e601d25fbcf5307c2477c7164bef9a3e07b468544a79ab60b6c37686d71976129c6264747992a1d1a5f6c21d06de0a3a5f4cc4302d630ea152c2a517c72ec4649421b8436084c0e3407980f233fc1cd8d0097b7350c0ba8dce97b32d9c0624bd581be37f203ccd03186233fc644807907ca00325e9c13b027204c46a64bd1826a00ca5e7c14f03ea0c125c7ccbd189e01e45c74ae39a06312c65d8ae31aa928be0218a2e979b033406a804300e91eb61e6888683d3099c3d6817902ea323a056ce091c4e07a46dc8e35027602b25e5cf451b0a0dd25e2cf0b07c23c0a030c6f300c1118e0fc81ff05b91166231845f08b22bfa523c139021a1b9c3798a4701ae3a848fe8d72948f30ec6308c5d0952291a5e1cbc301ae037c62f4bc39886036c6fb4a8590f23caa067ca85195e033c62140d5978603545e249df88ba115c4ef40d581b603546154bc59896033c65b4bc381ae037c0688c2e9783399c1c28e7e97771acc351819e9773131c24d81050ae11f6609f87d8976f36e465e817f1ab92da63758b68976305cc0bb8ccc975339ac1c28e84974f359c1c28d6a8fd710643f54ba599ca05cc6ce4ba3964a2e8656c8c9f02ee339a5cfc13f026633c25cec37303452e662a785451d2929163758a44972f33e46898c8b00fa34525cad0fb21ee332a40fc86b103d2e4e2a68e929543067456f81a0952307e40ff82e2854b0a940b98d6a950b035c0688c2c94fb369467c8dc11a7a43dc91443c59bfa345c66783c51b89025668c8d7518ca025403c8cd094df0fd427649c998b23a0c6888df31ad639fc06d91fc887f32c4567843f069a0d1c550443f94de29f454289c9087e2a42567c5c50c7a2b3a5c8cdff1d32153c6688dff1a320f146e34a1385320a5c5094b8f989e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ea208ec58501e338746fe83831c0d02360858491091a124c2718227059e044416482d91e7a0f64046811d01e216a42dc825a81e33cf42c2847b0cfe18e43519039081a03c211cc21320cd06fe2c2840c81e321342c2842d03da460c0788e071ab6105409a88131c5636bc27a8c48823b042c0468493091a0b2479e84910b0a138c1ec8ad905b20ce408882cf085a139429f8227099608142b185b10c521abc09587c3035e2f9c0df8bef02d204720dfc87d033a2f744208ad3037e2eba102cf3d07b2161433f86390d4640e45dd8cab026208146ec82ed0f51081621983851dd631dc27a8dd2826332ec71d926f1b6d02362718493091a0b2479e83d905b20ce4088867f026205840b2808d010e475412d81a30b521a8c31c4131892612341648f3d0922161456c82d90672044416784e309ca14fc113824b047204c42b185b10c522b0c35780d502c22ab43e1816917ce04765ee811d17ca2fac64386f6823b014c2c2811d177904c633f86390d421a8c81c85bf0aea13140ae41299736308c5e3807d1835042e271810b040a064c63582c10672090412a824905ea138c33f843f02522d842bd412989c60f640c982f509ca11ec34a84cb08d6126c63984750dce2a840948131172a1c2c53e8841169a1d944e1809d013e2ee443982148ecb0a248748f32826334146158c7518b204c420a8e2d247236da373c08124a10f1689b8422827b04f46154205840a042c120825505ea138c33f85850cca17cc2df90410b010816085824f0482095412482f509c6139429f847b0cfe132c21f819305c618b415c859f057644d4639857b02562a842fd86a5020e07841e28841040a276403a809f13860e1c8c1457b8482108460c443f8cfe4b4441b8c0b0af510363838ba884a30e3c1c38eb08217138c085924b02160bd427184e50a7e11ec33f869504a221340c98339059a0b0458e8719106e10fc89b90e9060a078c33883b5004200942f79039081a271c5dd86e7018a29f2338c5d9085110fe2718193163a20dc272853f08f6132c24d8475087e19c4339812b19221b9e42686068ce710b4437894b128e24fc4a287bb127519c60c98b1d106e11ac216884d05fa11ec2658161168a05a498d82430c0f2d34592822c887f064c24d847509c62c7441b84e508f610368748f3302563d2c5ea425182161394903424396321c3430087cb0f3e0efc0f5c6710c0e19ca085c4e3021616140e5c193163a410a09ec9c318b9042e271810b106e064c58e410b827a042c35186a505ea138c272867f039608f412885bf0eee0714239848b085a103404580e924c9072e27183d9027a213408586e705ea139429f847b03262b7c0f58c9116520e3c68f91d91b9504f608586a50dce0bd427184e50a7e19fc2658243049608e42df82f508f6064c1718adf05760ae42cf925d10ee01740218bcd033a072c5b48ba30dc9042e27181a907b23624085413b910e0b8a085c4e303520f6417a84e50a7e19fc60b848b087e08f412182510eee1a842df925d081e213423d829d211604ac0b480eb0216481409e410b909a34148c18e070276042c54b86ed0eca498471649c799222f5221fc43f05c618b435785a71ff510fe0d486e709c61394196847b052246e4171862d057604ac357819f0bf632ac06a8ba7087e271a60bc4e303520f6417a84e50a7e19fc2cf846b05c61ddc121847502560a72373c4e309ca1b9c128824b0bb2305c18b82e30bde0ed42cf4c178a7e06a42c283d924fa0a72373c2f509c61394373859f08d631040d48c3f17a6305a620c67f0d4a0c5c17187770aea494261fc6e708d6167c272853f0d5e17ec61f824305c530fe23d927d13920e7c0b48ff717660e1461c439f909a0e7c61cc84d15291b9e27190491b121b9a60bc1a914d21dfc12d808d04260c74063816124fa068a373c48f09160bd433f86e70d4a1a8c5f487228dcf139419c86e6974f38746ad8e0703160ec468244c58346286407284c48dcf14fc23d927d0bde05840d1837b02d2287c268888701d60b8c121884d139201841cfc387073d018604b8d050216356c70380610dcd21660608858952f2a5c1c1838f1c352a5e74183851bf521662fe844708960124204887910b2075c1eb45f78abe01ac0fb80c5019217dc5b3439f974e48a409e411f823e0e7c54b42ed85da3b9a144c5fb05112f0e00f808923d10bb676482ed1b350f1e12983c688673b0c66a8d7f1b9610cc63747198b5a1c6254bc47309352a4e1a68e62951f00a426383a693c304e4547438193c23ac41c08ea8951f04fc68f4a7f8d2a43dc53f920519f634dc03e8c8c94ff1a5471d8db700fa32ea538ca9714e22a3c53f87bb15252e5e0a4927c93ab2f046fb49d39d2e305c62e46f98276273a09ecc3f172d01062e285c90df100fe09c813c8077010401f803b198127364268bc2908f21340f3842d0d6211ec0cf8c39000a310442382eb13a6275428289cc988304cc1c786c8987321340f38bc39ea6356c01e8bc2986b07e495382a69867356c0abc41902ad2f4e1fa8f589787381c6ad8135189a002c7124031805a00c40158c349653345c6208d72909b2f0c4264ad987c20f7e77e83df1de927861c2838b1da902d60208b28812f2f4c677813519f900ce4ef89e0800b2f0c05a8097000a00cc7334707870e0e3c75a46cb8b0e) (ReplayFast.packedGroup 6 0xa34046847b04ea1ea4007814f029206fc0ed89e3109a19c408f8c4a837f11ec0df824d046f1a5411b41bf844e278c1d0884d0ce2116408fc7c31699003e3d4802f04ea07b423d84ed07ba0fc408f81db085a21343e18e3318fe34c477e8ef50272003c20d9144823f00bc27683f10f5209d40f6808d023e0a34126827505ea1a540df8237833a1b9a0dfc28d046e094c0df424d8a7a44720f6c02f03da41148218485163907b6126802f011a11ec13a87a9095613b40a481ed03b6035c29ed1150d75035e3e184c318fe035c5a641ed852211ec11381ed0743047c1d483a0895700bc13a824d08f60fc423584ab18e610b43e184c31e0e31fc6988dd9193605c406b8c308957023401783f10f5209d40f6811e849b09348228ad2849b00bc146808d04ea1ea4126848f04e61aea1d0c0d50aea326c4cc8993132a177c955424d88d607b408f8087162a3f8a0f6c24d037f3c4435d411f81aa10b43e18f071c6631fc6988efd19c6326c09c817b086e1ee2017c11f0d62138c272847b005e07b40ed81bf208641241e98021004a0e84095819d03e201ac066809f21d2163c54a8c67117e232c20fc505116d07c62bc80a2837f00bc0ed81ed023e138c272853f011a1a5426587a90b0a16240df8c91033a11d20edc2f50cfe49dc63991170d4211ac20f914e837f161417a847b0d2a274c2c48b2f03b601ac0f1823703e200ec09580eb087e06fc69b817119f510fe34a89d3165e162453f92051a6108de33f913f025608dc00e80fd0d46028c89b857883b701140ed41ed805e047c35884e309ca089c34a84cb01ce091411d824d036a2fe421f81ed16da06742c484ab08eb231446188bd11721eec46441ed805e138c27280e7011a01142318074837f04e40f6402f89c6072c046811f09c6139429f847b0f52161401789e30ce206fc021832303b601ac0958025003a0ed406384750189130e6db8e3b189a13d471941db83b601d2191c84d045e324429e8b29240a0e340768d8c83b743a409580fd05c106fe046802f109a095c2c2811f09c6139429f847b0d2a03a42c481db037e071403a41bf808a2c42017c08d0b0a1ea427184e50a7e11ec11381bf008632ac072918d145e44940b4816303c60a840fc8e49018e00bc010801d076a04ac50c822f012e211436984830607035c63f41bf811a118c0df41ed8b0a11ec11b87070256123c0758ad9139d076e61b8d37191a1fac69841bf8d2a047c2c2858901aa1ea4272853f05ea11ec0ed842d091e2a8484581be83b71a5408f85850b1203543d4853f08f6076c0dfcc91037d076e3588b190d2a047c2c2858901aa0a443d484e309ca011403a82a30e1a18043e5879f1e3e076c01d81ed046f068409641ed8b0a0bd423d84cb0e0e04ac24780eb15b207b461b8d37191a34c420c8d8683db04e44e783bf060607aa0e0c46b0d5d06fe592853c823f139404681bf05e649f411b808109c614fc17a847b023e027c0f6913f083e11ac6398b3d00ba078c0fd81f1038221dc0758581047f025c3d4858515b200ec6298b95185a2d344e78709098634b20f6c67f1efe453c2bc816102ca123c3808a02823f023427281bf05e608dc271867f223a49dc571806b0b1e047c0f681a920864b443ec83d283db43a4271806b0b1e0334272927d0a7e11ec3d4810d812e07b46168b4d0e061c1436e86e90e1e04346928d371a16323468b87ab23f107b60f68b62823f020417a823f04a616fc0c9811e85e702042da86a10d4a31cc93e81a30646058211bc1bf05ea023433f80e7048a08ec88e82370842251a11bc0e7223a0204272867f0b661a842fd86a50af2123c081815f0256280a0dfc4e3011a08dc12b89e3037e19940d482f306423ebc1b887db20862d640658064837f023411b84e524fa095c5e987a913c619c40df49e38b5a424a0dfcadf09c6139429f8ae3037e2d842f78b59042e0dc44f182a896c3021c02186c9898e064c2c841bf88f621341178b4d04ae03a40df802124ca0ed4364422f9c7631347198c331c5906fe56f884d04ae11ec074822f169a2d841da8b5903460dc492e81be96c311ec2358b3d0d93078c0fd8097181e1b2259ec07524ce40541548164845f34141178dfc95c7009c00f8023245a0ed40b2846b05512b7e2d3935c95a706a40da904325a20f4c0f989d9804e1f665a48b588aeb129c57142479d5a336c76b87d91db908de272808d13b2091c0fc8237167a0c14170884f0576059211bc4e309ca27640fc8a2f048e0bd433f8ad3046e4974235867f0aea40849b282a902bd2b4e27286a524fa2ab60d18fb702c1276627184e5011a4b0c338927d128e0ed40df8b591f5e0dc450c49c386e2068a4a3c59f05c924ee58986ba84cb411421f4097973e025a0f4c1e70daa38746f18dfd1bd6099470e81e91ab521060a491648f8727f4228845712751ea61f683d885e717bc179423d847a41e23b2d13708590236589808c8dcf162438586e68e0f052456f45899b6e38cc65d807d1c7504c6358828d019209d4098870b0b111bde352867f033a0dcc063821920491b9e64d88c08ac7052427691e1053d131636f883b09d911d6235931a886706a42fd936a811b023435d41bf8ce2042e2f783b4811b042c249848d011a092416782c91e7a161452f8f3d0cfe18e4351811d837e0472176c7070b0a)) (q (ReplayFast.packedGroup 6 0x356c70e848901da0182380c14d2245101620283b68dcf01445ea40b580a227b44f789d10c3e275a01ec03d01691b4e0e98bb3071e2ec2366cd05152a122471246c987e2294a2a4c0730a910f5e02f805b09d50bb62fd86a50bf2280a09dc2b905c5028e001867f0a8e0bb494985750cca27742f9813b05da000c2ba85470cfe09542f98085245e028a176c54704920f5c35880030cfe1a5436484ad24260b3c35186651776458417685888d93151c25582550482093c00185cd0c5a131c17145cd8006064c917867f09961734352870708421f0463982650c2b1bdc2bc45cd8006132c91e86af035231cc2d981a104a60fc423a84eb02920e622bcc39908e915d61fa858d0a9301bc2754547800612ac338842d080a466a263c14f0c2a4522255c00307ae1176358901287cb20ec36f84ea87af000c27343d38cfe076c357408da08a023441b413b848209542df8085049e1014256813a87331c2c3724239847231420d6c6cd0e120e3c0d685491d9d08e60bb816b1b8507fe13c827d25a2323a0f9c24b201106c67a88722813b1d1c372400f8b4e16d42d8877704b5000e00785f91276138c04e8493091a124400187c1241249dc601844b0f463cf2001c09d091a124c49d84e309ca19fc0d880030abe199479e8239049a0b140f981b525a1000e0d8800f013a12441e9893b09ca49cc271853f08f6089c33f8c03047a07fc2c2908907ae0e6422e86a30472093451783f301ca481c6558bf911e6078c0b484c30266000c1f2445d813a003c49d84e309ca06c460181ff21120f5c248858524e63edc2f7819f1956095c79a82d3108d06c649d84e5013a123493984910926003c35884e30bf219fc05b8c03047a0fbc35181b102220ce41258cab26ca2eea1f7c2c908cd08f62b085b718a906c62c283d3059e0ce416c871921120f5c2f782ed0b0a130a05bc2c91e79027600785f9016e06c404e915708063f1404f85790086122c24787fd073a221c79e41d797c60e3c1c68d1a836302dc007893b09c617e490492771806111c2258665079a102c05180e703ae44fc1f7925303621b220ebc0b7001e24ec2fc92770896102c051824f09c617e4225925d0b3e43a417140b7801e02dc0e1c5d919a502de49d84e309ca003c0eb81c303fe422405b8665038b1ff423540b789ca138c0ff9089008617e433f83e90b3e064c17281c5093611e403a80b70f2d07fe22084ab13c5070e007893b09c6070c332854708d5070e0eb82f51276138c00785f90cfe070c2c281ff211208f41e691972272167c17141ff8882410a0e1c93b001e075c17a84e309ca19fc0e18837079a494c3c381930b2218dc17190e910e5070e49d800f09c619fc0e190890ffa167c0c984788387075c021893b09c6139400781c30e3228bc0ff845c8387102c17a867f03861dda0ebc00f1276138c27285f91806111c225866513ba075c4f192c303f20fbc03a925305461f6a0ebc93b09c6003c60181a905ea075c0c9870683af17e4225844703ae0fbc0da871883af17e4225840b0b5a06a44ee866505ea19fc929819306721e8c79e81db098e06740eb83748a8f1ff492e90888957422422392c303f228ba242cbb3148a1b9222ec7a305c5116645b88bf09fa23021e9c40324e90e8645b845d11810e066308dfc86fb1f0c179cc1318b50bae1c08e011c2e0df47064253813a027c2bc423984ae094c12641f383e62fe4151854683db1f0c60d41db82060c5c9b2408da5a20f4c01381d880ef1f0c1758438801f0234007849304e61aec03b808d001e124c246814d092219fc34a84e303b6157c33290431e7a09341e98257227e008463982c503e207b4035858f0b1208166078ead071a39aa0edc077011a003c2498273091a053493984910cfe16140ed820516da095c129824d0d462eec79a823908660324874884684a716a42dc825c849b0b2c2334205810e2b0c10282171eba091e351884a83b716142718077001e0534939808d0d2a132c0ed81ed81ea07b4040823b042e3d741b8815e84770204102c0f502c907b612b8adf01d2071403a9265167a40543518a1e80ef0234007849304e601dc35d411f940227fc4f889e50f76266203bc00f091a124c27181b500ee06a479e92d1036e3da203bc6b109c6003c0a692730922023403b80e717f2047c5b6808d001e12440a6807709c6039c5fc811f036a49cc34a84cb03b5047e11d80e701ea020488e82f3042a07c443b815f02ca0dc4408407789c61ac4148800f091a0534939849109260234265842d163201dc02180ab19560394517912502c60a840fc870d018e286412f801d010e0d0c2d4820509e218043e487c70e4a439c4769191168e29c203bc7a909c606d4007848d029a49cc248808d0d2a132c08f807703b706740e5c589037f324423a4077829a138c06a86b1092210b458c81b50a7e132c07a822f00ee057c00c926502c605840fc85cc80ef0a445ce8a1906e21c3490386010f9605943cf83bf00ee07ac1c58246823f1ac42168b19052249cc34a82a30e1a047c0ce85890c0232443e588c5117a22e47bb87a6823f1ac407a8aad0d46047c0b0884b00a62f746458c23170e2e6c60d8c150862390208fcaad01aa10b458c853f05220dc4903816500ee0efc1178601048e1f2c3cf838b03d5003e007802fa08a072a007c1ed005e) (ReplayFast.packedGroup 6 0x21340f38845053a087c61c89c71091035e00080410d620d0415b82e317a6064c00182f5211614fc3d4867f091644dc5f486a11e6a0a74153821d186901060208bdf0b3e035c8a482e081af000c845827508f61aec19d816101ad026e79a8a3f05c501061f884ed029e2f7c00082450d760fc4001908b04ea11ec19d83b5198a035a001c003008201de248842c8083000c0209045095210b2020c00302d211ec00087a9008214fc27284e30d62362403b809b22924b540fd884d06ca04ac11786071651026e12282e103c6118c15d812b040a2f5203bc7a91b121fb41a082b706e24c1450f815902b649f414489c300ee0b345e781ba80ef0b8c5bf829c8083000c000828d17be064c33f86bb0baa10b48a887ed08520fc41d7840709da452402d8149110e094c17186a3255a280a001c1930002000c246809b0d62010403b866503523cf498d8343055e073c4e08b39061a1d0439f87a10f3e3b344819191237623b203bc5850006123404d814d24e61ac40888193000219fc0f68077059e0b1487492d5045a1a8c31c8bfd17ba0e34606422d94064a3c11641ed89c612340c9855f0cca4b4479e884b263606dc2ed8a7b04c901de0f68003029a49cc248847b000201dc8be82df26360ae415381e103ce08144e6422d86f605940cf4077800607b40a6848d24e6064c000867f059601dc351813b14b618e203bc1a316fe01da0f6c00101361ac4001848d029a49cc29f849102d2064c16c80b7068223cc3d4837113862b6403b92a506d2078c422822f0266120c18181d28137026c078413b94b20932078cbdf00021b2c8a4837c8137064c001814d14de0b24246867f01361a8c0f68638813700043658003029a29bc1678077881a03c2001c169032601dc17a800301360dc41b98707027644e40abc2dd05c21c4c2cf413b80020a9c426819309c62c74358853f08f603cc8a481e303f62f541728b2509e2345c59c822d1a4503ce153853f05ba0b8417981bd09e20e5c59c8453141e055a04dc0030352026c8a58bd305b9026e03b86b1000611ec000809b01e618b45a140f3800211ec03b86b10006132c0d4809b05ea14fc0b4819326361abc15385b5109a3d74079849b0b3e0b940fd81c7003e494433984c3071a2c9469240f38cfe44dc87482bb26da0bb204dc53f02d20b8431684f126362ce415380f2800701dc35884e3000219fc1a0800302761a8423590e901360c742a3413b800201dc358834106e2000c15485b5260a2d1487482ec800701dc00086b106820dc40d482b70326138c33f82e317a6000c31586a108d6164404d8025063a40e40cf400386820dc417a853f02d211ec33f931b000644dc1538b97073e272203bc07717be00042e6407797be45245ef819300ee0fd413a8b1d0cca17cc0d4858326362d243ed813a80ef1aec17a833b0d12064c23d867f00ee1a9435187070e46035a03bc28d0326132c0d486150c5a18ac171829f1e6a13b40a480768c2b0bd40c9867f0d5e210417645cda29209122b8c0c909eb2f0c06244a9a092410a22dc8cb119222cc30f88b485d739e46f881771ad1055e0ab8e7918ae39cc6b484a91491055e7088c451c16055c6a741d79b52384427a8c4481e721341758e1303ae31a44f0841901e62fc20c5c45b03150a961528c9e8ab3079c2068bd48a8f0dc47da81a1033e031c0a48b5c8a17232c460850b116d088e11180c6895716a42db842287c32e5c4e14245848a0b820d6c03107c206b461743c7853222ba144c8770ae22a3a129c1d10ec9091645482dc843f0c5c1a041b195fa2bc44c241298cfe040c0ae821f010e0a2479a82dc80070d0400185b92609000e1a082b7057a4c1442582e315562212000c6950996000c2a384ab09ce1ac4000814d2246484c27591b907ea0fc43e08b6d0b12067464880b48003000c25580010bf23f1489087c08003000c2a490b70006131c0008547000612ac2a4825302521a9412286a307ae064c0d842459ee63ebc1b981608363176433f8c0102060f1c89f81b08253000c2a38001098e04a412282dc84a7000c263800309ce12ac2a48547013e1764000869504a60fd42ba864509d619940d4814918e61bdc269c051013a22ea129c0030a8e134c3518c730956027c2ec84cb032615641298a6322421c1c41b86148ab312ac2ec85470b7a16dc2e644d38006139c35885470956000434a84cb21b6134c2d986a104a631cc1f881a109d6052408380b489a71abc31682e087a718d43198c7c878f17641e3905d10ed07a66ad8e3b030636da094c40d070100b601d81e705e643dc04b8c530da600b40eb40a388ba139a019c9df0066114c4f2406185de001a000c0030d2a01842b0855f0b5216dc3148a6320e215d40008423211248bc88e8c7302510006030800300021c04051853f059e308c5ee8b870ab22f1c603813f09a5028e90880a2800301842af856120e2014c0f4853f175a308c5c38c1b182a10c400041e980c2484400180a394c616dc2d4842b1611018600180a30a8e09540f481a9172e15d403041e98d4a1a8c0c983d280c3000c26381a90146000c91787010a8e4474120824f0492152433f809700c245848ab82670f52077c20687090d42108456c81e88e13025c7198bf703d1018600180a30e0248bc2a3911d0482092433f816905da10842068d051c4a))) (q (q (ReplayFast.packedGroup 6 0x20dc0168003011a1a8c0c581a4811b00b403280010006040491786f50a920ab41eb86b1011a454421686af07e2087c03a814f034a2ecc37e87470712384a046c02d00ca00040018101245e152415684c70d2a0694358818b043e0232016c0030a9242dc016408d80a20bcc4a88453127900b603280010006040491786b10346087c2638b9d0a920ab429f8695011a1ea40ef805105e6254422a802c80cb0004001922f0a920ab404e80650d4219943518571020e0692032c09d0002000c080922f0a920ab43588695099601945b680c9018a3ed42fd8021098e02d435792830506160c2ba8c9103ce1b9a032c00100060404358813d07ea4a4c2ba85490c8a019404e869509a501962f981a90682070442585830b020e8c03241c186820adc1b787db05c504f604e8001000648bc1cc813d03823cdc0109283106e06920e0d151085a41242bf81a5918a22f445d88b90d3e232209ec00308ba040204ec003020248bc3588bbb033a032c5b6845d085a0fc404e4061826a018208fc197218104363e180908203000c27340f194c612aa065cb15033902762168021076d02468c182511781020e203809080070004001912d019605349398083010203d40af89c302c9020e065814d092612340788f3d24e60004001912d033a0adc82284ed0d620b1404184cb013a116a078c0cb029a49cc0008003225a067434a84cb0b0a072a041c0cb029a1234939849109260004001912d0cfe1a5426580b701060dac255858507de18b4351832b034a16240838c9b023e1ac41a040838196123424980b70002000c05480a7253a0a3453480830d620b3c1a0930514be2fa2065c0030002032c271813d0dea01ac07881a9216e410c96889d9250503c609e80cb09ca000c078927d00021bd4066806b1cde14fc896847b0f521614080922d21d2071c08641018b0a04f406584e5000603c493e80010dea01ac737808105ea14fc896847b0cfe0f840d18b9d02ca1a8c87481df01d604040f39137047d04f606584e3000600040e0813d216e410c03590dd250504f60e0813d0002000c896847b0d2a20dc9418021004a3cdc8e88ec1019a0e642c483c714f9070609e8001000644b434a84cb0b0a07048e8801d1d82072a0e0c47b10da0a644e9413d819614fc0008003225a11ec0b4804103420094011801d01d60dcc9418f3723a23fc4534843e82770adc6d340f181960bd43588003000219fc1a082b701e204ec10f831d027a10840e0413d8cfe169c2d986a1078904ee06584e30d6200040c98b1d06820adc17a84e5000644b42658aa12116410c2bc811d91421632078c0cb09c61ac40008193163a0d0417a84e5000644b423d8695217602a4053929d15423ed400e8ec1145a0e6412c813c8197000c000828d1e6e007437a912d00822f7c85b908b046d0106552819c805f177c2f18958800700bc03b80410c5a18ac0c9829f171619943d486a30006422c26587ed01960b8423a8f5d029e058464884ed0a7e08ba065c02f0fda01dc020862d0c56064c14f8b8b0cca1ea43518003211611ec00084cb019614fc3588341260a11d40c5822f1fc63292065c02f0fda01dc020862d0c56064c14f8b8b0d46000c8458001051a2f7c276814f05c611940e38433245a032411b4041805e000c0c980010cfe132c84580410a7a14fc271842d04a612a458e82b71b1204ec23a4041832619fc02086b104a60adc1a0404185ea064c33f8bdf22a21abc21687ed04a60fc41d782b9056e1aec36584a903ba0dd42ea901d16ce221a017c041000600bc0a28111091a064c000867f099603c4358811d058a3cf43d4914b0bb611d406584670d421a8c0ea816103db324426141d59b7a0c92065c53f019604ee0b08c91045d032e7d780cb25aa2ff45fa8bdc823b00bc02080f10d62138c0018145029a123400084cb023a157c33281a9109605841ba845b013a09f404e81a906ea19942af867f026204ec2c085db179506fe0eb8e0c8277256c14180e8826320dc96881d5050603a4251411d805e010407886b10006000408e82a70bf604c4351917d1e6a07e410d8c3482630a9c2fd8145022219fc265813b0d5e0b7c2ed847504fa18d46de809c823b16143d4802f008203c429f8003028a08141174041805e12340c980b7059e000c0a280010996010427186b1068204c4351811d054e1dfc7da8fe3031611d20d7cfb5057a0782098c00100821ac41a084e30a7e00bc2468193016e1ea424882d911e60b3c00181450cfe0fbc85785b1035e47c46c48ad90d5e2f7435e821f026632440e94041805e12340c980b700060514000867f09960a345ef82750d761b2c19d8161026217ec02083ef0d4613d41334041837e2f72017c02f008103ce46488b5115e035e95c88b28083000c00084cb0f52010427286b12116035c07992070253452c358847b099645240f181fb09ee05844e3845a81e70bd40c9847b05c2213c16e81570c5a073c22d80f31e6a2ce40948463254a3b5c3a384a6825304a40f389c681af010427280d7240e035c00080410d620d040f6862b215e0bf41a084cb06160a5c12141ed8006213406b914b00020104358834103260bd484587a908f62fa48a489c903c62f5414d8a471a2d035e00080410d620d0415b8003211614fc3d4847b012e0b8c5e980d7006211ac85782a71e6a) (ReplayFast.packedGroup 6 0x2a12064c0b9085a073c15b82c508b62ce40df82eb0e420a6436340bb800a01dc001848d0926027402b84e301461a8c062867f0c6a0adc1ba82c507de124400080b9085a07fc10284c2814706a42c2800300ee027402b8491000202e421686b1000a051426580a303da116a051c00300ee027402b84e3035208f40008491017200140a28fb5035e0a9c0648846813b000c2468493000a17e407a8161202a48b45ac815f056e21e40438f3d20e2112202bc077029a29bc2488005028a000c00080b90d9613b482280571922326464d89be80af000c2fc8077029a13b44e586bb0b5a3c4400282cf14de124400086cb0172051402b407780ee00140b08001014648bc00280770a920ab405a84c7017640bc1b7809d1f5d02ee00180a3016a455c80940a3800a01dc17a81610176021c354824700ee000c00280a30176021c35485f916b206a435790710c3a3f142c840bb800617e403b800502c2405491682f50896323c1d280fe81471aec146864901461a8c05d40c58cfe18e479e823c814717e433f82f5020648b480a815f10f2322203bc00100ee000c2fc80c500ee028a062c0b9009d01de03b86b117be001484590b7022204140008005018a4b441ba8283073203ca062c2f5022204143518001000602e403b86b10d962f7c14680050cfe323c062828105064524122809703ce010c17a884d08f61a245e5923b0f46312c4e38845226e326c4338809090504460008003017201dc046807705ea1ac45ef800322923ed400080b90d960014426828d08f61a54062883725a20fa40ec801f01860e643128a7d17a103162fc867f0189041600180770d62001414680bb8bf21abc31581a90c9211ac14f87fd088a485c92e4077800a000c00080770b0e0a9c7da8341017202fc05d827904fa323c968920702ad02ee2c382a7025a17e40d486af191e1874316862b00862dfc13b810509361ff46234077800a422c000807700061aec05c84e509c60014088812906820dd405d888d0406055a094c0010d7601dc1a084e303521dbc0ab4111800a000400186bb017201dc1a084e5099604040888375229204c40fd82e502521ff42cf41118996001403b80010682116c64883808203116c032cc9100c901de000800301720bd42fc80771f8a10b43fe848b01ff1994425407780061aec17a8005000201dc07f81930d4617e405c84e30cfe0404021811105ea451c44186390bb60c7c15f8c6c82230c54450858e82030bd427284e30bf219fc07484470896256c3f980490b5a16f4204840b180a16442cf8b2081ff3ed42fc867f03524d246478a690b5e1f8a03bcfb50006001417a80c9032601da064c5f90cfe43a45e792d1018b323c3f180c30b5a008483b40778002000c35d80b90a7e031442786a3012e00047da80030d7602e442682f509c611ec0e08be900ee079c2458bd5138e21140d68b4c818b17e40d486af08d61ff414e4077862a01da032cd5b1c3a06046db40058002000c05c8005016a17e40324005800600145cb80c501ea03f41bd80c90eaa059207ec5f903320dc4225840b02c903260008003000a2e5c05c80c5092210b435d84e301ea0dec42c8165054e0324437830b129a242c4a29285129503264e28a50818b001400180c508060322062c0030bf200145cb867f05ea03242d68409018a3c4432480fd088241c40d1866503b503f60018005019203143588bdf2292000436580b908f62e5c2238199018206a40ef82750ab103262fc8445089606640d481c50d5d0316001800505ea1aec2fc8b970cfe16b420480c5088241c44e1866503261c8a062c4090bf2111c0cc86af0c3a18ac2c84005800a000c00080b9a25a17e422591570816029a03bc67f05c61bfc23c4005800a01dc05ac6b109cd01de00185f9000a0196809804f885a100c1f883b7073a1112002c00302d210bc000867f000a14fc27184e50d620194248848d00ee49cc0ce819f1776010c05c80bd01820dc403a82a70682078c088887508ce0b1444387a3057213c41d383cd03c20bcc59c81d717f6013c20c8c3c80cb001427280030bf2019409580ff01fa02d42168fc5091e3cf403140b58326001427280650256009407f859080cb001417a86b1000619fc0ce8bbb008602f4032842d075e221c89b40658326000400286b10bb6000400286b10006067c1b88341033a138c06082a717760bd429f847b0bf219fc032859f093602d491d81b305c902d66c4832280cb0bd40324005800617e433f86bb0c9200140a6927309da067c4e586a30b5a16dc1f78692800b1aec32480030ac60014046c4031e7100165ef90b717be00042e68003033e0dc4351819d01821aec32481d117be452400086cb08f617e433f868900ca167c61c82e30fb6079c312800480cb06740608043091644dc3d1802d833a010c05e83d30c7206e42df400380060f5c2a4922f005a053403a904507ea01948918145022a0074062839903490196016814d0006040491786b1224604549098bbb003a032a016c001005a02348968064805b422c016408d800648bc00080650dea3cdc00e804080cb0404001854907ae48bc016814900ea0fc4216845c805b01940008003020248bc2a482ad0d62023401680871f8e031c0cc931b0c5a131c170809d86821d8c10e8432811b000c2a490b6805b01940168b592506)) (q (ReplayFast.packedGroup 6 0x297a07ec23916ae1ae2007c0fd05ea08947f98447046e03f417a8225047211c424d800f226a207c89b400f81fa11c417a82250472279c35c931b0d5e454400787c30c4a275207ec0fd045f199c35c40fd845e08dc4f3823f0ee6040c07e86b8847f08bc4f38197062e1ae435d86a50d1217bc0ed855f0c66132411ec3ed07a908be7f98239088e08ba11cc4b9034508be11782378d0e1aea117c1a3008a048c07d84b3002613bc0b283f1010210b4086422da4621ae2112c6b90d7619fc33386a50d0e1a240ed421b8d0242aa009c6810636004c31c41b983720816102821b12c2145c4a9421b8a2a14844c84205933a2554296898483ab0a5c0ea41ff9e1234cc8fe8d9c836738fc8a681b2809f454402741fb9cda37fc09f81ed819e31946688ea31bfe15143dc41e99cda346474383b11ae9079e8ed838f223631c2077ce991b8e37fc68c8c8301de037c90241e5880646a422241d781021bd419e816483ab23ec8de88f8812b033c14c809483a738fc6f080ff172234e45b891db0a9e1bba0e8c1151e6d04d61f88135077506ee69c8739190903e64ad90b7037603e2047ceed1da20e0c751404d81ea1244026816507de023c2d5842a838b38141c48e1083732a5c7348eb3070e38120d7c42d098506b67be8f85007105163d8841908363ae209cc90305a2241a085c5d9085a1fb4389825a80eb0a8c1508074820301140ce880a81ef03dc4ce8a79130503de5198a790c6103ae46588cd119217145f940d989560fbc2d585bb0845030e63f8ce31c823bd2015c3b5226e009c18c82248047170c2e488e0800300ac01180010eda18742fc814d0aae13b44e585ad0806042a015c0010056155c27340b38d1e1a4430e8896805700ac011800120ae16140619111028a132c05940c38056008c0009153222e475c0ce89c3047501e60d681008057008c248842d0002415c2c285570185008e00080d90046454c84540238046000407b40238002415c2c280d91a7200ac845800120ae0524095802520e203ac0119153033607842ab8e3f01fe00ec2738bdf09da04e423d830507ba079c4e7402b8002415c2c280d900561a547ba926d172e445c03c418d87ea1dfa0bfc17b02ee32820b3c5570e9d03ce21a8a0713f5018e079806281ef155c26240db868201f612782e280f337846758f0b00fa3c3a031c1b901ed00fe2eb8f6c8057036484580d9029200ac0d780010aae000401580d920ae161423d9153029204ac01181e100c62e5c5ef84ed07ba0fc48ad86ad21d6066c26280d500f200ec69c81e7007e3782059c0b308e90366000855701b2000482b85850e9e38fc6d181771441036606c80010aad0366000915302d2415c2c284e717be11ec8a481df1b4634e4769881b1cbd02ce5d092688067357471e818d197900ae015908b0002415c0158033016649b4647827d054e20ec36f8caa816700042ab80330056000426286cb1f4e3dd413e87d502fe18748fa4041992207a201ac317018900ce015908b0002415c2ab82751a72139c23d8bdf051a00cc01580b31f8e40bc043876d24da3e9c141804108d645240f387fd108a00d2059c557015a1162019c00120ae323c3d4802b0aae09d48458557031600cc059404181d603b407781671a9100d66428d39178a00d406c80db1d3100d601a86f91b0100ae000905722a601042a481df0aea0f948a481e709ce14fc9178c851a72213471f802b027207145cb81d124da066464741d182d21ea4501884506e205cc2f783b2838b05a40e28de08397072c0a782e0808301040009243038d072e170902b05c9010600080410bf2415c3b6846b0ffa18ac30e829f24ba1112020c001008211ac35385a70326042e34581c680830fc402081cb0676042a0e5c001038f155c0d8404187e200048a983b50042009402080c70aae0a32059cbc51b3a32046998eff1e1202cc67241c581324762088c5c50ec218ea067c111019d070680090e6837f08e427941af835e13aa0dccd9d1cb60bbc76541b381fe38fc69c818b2452368a0d7c3f1085906b636d8ed2834b35d40ba8e8683172bb471f415f870a3a1a003cdff197a057c6ae80071bd905fe28587c3174a38d20b9c48307be074a0afce091aba0bbc6f641578922201a09ec8c9117622cc10888b4826b10b42ea8405085104c659c88d3066a24da094c8bf0a0622ea08ecc851c7e34e40f28de0822b176412085be8223037436c41058bb20972080ced31d4a3c2c7818efb1b4604d4070881281ff2e5436a40f980ba0a2207bce991cb63b2c6ce8ce501a604d400340f399ca376c0bf8d9c819309f458d40c596e639f46ff838b1cd902b671f8de102d6368a03dc7110a9e01ea03cc031189e1fa4056807881871f0c78540bf8f3a144205dc249253902d65db80b5195a05cc6a440b582da05ac65040578682212c15b855f00ad028e5b88e98813b341c1c78d20812b02545c1838f171d01de437894280af04746144005a60a0d02001c2f50ec900060008077029a448c00185f9000201dc0a680b5245e00140a2867f099604540c98025003a03e407b8f3d0aea323c83880c3088a3ed42db84ad0d460402000c00300ee00142468493092205140a680010cfe132c04e80570a7e138c35880b901461a8c062863501ee0fbc15c82b706ea02fc05d80c9077209f43bf80590f5a) (ReplayFast.packedGroup 6 0x45b204ac32110fd024631f82f88117194c41e40898bd21902041c34d0bb90206334888a80ff19a41e7407d97c22f240b88c2680f722fc4668517118101e65f08c270a8a27da039c0ad00f5013e10d8160805b111c07e844b00921e8a007c00f1d0500a604281d080270d2438b400f999237ca006c8bb117e13ec460400b80160b3c005802d001a003c26d84710086053c0b4801303260334426849b10e601fc8969277021e08541d78d391c7e00a406e80df024a30ea007c2f508e2003a016c0ff0016003423882f5001e004e23d800b02d244e471f8d391e1e1514592400f846e1ae4160886a801b2a9c005c00f005a1244009847b001a002c0278669096a12e4018807f01c649dc79d840f0b0a01e2027c00f005a124400680d9036200ee33e807d07dd00c625c819c805b002c006800f09b6137423d8169005a03bc0b48577013a066c5218d5d071e3602016c00b001a003c26d84cb005a05a423d80ef03a611c42c2858f066e19a40fb80571e8200c2016c00f09b611c423d800d0026002c8e986490d16126c12a80a500d642dc0e9400f801a392c71f83090a9e2dc4641400d8d76004c005867d0d0e003423886b90cce4c6c007849107de02dc06c92110b0a18945fe400f8d72199c26d84710d0e1a2433e849b05ea003c639912d0bf215ea007c2f50d72199c238849b226e1f5c0d086a51276021479783af110d0036009800b001a007490980e30339003634386890cfa004c00586b90cce4c6c006927718e603c42019089236617e408a84b7096200b2006c6b90cce4c6c34a800b02d2067409184b7210213bc41b807307e200340ef803b0b12003c64d8824801f03fc0078588809b151464a8b98803b053419f8b0c802701340d88013009a013c04084930cfa1a2c03e85a70b5a1fc41f78669096a1614222801c80f738fc6f08c85026601ec05140818d7619f411783ef0abe47dc2c28077983621945c3404f809a2c2403b804f0026002c03e867d029a484c25690cf0cce4204787819f2206081203bc013029a42041178a5f00ed01f63108a3c80ef19f4256404f8026484c005819c809b004c0a6842d07e21244277401d8f86081478340138016007400984db08e201340d886490d16169c3f8804f00ab1924345849b24ba169c1f48444809f002c00984db003a013410287c320363a52026c471085a474c1d7811d021616143348056806315dc14b8343027223f2015c8e711a60554468401d8056002c009801f08e208dc35c86bb09361a2466983e9003900ae01887c30122004c23882370d72199c24d802b0062066c1f4923e805700c4005801305ea136c23881a1046e1ae44f386bb0936199c98d86a50d120ed492e80210b7e24ec01540318026002c21683af091e11c43f682f50062010c35c86bb10d61a2401ec429080e221a018c47101061ae4333886b0fae221a00ec667247a066c91f401399e60074009401f8482067200ec00b003a067c25c822d021a06e48a886ae803b1aec018819b00161a2400e80c10d721a94027884d1276007c01e8e4b19361b3201eca1500ed007e1f88054803b19f40cd80430d72199c352868d0196007c00e808901164acc2df87c300a62e1439c8baa8063002c0b480cf046e1aec33e819d0202048c25c84b3096e049443e86390d724c6c277908100e60fc48228a3f006206bc006803b001f278464d81728017002c0cc800f225a44d401e80f51f6e134201ec07d2259003e0058087001e03d48958165067607c2007c03d08f6002c0ca800f033205a42bb81e8807b003c6798013826a10b472587111c7e34e47878efb0a8a1224585400b83ae003c00580130c92474c34582552175004e0058081226a075c009803d01ea059434084470ee62cc201ec013001e071c00781d708e211ec20182e90b0a111c25b81b28027002c040801301ea44ac0b283170672029c11c80d8802706c40eb84db001611c4040913509ba003c0098045032e03ec25c84b705121aac0b2822100ae093c04f80f9040a3c3a009d13503460c5c06d400b83ae003c009867d0c92474c34585a70b5216b401e844f001500f623884b507d20fbc24d400b819e003c00981d70c921a2c2d491d30cfa136c26e847b01d2013407a912b07de0cec3338669096a12e40b28585007a499471f8c8515b2078c099886500160814779404d83ae136c007801323a61924238849b076a1a2c2eb85a7047e17bc18b87fb0c49004e0eb81e7012a124c238801301ea068c18b8165081606c4895804d22b612d4227409583ae003c0f3842f02d202540cb857703f50256217847b02d2025c04a81ec83cf075c26d800f03ce199c5959057062e065c91f85ef07a907c621681b08027011425c8013009a06c20f3c00f040a3fd20ebc00f03ae2cac3f883170b66079c04085ef23361a340f841e7801e075c3f88b2b032e1c048a88b09026a392c12141d78e02003c34681e719e6075c7258025024a466c121cd390366122477d4241896e111a0f3c241001e33cc0b4842f1c9607ec09a8e3f0e22079a120c00f19e6392c3808135085a06ec10287c31de508fe3e18e98801f003c0cc8195047e11c426d86b90cce48f40d486af247e16c41ea884b0bdd08fe007808703321ae4333923d26361a3406340fd888e1dcc802400f801e1c040c982c908e203f4112855f0b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc001867d000e007c3338f6f0bf248c411b868900f6029c31181f306de09f400e93230d921c8c00580410742030a00fc00d000619f400386b900f6029c124915f003d0076201827f0cdd0036006833f0005003600e8667000e0a9c9878025000e000c006801d0c920a9c99180b508b10096001867d001a007433383ef0c9211c4435859f0fae001c1d785d5015a188c01e401d8006003435c91d30f860814784400d8006001c03d80a7049200743338fa90bf61abc9918237016a0032010c4fb1175007635c801d003f04d4016400b800e0fd40da4003800e33cc26e84db001628bc0fc804301ca058c00f8003202200c473040038006001c67984dd09b6002c0728043004a1aec00f80270882110c0108277016d009e90b81b0804b000c35d8f6f000e007c878800b80061aec7b7801f065a111c25b800b004a03aa010c0e5008620ec153807f03e5007e0018007003e015c06080bd054e02840e181b0803f001c00181690042007c060819b24161b7c41d92450402009c35d8ad50922334c016c0970e22250a013c007003e000c06080a6803f001c0108003088e007c02483ed096a087c18b824b004e3dbc01684dd00ea0dda016c00319a62c22013c1930d6e1a9433f802c8043092456e836d0681000e67984dd09b6001c0018021008603248928fe3019d008600186bb065a008401383171e8a1fc41bc402180061aec1968021004f2cac3db80dd01d500860d88003000e33cc35d84dd09b6127c01380e7049247447c08add17f200841008fa926ee064c1ea806301e6023a013d1510fe2025c4fb88c11c7a33a40b68dde8007001c67984dd09b6000c02180e5145e058c0fc802720220fcc7ad8a19006301d43b1849103e1009e0038cf309ba136c00181b1224a03940218027000a09243388075080e031a013c0e504fa0a9c56e80d9018d000e67986bb08e2000c0c9802716563fcc11c80f3043601e2013ccf30d76001c00190110062035423d849f032e009c019809709220fbc38884b501e62bfa018d01108e2064c01882390346086c092834102ca03662038670806340448a884dd09b6087c18b824b0ce216ec9b2801b01b1000e0ce8031034201140d88cf30d76137426d800701b21a0418a836d07de2b7400140d98682092403a91510fe20dda067cb1b016f01d400240b5819241f402040ad8bf62b748a840418082019203dc5870d1a3f3c277406389720d74031807a814f1b7c41d84ee812f025c71a85451e11025e2a1854f1c79023e83e8da31c7e038c6f0407f82c62f846088c0880fb061c659407b81ba309a03cc96112ba24940aa890c80e715cc0af8e6c80cb02dc37288ab02ee317a031c4b900fa0d7202bcff3088d00a615781cf06b60c3a003c00700524d8a019cc2717122f845df8a491839002e0058032804f1f0c0ff8e34804b037c03d400b82fe3682003c007004e0524012800b0362052425c867d0c920d72013c0070292009425c84b30052002c013806300ae05240c9884b0faa01e41ae40638052002c7878e3f0a8a018c07d90d280c701944604027829212e42168b8d091e0d72012c029210238fc7878545061100768e981350859001e01281b1004a001c00580290cfa007432483ef0d16199c25a86690b4e16b422285851e1e38fc6d1817701b900760a6868d22460b3c00e9081077601ca012c007001600a40748491085a036431384b522c203cc0f28759016a22e2003c0070362001c014800b00c6136c23886490d16126c2d385d7076a00840128027014e01fc71f8c8510ca3c2a03fd0b70b0a07dc03f40638d1a0eec7258efb1a7206ec244911d015a22ea003c0ef09ba136c014800b000e015c71f8d391b46290c078817502c20c5c7774057a16e033c2c2400781de11c426e84db08f600a4005840f000e21c40b0831700ae42dc89c91cf00d63f1c04787b701b9015e71f8d391b460b6c52186ed031605d40d282990dae45849108c78800f00a40058b3301e242dc89c858503ee025c33480570216444405a80ff00c623042a7800681e302b456a40ef805203a65998cf281c7441467540cf83ee3e72032ce3f1bc205c47874029805218a42d886b90d5e00a435d92110016157c2c285b10b6e41f403280cf23ee111425b8c90819f157c2c2804f184501962af8585078e2ff2020c6670cfe11f2014c6b90082473c02086b90cfe199c01484dd08e2136c067800b044a08dc35d8be906ba1a2491f8065041e1dbc242844117950196027858500ca1b9405b88aa80cb17dc85b404f81d22554297898480831ae400580cf0052010426e84710cce19fc11b804f06ba0192020c4dd0cce19fc1128237008100a635c802907ea4204037858d03521ae401483f5210201bc2c685f30292053c34686670cfe033c00582370d761a240ed81bf090a07541418f9d17b100a6184868d0d72033c014923101c603a628c852312a500a635d8689061219fc35280e30a32148c4a9896510d2100c0148cd281c7069c71d40df81be2674298898481bf1464292899081b7232446688b502aa22ca020c35d0081033e00580db019d037637189f70b1627a206dc47109961ae411b867f0cce21ac1f7859f0752232446188290cae22ca067c00b00190336068877a8197178434e40b782a21baa052c5c70821028e3338360813f10241e5409d8bca) (ReplayFast.packedGroup 6 0x2d7a0c5c6550602046425782fa83130d3c42f40eb81d6194c0c041879f360c2a0c2c90f02aa249a0c1d1c516a106062ef856c82ff01444b8417580a225ba0b9c3011359057e79a8c35086505061a58908818746ec48740a780f6029c0618c431a7d04e68e28b52815b05f4061407d80fa02b40c4817d0322328a056c07d015a36d40c28cb880fb04e40a0807d1b5505060b8817b194d04e60568e1a81773dec7cf865d123102a60288972814f05c405340538282135a00fc01f1331012e02983a90956012c09c8bdd01762a040fe805317ae1054551804b0b7216a40548a8304b6235209cc05323da306c20a8b0e815329ac0549211036102ee8f6862f0176012c5ee815f0611012e09c92110a7e154c2af858500a60ea47ff84ab0b6216dc5ee8c1b009605cc2178445163e06020b9c4cb0abe158411e8053082a157c2c28c23182a05d42188487160a2c0c58092af144d04e60b9855f0ac205fc83884d90271060602983a91ffe306c6118bbd082a4bc20bfd1ed17ba47b429f813908f6012c029817f082a306a0bfc05307523ffc60d817580a63054611839b24c21d5c1d6413980a60ea409c417380a60ea4255862f0176404a0b7c8df065e24b20b6c8cb066222d20b2c96d133e0eac4a4416393460cc4497415f8a9a307a0a4c351121d04e62559012826b428c17141338a9a3b12002c341000a0adc9518222824b053c5ef8304824748b40ee411d8006000208ac54b0a9e380a087c7ed085221ec195410d8bae175485d40619ab237ec7028de900c232e2080d2110201042e7d886ba8203085c2eb8adf13c616fa07fc0ff0a5a14a459340ff965a14cc5aa4009801228aa071c301069a038a07ec301069a0e4207cc7a91fc20f6a079c5270d9d03c695c80cf141903be105820d142d03ae81a92ec81d3454421687fd1f89039e14b85c7035900ce1a2803281bf18f433540158bbe15bc2b681c9077a0052019c63d0065032e3a08006819300042aa40338562032430f401d803a25dc019891501be24b41b891b3035218b44ca80cb265e265c46f85df1f221f2c7bb92e70e7623ea065c977003a00cc06f80cb1259037e48a866301ce24544cc8301068a0ac433f89972572237c90885d701d226547ed88fb06e6037a074c9151332265c95c88df06020d1415885f9104e19fc332933311f608342f282970e3a4a5419681c9232a160c10a880d079a220410c888881cf2454158899b1332187c31e83450193164c5a384a10e66217a019c977003a039c01983710ea900ce4cb8955130a149c1ff846f133600cc4ca89990f4e18f43da8f990d7e13e431d81510191034e4cc89850c7a034a073c95512ee265c2f180e7132a03a43d38f770f963e4499a40e9932e266c2e280e7132a24b44aa897726aa26643d38425162d039e4cb892d003a039c1b9891511f603a499b899881d303944cd40e7932e24b407393391331039e9ac801c81cb0d1c44a40e39fb6183452a40df8bae0bdc8af8213067e102c8778f35244903763e58ecc81b311bc1ff87450f65033e15883010e39032e1b880ce80670dc49ac401d804a00cc4ce89770cb6032c4cb85e1067628dc47d80f70d2e007440188df0e561e842e482950c060d543ef80ab06120cec88a91c7146a27f2019c98500660adc4ce89770cb6036446f80dd0fde3c4c2b2934502a24a8c47d40dd933621544cc40d98066032c00ec339003903562e386f0817718a405d40cb819600044cb40d396ca2452067c6bb24d9032e4cc84cb133a265c07b92cf132503268dc932c816b0cf41394049816a0122050d00d13250186069806080f701ec0508e1a816b02d4755838f1cf1030e0538dab031e34ea05ecb7909d102ee31086350c66228a04fc09f1b6638640c08d56816f0b4c12b407b814201ea05ac38d071639a2056c0ad02de1cb2056cdd102f232a2050c0a1188635140be8d3e814f060c0c48d50814305bc0b58d92813f36445ed408f90021e7c40187af107218dc1b14025804a266203fc8e7099e236a03dcdb50302356202ac62b0929013602a804c80f315444bf40639726018c6fb40778cb6197448840758b8a172447440638a9637e202bc06d145901562a085451c31007600e86210b521a4c31986350c5e18a44518cf2803b00740c99346809b386c2a68ee8809307146fd4041809201043c48e36809315042a285431c5d01062a6854f1e09007600e86b701ee3b7a00ec041003a06c44cd833511be26144ce897701ee265c8dc846f1f7205444c988030ffe1e847cc84f907ee0ffc7bf89550bfa17d447d875f1329010635a803d80821d7471e401d80660074173403b8d8213e200ec033007600cc01e89810d6a0074020c5410a8a38e200ec6b5136e196c1a5869b10021e7c00e84cf134638e431f8f4c80771ad401d403d806613fc49586b5066200ee76d854d1c2900ce9ab899b125a266407b863d133a0d2c065899680630cc4496402d935a24cc362891a804f13f44c64025933a007e48a815512590076583898c801b153c026400b86e22caa003c3470625000e00380030abe014c1d4818d095602ec5ee8053075212ac03b400380060034005801d001a001c001800b0c9211c426d867d0d121ae4333809f0bf221ac1f786230b3e334c1da401da3a6192423884db0d1601542d385ad007612d4222400b801a)) (q (ReplayFast.packedGroup 6 0x19d42fc80e7126203a41b993330c9e005449a40e981d21aec7b7801c81d302e407381ff022d039e05c80d10d2a199482b931b0d7647140738b3703d22a2448440e794ba2a64574928515c9034605c8936818b144c57a4015802a3ddc3e580c1018a4c1c103929a818b15742ef80150f6a3c641fb8fb2817303442fc933f01720314000898b0a0a2522068c37124da154c35d40b986e23edc0d485f9267e02e407440c586e249b42fc933f0d7626bc042c0010aa500ee1ff833102a6091c1a487ef0fc218ec3a1860b0075015e3338898803f07bc300400b9f3a42e402b895a8007007c00181ab11be002c062892d12ee245408c82b120061cfc39a81891331007e00f899d001600744bb80c5000624541a78119047e000c0f888df003e267409b829301030a9c01a401f8006007c4a191d30611007e4c2800300160fec4cc8977018a14ac00e90531c7a1ffc7cc91cb02d6245418091688017000c18486490016230400f899d06ae1a2c2eb8993132e237c14c917b1331007e18480031ede474c12582af0c92199c005898512aa2304001899713fa178c00f818702c228146ed401f80060d4c057908f0ed61dc439e86c321661f7c49690c311bd002e001801f0016415c3f89323125a169c3cc8248803f26744cc865100060f244b391d31286267448a801f06a21f4c1b6899701ce076a027cf9d21720ae481e40038d72000c02789971332007406881cf003a4c8c0ed80d10cfa0c1c16382bb0572245406780e302de26542eb85f30102021410c825e81a3092c1844003867624b458988df0416013c00e8687065a265c00180d1133a1784854891481a30344184404f9332265c027833f0676237c560892c809f265c46083091332013c50280f4809f1ae44cb83091332013c4138883064e245409380e3132a19940e240f5a22a250c324892d069224b4139899311be05bc839820b05324b22027c16111820c2432486b9009e0cec07a404f930a013c295819b08e225da07ac309222a250c35c8649133226141fd816102a203d427c91cb08d225dc15b81d081eb1e4c3cf89150f8a264a027c985009e14ac918897681db0cec83440d184960b248414095867649542eb8fb72372405404a40cd837612e484540c5803a230202ac61d00a901ce4a0892302a622da01acdff006a3a8c6ff85571769014e27e8964806b371c0398035029e0c141018ea4806b01cc17e803517fe3a7c2a680531aea03147518555094a007407684c11a320ef407a814b059e0b141618a8b133226544cd863d01d6265a062ce9f0a9a00d406640539d3e1534039803517fe0e4c0628e87093e064c1ad81c31d220f8c02980cd8aaa2302029ce9f0a9a00d40ca855519a2034402940c594ca155400e407380e6031483e8073018a0c5c736813f006a06640cb8cd11aea3a8c06880cd0a8a1c0c38286f30dd2042468c80fb20ae05c448a875b024215542178437093e1c0427183d91d2105c682b9153032e35d418b82ef1c9e11340f040fb8dba0ddc13188510476319201ac0351aea05dc751403582d23a8c0bd817102fa33446e38e8701f6409c043803502b903362a280cc839b17ac0e68728837706ec7b2424f9ede0322126c3310c761fdc3f787f90e563ca43a98842825f06ec097424b88e219240e84249826e265c4ca829704de24520e0c3470382001a123cf2902a60d2444f878e81970cc4106864b0c12183441180ca848b248c4a592b91215090e2ef8ace84831ac48a9423f86de229c866423d8532235211cc83923c508b6197822c846f1cf435f8893000d08be198820d1fa21cfc3cf863d237508b60d392b68423156c3de41db920604dc4778b8111d904de09b8117231e23ea09bc903120223b408b88ef03b64ae435d88cf06be0cfc88a412791de0d64458811711f60c2c1ba81a711f2058409b8daa822f23e48d388ef1202171454388ef022e0ac44764117a32223bc8d383310d0a1fd42098117093e07a208bc73511de469c8c888f7022e23d42368211024e241a108c8ef0cf6464405185f311fe427c47641178422241c47686671f62045c42f8902842323bc8d39191024f049c47640ad842202b4504422586a226ea10ac29905fe08543f2859d2381088e58988ae844301dc5208982843f400c48e421b9fa62ac210ac2ff0c0a1f92109c5a70d120bc4172413782a622c2076c13701da09843e641f5957e24e20c6c1f5050902b6056818c842302b44f985370a5227e2056c5310a6e2d52053cac7127101ee03d80ad014d083e0c990f2840b284c98042018cf226b44a5891d13520a5c1fd85c70e4d07fe4998935121207f6071893083f725b44b7890f01c625aa0fcc5c70ba623920fbcaf906022a720f9c297142107c619e81f083db0cec92a81ec83e3175c34841ed9066433a0f4c90511ee23bc8c888ed16ca23e20f3c9ab123e038c4d741e59192078e45e80331165077e486861b1249076e47a88ef042223b20ebc471263d07561bc8dd48097012c53641d3809621720e8c04b10d5071e0258466838b012c425408580960212081c04b0205070e02584ba837f012c85e41bb8096458a0dcc04b22c106d6025914e812b012c04a41b3809616fa0d7c04b0c7106160c2896e82e705cc48d41a586aa46120cfc6510cba24720cdc04b0cfe1a8c649418f95224a920c6cb6f0a56) (ReplayFast.packedGroup 6 0x23e2e2863d0f4e0f0c3da8f7701d61afc3e5863b07124c1a045c1931f6e06ac1b88094803b1364045897312de132c0478927003a25ac0528fa9121e1ac430f8970814b25b408b8297012225c435881ab010102462ef8331159d007600e89710c3e243a047c4d9011625cc2659133022e25b44b7890f03f60c0400e81eb12e244043f2408b89b205244b784cb12da0b444b44021918e0134465808b0fde3c4c01080c5119901361118091116e02cc01088cd118e0a6405288b5067623244638021119a230c026808f22f503168e488b2816700844668613039e178428788b28123008457980da811f0d0c7fe408b8166008446686831186190c8069055065a05b445786810bb2085c04588b90806074c7a788c703b61434462408b91863edc1a18681056e172c01088cd0116231409491c3117a196c7b088391191022e15b8021119a3e7c04588c880bb064c047402180ba0084465833502da0314457405d80ba22bc46388c9012222cc01088cb00ba22bc2e888c70532232458b87f70f424c1c46286650ff21d4c07e90af03b5017601088cb00ba031615b8339265622cc46181db118e4a14464405d916a03140ed805d0042232c33381e480bb232433f819300ba06bc45f80211196140c45d847103c5017645f85fb0042232c33f82bb0572107c02e81b4818b22d401088cb119208bc45940b3883e22fa010c8c7004203142eb88af118602cc33288c91166231431f927e816700840598899117500864608b13004103167b680b31175008646488af0042024606b88b48043008446483070326073c9738f3d03b622cc07188c48043024445f8021119222fc0ed829708e222f400084cf0a263a6c58982a6812322fc33c88c90c5611a485788b3027a22d432b82b108e222f42678091118502ce06280b31195031634a805108f62324459801d118a038c09e8fa7082502ce28188be80330064087404b8032012a032c01907a1017e00c888480bb006443b405b8a9e386a02cc97f06022442023c1bf130a140c5a04045899e3a6a021c1c705c100de198863d052e044200dc6990f8e00da00cc81700360d0c4188835060200640ed80e3105a27740214019902e20d4180883100360d0c00c8043907e2054415401b8036287c405401b8086011408381692029006602380430bf62fb400d80190086011402c815d00ca202a02cc05b00b2010c022805d00be22b40ce40998bc61bea041d155092e0fa425f404d83b6230c4638b351191007635890568013026400e8007135a0024026804f8cae23944c589330c26267c33c82b12006092c2ad863f0e7e14e44be404d809a0cec00340098012001c2fc8fc522423a22026c0090b42001a004c007009a020c19680090d6202ca004c099003a013404189ad06020a9c027800901a206a41b880c5065e2392062c9ad15de2bdc26780c51cd2049474d40d18132007402689ad06020024068837101ba1efc49940dd942e289455e8a4e81a30264003801d009a0a9c0278009135a0c040688901024a2a4a068c97d1202000c267834d1d01013602793330cca0132041c01d01a2020c0d483711265020e00e80991316020c4a440d181320d14004801d135a03bc18092c6809f002400e80990cfe3dbc9918667135a21a406880071ede00744349231068617e499f9323001202645308af5144a2b5c57382090cf20fec2e9824b0e4e013c49840d186021efc50b8a39157a293c02781be8013007404c80d120ae454c004820501070fec33c808281a3001c148801d0d6203441b9935e81a3002452584fd0409032614988e48107269c0ed88e503f2020a00ec007003a3dbc9919231068617e499f808d0132076c06491cd1f3a07240db8595049621a446c40cf852e076a064c0c903b502e63588002807b236c4bf92b912510076003803d20ae1ac40008041003900f601e804d81820dcc9af8f0d180500f6003808d007a1ac4000809901720074026834d03b502e60ed83710686026406880dd135100f600080070d0602642fc86ad01660d0c1b8832d007a00748d381ff041a033c05c40c983fe0324068c1ff2572038c47140c9841a02e6100898c811b001c2fc885b0baa19fc201808d0365026648d80b901323dbc064801c8173001c35880030172242c27e89128173001c2ea85f90cfe100c0d9885b1626023682f808c80670cc44844015956a29cc9248b4a80172cfc0198ab4800f001c05c800b264626b448d89af126600cc4be400b800e26bc05c80071266001c005891b045e26b2005c901000f001c00585c501a219ec1b980c122ae005461083be800f17e4068800b026e0a5c00340ab880603a200ad23d0c9e06a42fc891d002a2462003c3310b8a19ec2f2820d068e039c34286090c1a070400380ab1afa1d02073c20d0bca19ec3fb87ef0e563ca41388617015635f2051c1e71365002e00580a30132415c8a989b301ce042407d40a393661aec005810901a219ec2fc90ff014603ec1b981a9002a2df45ad8acd16d646ec23782b121f904262e189a281f7028c87f891f060227d408b40a38c7e268a005c6950bf21fc499191810146154c27084df09b2002c09c8ab901eb29dc0718b4e81cf2b245468b7701ce2dd2074c5d903650346068853f084d037633082970e7607347bb859701b9039e39d877d0ebd034605c80d10b8a))) (q (q (ReplayFast.packedGroup 6 0x1df49724065a64603f403289b301e6263a032c08f077d00de01b8065135614144c440658cca17cc0d490af05520d0c0ed8021015e0fe42f1829720de1f1c392876904da412c21d403787f2103c0718037026e17ec03286652636036c010803d0a6a035439b87810f2a1fdc074808b06620202045c9b301ba247a040c5cf131901964d489ab1842246201bc5e300ca26a401b89aa80cb06a41a18297041a19ec1fc85e30b8e184404e87c90e823c642ad81630c2d010634a8174807f009c2079012804f006c03b8683007e010401380650152020431f850706ce1f2c3cf80c30c92009c00d868300ee00fc0208065015202041b387cb0f3e1e6c2f183f90b8e226c045824b08e20d8c3078657039e23441058210811700fc0208077004e1a0c00d8065015202042cc80fa810301944c3868309fa02a2032c6b12486022c95f86b12486014c4938081018242fa013c041007e009c358898d248614044b74041807e006c03b8041136a01944b7889b016101964d0855b136a19dc1fc85e30b8e0eac052841d012600e403288e71006175c3d087a50c06081c98a40b18072239a052c0a50ecd010601f801b00ee02c402085e3016a1924032880324b2022a05ac0b5032609cc01c834b22fe2382020c07924860102058c01b007e1a0c05484610a0e178c4b98969016217b201fc03f0c92035c4b785011319035e01f86490036022c060c64910c24afc3e5879f0f8a243a045c9690a02261a040c67b07f2178c2e392bf0422082c46c4041934a4afc4b9403f803601dc02680810bc600fc08e8683008202a201fc08b0d721a2c2eb89a511d62c8c14c83a9007d022e34a803900ca1ae440192590115020602680278d06009c054404d8036178c03b804d010201e434585d71342239c2ad80c1067624d2060c4bd0e82087a040c5e30b8e0302026c01b0bc601dc2e3804d010203068b3806481171a2c2eb88e081030fe42f185c700f21a2c2eb808111c221843e5879f0f8a2342040c67b2572082c045404d803602d403c868b0bae0cec49c88d3009a020205ac03900ca200c3d08861125e02d4470408b8422245a01fc40f0e224a7474c402f91ba00e44c8401b92ba00bc4b0801b16762c4c4af402f9676257c01f808b00ee00bc46b84990f961e7c48687c512ad00fe59d895f0182249448681df257200fc46b402f9676257c2f08961005e19942f280d7030e01e406040d7921a2cec4af85e112c224940ef92b911ae00fc060c95509fa254a05dc51312a50296789806480ef01dc2298b3a80ef114c4ae845312be114420787c300ee01e44b081ab11ae0a6404092e701ce1efc486407788a6257c589801b8036235a032c0c1239200e446880d7121201940ed80a51626247a032c5e12392035c484834b1ef601dc05d810f121a0194086410fa392035c484834b021d035e01c91c911a2044c0ed80d7121a4164010836d1f6d035e8e4803911a2178406b80bb06863eda06bc11303b6472406b85e100ca0442089c19f2689044601092a11225043e7b88912818303048e4814123c62472060c0c10bc2043601092a1021903068e485e1021a3f2448891c9021a1ed40cf9345233e076c4868065018211dc48c8659088d04368e4891282130d4448e40d792224d9c48940398b920a6401c87c71e26472400d891c8153000c4cd401b8b920a64328801b035a0d441aa81db1372247c48485c9053219440d683430e5d01e635880a91362035c4758299256a01e435893171369035e10d89b480f326d44d88abb060e3f4c0e788eb238e1c6c19d87550baa04341a189a5129e206406b81bd04620ccc16f820f0226481c1018c62807b25f401e8079021100f64be8911162600f2084c97f020f260c4c081090fea1e7c08341098b8a2c5c19683311252073c995897912224a140ed410792221f144bc40fd81fa4b9c4c040fd81fa236c14c85c912fe215431e87f70f424c1c4bd81071306199498d80211222016497d4107866a0b5448840fd992e260c03c89790b863edc1a18339056e1a544bf8221047103ee27e897481df1d2c04a40e98a561202068c12f2116428c8aa405392da2c4c4b480d100a625ca06bc2990b8608cc0de82df05fa0e443a887a125ba1812029c05312ce1ac43e9837103d9014e02980d681a3259406880e901dd03462e1896501de194406880390f9603ae19d82b70cd90346077863f052203440f9829901d614c429689bd1ed628c2077c5c30ab628ec06883fb067603bc29889ed146e29d44f58ab71e3903be1fd82990bc2170c2ad867901de29d41048f1b216903be2e1928f06862adc0d640eb8236170c2ad85e126d24b3c3c887e710060f9c0a187af0f42223c26a85670bfe00e400f878b08be08a4429922681d3145c2e185e1082e4b3c40187a10a9617fa073c92d009a17c46c540dd869e04640c48619031501368a9804d01c5013e24f84cf034e38e48458d5c809b24d406e804d0caa249c0c9892f099a1a2c34785d7065a24cc10a88d2809b490c19f832d126a2424180804d125e013c469834f0f8a0a6452640e38be224da06ecfa91251036e991847109b2199c041c7cf0105020614c808080b7016c77240d7927a2c4c46c896f0baa471c49392b9121d034649e8af3030903161b88fb68037178400d40b3943a055451d40a5866208da04ac3490459) (ReplayFast.packedGroup 6 0x17ec96a828a8147008402bc2a700ad013601781a9005e001402180470099015e03b82a4809b3edc02685b50d5e199c7c485bd16b2015c0528020809b3edc1538f5d059a008403b8e631cd205f46f74047805e3edc10e85fb2559010e0178fb70352010c10e85fb02be010c7d791330bf60874358802f000a0adc7db8553172e00045ce912d008e1d8c0c78bcf050d011e1678047085a05144a44043805e0adc0c980430346013403ec1d10966154a026c02f0086068c00281a902b23edc0268891054e04ac038806f0b1a076c03b826a809b00bc02181a3000a056415b8fb70d6204ac8eb81470ec60b92021c6b1000e00142a9815b018e00bc7db912d21d2010c99f84d90097454480940438aa6000415381db00ee2a4c48d4005856e00bc7db86b1218e0cac84e82a70b5e010c00381a1225a001400c90e900ee16940464043805e0adc19590c7004201f483392310aa6422c03d402f86e21a8c35280a300420c8418b837106de19fc017902f21d2010c2a9402f86e2013401791190aa500be18b837106de19fc052884f005e064c081804a809b0c8433f804c809748b402540a5854e01dc37e40a386de1ac434a81db014605fc0ba80510c7a243c1808fab23722362051c37108f6154c00ec0210d62132c00e800112fa26b448d89af131618f4856878310ad00be1b790e91ce20ce48dc911d005d007e00f88d8811b250400d898a8117146c05d408586fe383a03fc0a706a20502036c1db034a0d344904067a2e640ea02fd0a32105016e035818c80af40bc7fb806d18a900be56f86a700ce1aec15b8681005e213c026c1c70aa500be56f8067005e085c1b88105056e0ca45ac86e1229243b405b83b507d500be962906c804f016c2a185451c2d007e472807f000600bc46b85e308ae238400f83a91646239a00fc8d70006007c045804d11d2009c473404d8006007c4758649222a0474473903f0b32236a017c07f01162384017804d11d100be00f88eb001200842fc840300fe000c02b867f011619242ea91150366047447381a7005e234c0b081531b6900be02f81d3092a076c1d4802e80ff007c4758075810a11ec03a4057803e23ac045807f0006015c470407f8a321454010808d11ad015e00f88eb011601fc46b852f0a4e008446d932300ae076c47488d1250a239a03fc01f11d6022c23d8009004214ac46d8075803a154a00fc08b003e14c429685290042235c46d929f214e01fc0ed401f91ca007c47480750bc22384473865126d21e44967857d0752132c1968a67107101fe468877511c5007e470801f0c7e239a00fc8e50146008c47086490d061784407840f08f6239c9b48791259e1f9c40183a902861e8481f85ff0c02007c03f80e1244e02fa051c8e109964b3c473408b9316263405089910116263c2ea91d30172024c4ba8655099e261c2cc882912a60ea47e140938baa3db488a811d04960b24514408b9316263446e808b01260a64567408b9316263431e80a1132223742f285df0bc6076c4c489530cca002401090af0116244a050c98b00722372049c32d066a44544c7408b8da224aa044c0090041009e46b8457004d020e27e8002809b13fc001402f852e4212009ca8b06762ccc58980890026091446a40139516064c34585ad01062c4c0408089009a3ecc19d808b0042058400981d5004200bc0fa81530072234a045c089049e020a044cb13032602040418a8b067619f4499898b011200b41208fa91236059c0b080d1232600f2044c98b16662524280896c8107025c0014081854e00d403bc1db019e032201dc52f0075019e340810080cb176433f915719a6001c0dc4047829a055a01fc1a7000500c62ab80028053199c7d840258f7e26b2001c0a90006265c2e2803f125a009401481db0062001c4aa80cb130900c601f80310042019401481db007e24b41888fdd0ff202840544029815201dc01487ef014100a6012806726460194333867f000602a47948029008d01de01f8031806202a2033c0a912ee00fc069892c80cb00fc5024025804a00fe48a800313321aec032803f11bd019618080a90c7a265c01c927f231226740338994807f00fc0ed8999122a0c044cb8fb706860dbc4c98815133900fe4cc8915132e02a49428992804f009c2f1863d0f1a17142ff87cb0f3e46ec46840278bc618f42e28027257a17fa013c5e30c7a17142ff87cb0f921f1c35f8769004e18ea019c79f0f36064c1b186370cd9009e196879f0c7a46ec19881cf00663edc995837103b6423c010401b8036009c01b8065007e14144dc898c80cb26dc4c789b30ca2467c40187a110c2268a01fc037136a18f400d85c7257a4b9201bc40f006e009c0d84037807e11ec013801b00ee00dc03289b30ca602041de83c3130200740eb406580ca05a403b801b004e00fc01b847b081e022c044897f0cce0074238808281130fe429a865f07860222045c6950b8e194c04092e5077a0f0c3e5879f01be132c0eb810680cb008403b801b004e00fc01b856b0a7e11ec03281db0146171c2ae906f0f8e179c3b487c90f961e7c7bb829700421a541fc85e30cea218c78c808b0ca618f40c087a70ade14148cc80df078209a40a1843d09aa14ec38a8784811724d406288e680cb01dc00d8027007e00dc1fc840f26364c8c3278065007a0f0c040c5c70302)) (q (ReplayFast.packedGroup 6 0x38bc48d8457121900965898f0c803f23c449a400d801a00140138002802f0014041400d800a000c00b84fd1626003427d801a801b001400686950006005c27e803912921754284832d0cb6147434d87ff0e7a009401785a30072007c4994025801a1a540028003002e201436084fd007225242ea8509065a196c28e869b0ffe1cf48e581510e3624cc105801f9fa2246a00dc01f11a9005e0068b13014100360068991131a2c4c46e80050006005c0ed829300360dc4012401b800a000c010800b0a3e006a00bc36f002d009649587bf1225005e1b9892b12261934010400d801a054400b80250e360dda012c00d002e26d40a8802501da07d2012c36d1561005e00280030a26127c33e802d00661a8c01283730042002c0a98193121204bc00b4025800a000c24f8b13054e01dc0158025000200d2012c8e5004a246a01ac00500c6000a015c49f126600ac49a4033805a00140018b1301020dcc0108153121204640278934805b001400185130065006e589801a80570004022400d805a00140018513006a00ac1b980050006144c01a849f1626076c1ba8169001200ec26782a700ee3a6c6e18bdf024a047c0cc844d03b20034030403b923a24d406c895c806b0014019cb1306e20dbc005801b854e006a016c005000613ec27e894f12e644540168939005f0c5c38d402d800a000c27e894f09f625cc88a832d162623ac237851320e6082c3a08f29093a1e843a5859b13624adc2a78fca805700140b0800b1b6900a67768e3d070e00d2011c4fb00050046105832f0cf6178c22b82991f9617243e487d10e7a1c7c9a6875320e60c3411a83f907fa10041ca82b5056600443a4401d8c8e3fe404a401b80ee37ea00cc11502663802002c01300f200144d68b130161005600d894a800b2c4c00a800511c9005600c8005002a2c4c1a591e311c2008c400865100660d2c8f188e10046194441c82af08fe02ca00ac019227a006400288e100460054014801d143500a618083511029007659a865101d628dc40091c91415005600c800511c2008c32881931f7600548f1917b1006200402e823d0f5e03ac9718a2280331a248e38b13000a00aa00ac3570449001600c833b003200e411380050326471c38d87551f76169c2d68015133e00740148a3703320a9c016844b01fd00b6113813b0c7e1d541a191c70b820adc86280490456200c87681bd05a61ebc0e58569017a0592014c755133e0d0c8e385c1056e19440568839218900763a6866905e220ba00ac01500321d541a191c70b820adc01c8651003a0c0456588391f3d007600c8755068600e487289a6802b00643aa8343238e170401c865116f63e7c00a8800803300e4002802c802b03ac4cf400f9f2a2292005c03f0041001e35986bb000b1ac40028007135e26b4610891a800f01d40034005800a1ac40078015001624d449b813111a60a6412189310cca4c6c00c81da8017001449a80070d6200140078015001600740178193005100be2e2863d02620d0431d87f5005e07dc4ed891725f62382017c79f0f8a2a6c32a8032802b26b457d8a9f144a18f497c8854801f001c00286b1001e24cc484801d126a0c0432b89370c7a1714497928500ce076c1d480552635003e0028935000a24240028933004200144958007003a064c0148005007a001c00e8193001619fc01480d1000a1ac408c802f0a0a14ac0398065124a24bc04787c512621f742f986650e621de406e400b800a362a003c69500a200144938041000e1a5402886b10cfe002c48d89d11572171431e83310d0a09343f78a571e5217ec4b28331069200ec0a98fcd155241cc2828207143a02ac49e400b80821a543588c2102fd001e02080430d62001c34a8051000a003c991800b15d62b9c56d8931011e2b82005c00f2646010c35880070d2a0144005817f18422aa4559808f155d002e0058182801f010c34a8051000a1ac4023800f002a060a007c04b15662ae40078a568097308407a404795ce2a640fe81da80871a54358800500a206a41b9804702fe010c4934047935a2ba409c80e514e9010e6108ab501ca295a017c52b02c23512014c05f0051007626c80008033171414b8855013a1fda007c29701210016002802f0d62003c00c8fb7056e00744e1912d0086199c085804b267d010e0028553000205ca00ec1a905fa065400e927d23ae01c403785870b1a026c133804c803b064c03e40198d6200bc00780051f6a001c0d091171f6e0adc153832b00b616bc2da801920f601640468527152d003e017800f003a01ec010401d805e003c03492310086021c023902f0aa648bc23d801c808f0adc00282fd008e0292021c5f90352010c10e805680d300bc0d480691fee3f8c7e3821d0bf60a1c035812280d300bc0d48069043a17ec02bc28f00ae48b45624069801e00bc021cfb70145003e01780a71e4a010c7c4806f00d23f1c89982ab1f6e008403b800e814f00bc982802f0cfe16d4357861d019a154a02dc95d0602243202bc5fb0ff5013603b826b03d1010e9188f88801f003c021819102fa32ba021cccd02f237ea002c043004200bc0d4804d0086001415b8057010e016c052c89d05c5016e7db92d521d240bc10e85fb050e48b402d81dc80af01340218005056e00bc02b90290269015e7db8bb3014a3edc02b40a5843a) (q (ReplayFast.packedGroup 4 0xc0008013000a000c589824b055e184c0e7832f003a024c0108009264600dc00a80f11215004e01e89750676445427e893e80231a5400286b90025003600280230019003e1a38010801b2634006908c80170cbc28c800a801b11ec002800e8017091c0774001802e00341a180190052002c00b8001004a0032005c01700020064006800500062c4c4d6898d11ce11bc2e48299001600244ae809907fe1f247cc84f902a21c6c00f400b800a002c6fd4017800a000c24f8b1301ee022c28f80888003001400184cf0032003424f80270baa1a2435c802b0b0a00b4000898b002e2522016ce9d06fe3b62015c0050d721a241ad8b130cfa199410981c70055009e013802d237e0032016c027000a000c267800d093e2c4c89d833b005a00cc004802f000a000c21c834504f500be5898009093e0034002833b005a064c00184cf005e03e4274843923ae0b3c1808d7a806700140058e36805f11cc315849f001a00b40028003099e2c4c00483db263600640068b1303b601dc1a38e8f12620f0c492402d800224cc1a2891a805739dc1c38084804f009c0064019801a0064013c34300da1cbc03f4025821226d200cc49f162600142c3802509da0a9c006834300064b54973801f099e0064004802102c204b404f4019800a000c00c83850602) (ReplayFast.packedGroup 2 0x404b80308003001c00280030012000458984fb09fa006a004cad100032c4c006801300a6249c008897312ca00044b18005000625b4410881d00160084004932312a2003c0ed40138022004c49080150baa471c16b8938802b004c0088991000a30940014013800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30348 : (runProg 6 (evenMask 217) (s30348,get4 s30348 0) p30348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h52 h64 h78 h80 h90 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),Z5037,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),Z6494,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7438 u80 80) u104 104),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4498 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R Z5287 u109 109),Z1169,Z1169⟩,⟨(R u46 Z2147 46),(R (R Z6873 u64 64) u104 104),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7655,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1401 32),Z5658,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 Z2353 46),(R Z7075 u80 80),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3460,(R (R Z7831 u64 64) u111 111),Z3460,Z3460⟩⟩,⟨⟨Z717,(R (R Z4874 u14 14) u78 78),Z717,Z717⟩,⟨(R u32 Z1609 32),(R Z5864 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2661,(R Z7247 u64 64),Z2661,Z2661⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4011 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5101 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z6685 u64 64),Z1969,Z1969⟩,⟨(R u121 Z2932 121),(R (R Z7462 u80 80) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4662 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1209,(R (R Z5428 u91 91) u124 124),Z1209,Z1209⟩,⟨Z2193,(R Z6916 u64 64),Z2193,Z2193⟩,⟨Z3242,(R (R Z7685 u52 52) u111 111),Z3242,Z3242⟩⟩,⟨⟨Z518,(R (R (R Z4812 u14 14) u78 78) u91 91),Z518,Z518⟩,⟨Z1485,(R Z5713 u120 120),Z1485,Z1485⟩,⟨Z2409,(R Z7127 u64 64),Z2409,Z2409⟩,Z3531⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4080,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z5161 u120 120),Z1110,Z1110⟩,⟨Z2016,Z6767,Z2016,Z2016⟩,⟨(R u57 Z2949 57),Z7502,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z327,(R (R Z4744 u14 14) u78 78),Z327,Z327⟩,⟨(R u90 Z1315 90),(R (R Z5481 u91 91) u109 109),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2237 u111 111),Z6964,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3337,Z7713,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5761 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2455 46),(R Z7182 u104 104),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3594⟩,⟨⟨Z891,Z4919,Z891,Z891⟩,⟨Z1771,(R Z6234 u80 80),Z1771,Z1771⟩,⟨Z2753,(R Z7337 u104 104),Z2753,Z2753⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4330 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R Z5231 u120 120),Z1128,Z1128⟩,⟨Z2047,(R Z6826 u111 111),Z2047,Z2047⟩,⟨(R u57 Z3014 57),Z7633,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1337 90),Z5542,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2275,(R Z7021 u64 64),Z2275,Z2275⟩,⟨Z3385,(R Z7770 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4858 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1568,(R Z5821 u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7219,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨(R Z969 u91 91),Z4995,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z6348 u64 64) u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2808 53),(R (R Z7397 u52 52) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3973 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R Z5053 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R Z6532 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2916 57),(R (R Z7443 u64 64) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4554,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R Z5291 u109 109),Z1178,Z1178⟩,⟨(R u46 Z2154 46),(R Z6886 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3199,(R Z7661 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z4799 u14 14) u78 78) u91 91),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1450,(R Z5664 u109 109),Z1450,Z1450⟩,⟨(R u46 Z2360 46),Z7087,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3472,(R (R (R Z7841 u64 64) u104 104) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z721,(R (R (R Z4878 u14 14) u78 78) u109 109),Z721,Z721⟩,⟨(R u32 Z1617 32),(R Z6028 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2715 u114 114) u120 120),Z7252,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5130 u109 109),Z1077,Z1077⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6710 u52 52) u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2936 121),(R (R Z7468 u80 80) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4714 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5454 u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2207,(R Z6929 u111 111),Z2207,Z2207⟩,⟨Z3259,(R Z7691 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z541,(R (R Z4817 u14 14) u78 78),Z541,Z541⟩,⟨Z1498,Z5723,Z1498,Z1498⟩,⟨Z2413,(R Z7143 u52 52),Z2413,Z2413⟩,Z3539⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7297 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4104,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z5171 u109 109),Z1116,Z1116⟩,⟨(R Z2026 u104 104),(R Z6786 u80 80),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2978 121),(R Z7528 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z332,(R (R (R Z4748 u14 14) u78 78) u124 124),Z332,Z332⟩,⟨(R u90 Z1320 90),(R Z5492 u91 91),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2241 u111 111),Z6973,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3352,(R (R Z7721 u52 52) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1556 32),Z5772,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2463,(R Z7187 u64 64),Z2463,Z2463⟩,Z3613⟩,⟨⟨Z917,(R Z4934 u124 124),Z917,Z917⟩,⟨Z1790,(R Z6292 u64 64),Z1790,Z1790⟩,⟨(R u53 Z2757 53),Z7343,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4362 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1141,Z5256,Z1141,Z1141⟩,⟨Z2083,Z6830,Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R Z7640 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),(R (R Z4766 u14 14) u78 78),(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1342,(R Z5548 u124 124),Z1342,Z1342⟩,⟨(R Z2291 u124 124),(R (R Z7035 u64 64) u111 111),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3413,(R Z7788 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z705,(R (R (R Z4862 u14 14) u78 78) u114 114),Z705,Z705⟩,⟨Z1572,(R (R Z5828 u109 109) u120 120),Z1572,Z1572⟩,⟨Z2585,Z7228,Z2585,Z2585⟩,Z3680⟩,⟨⟨(R u4 Z978 4),Z5011,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6422,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R (R Z7420 u80 80) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3982 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),Z5063,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,(R Z6600 u64 64),Z1928,Z1928⟩,⟨(R u57 Z2920 57),(R (R Z7450 u80 80) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R Z4574 u120 120),Z225,Z225⟩,⟨Z1182,(R Z5304 u124 124),Z1182,Z1182⟩,⟨Z2177,(R Z6902 u80 80),Z2177,Z2177⟩,⟨(R Z3208 u110 110),(R Z7672 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1471,Z5678,Z1471,Z1471⟩,⟨(R u46 (R Z2374 u14 14) 46),Z7109,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3493⟩,⟨⟨Z725,(R (R (R Z4882 u14 14) u78 78) u109 109),Z725,Z725⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6042 u80 80),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2721 53),Z7260,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z5138,Z1093,Z1093⟩,⟨Z1982,(R Z6733 u80 80),Z1982,Z1982⟩,⟨(R u121 Z2941 121),(R (R (R Z7476 u80 80) u104 104) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z302,(R (R Z4734 u14 14) u78 78),Z302,Z302⟩,⟨(R u57 Z1248 57),(R (R Z5465 u91 91) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R Z6935 u80 80),Z2217,Z2217⟩,⟨Z3293,(R Z7699 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4821 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1504 32),(R Z5734 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2417,(R (R Z7161 u52 52) u104 104),Z2417,Z2417⟩,Z3572⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R Z6174 u80 80),Z1749,Z1749⟩,⟨(R u117 Z2742 117),(R (R Z7301 u80 80) u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4134,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1120,(R Z5188 u120 120),Z1120,Z1120⟩,⟨Z2032,Z6798,Z2032,Z2032⟩,⟨(R u57 Z3000 57),(R Z7582 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1327 90),(R (R Z5506 u91 91) u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2254,(R Z6981 u64 64),Z2254,Z2254⟩,⟨Z3372,(R (R Z7731 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z4849 u14 14) u78 78),Z599,Z599⟩,⟨(R u32 Z1560 32),(R Z5784 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2472,(R Z7193 u80 80),Z2472,Z2472⟩,Z3617⟩,⟨⟨Z940,(R Z4956 u91 91),Z940,Z940⟩,⟨Z1808,(R Z6306 u80 80),Z1808,Z1808⟩,⟨(R u53 Z2762 53),(R Z7367 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4398 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5266,Z1153,Z1153⟩,⟨(R u121 Z2112 121),(R Z6838 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3077 u52 52) u64 64),Z7644,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4772 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5557,Z1352,Z1352⟩,⟨(R u46 Z2296 46),Z7042,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3420,(R Z7801 u52 52),Z3420,Z3420⟩⟩,⟨⟨Z709,(R (R Z4866 u14 14) u78 78),Z709,Z709⟩,⟨Z1595,(R (R Z5835 u109 109) u124 124),Z1595,Z1595⟩,⟨Z2639,(R Z7235 u111 111),Z2639,Z2639⟩,Z3688⟩,⟨⟨(R u68 Z999 68),Z5022,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6454,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z7424 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3994 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5071,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1939 46),(R (R Z6662 u104 104) u111 111),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2928 57),(R Z7456 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z251,(R Z4610 u124 124),Z251,Z251⟩,⟨(R u32 Z1197 32),(R Z5421 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2185 u110 110),Z6908,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3233 u64 64),(R (R Z7677 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z4808 u14 14) u78 78) u91 91),Z512,Z512⟩,⟨Z1478,(R Z5686 u109 109),Z1478,Z1478⟩,⟨Z2405,(R Z7117 u64 64),Z2405,Z2405⟩,Z3503⟩,⟨⟨Z745,(R (R (R Z4886 u14 14) u78 78) u124 124),Z745,Z745⟩,⟨Z1659,(R Z6078 u104 104),Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R (R Z7280 u104 104) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4042 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,(R Z5153 u120 120),Z1104,Z1104⟩,⟨Z1998,Z6751,Z1998,Z1998⟩,⟨(R u121 Z2945 121),(R (R Z7482 u64 64) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z316,(R (R Z4740 u14 14) u78 78),Z316,Z316⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5471 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2225,(R (R Z6943 u80 80) u111 111),Z2225,Z2225⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7706 u104 104),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4825 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u90 Z1531 90),Z5745,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2421,(R (R Z7172 u52 52) u64 64),Z2421,Z2421⟩,Z3579⟩,⟨⟨(R u65 Z854 65),Z4904,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),Z6206,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2748 117),(R (R Z7306 u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4178 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R (R Z5214 u91 91) u109 109),Z1124,Z1124⟩,⟨Z2040,Z6820,Z2040,Z2040⟩,⟨(R u57 Z3010 57),(R Z7617 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4758 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1331 90),Z5530,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2269,(R Z6998 u111 111),Z2269,Z2269⟩,⟨Z3378,(R Z7761 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z637,(R (R Z4854 u14 14) u78 78),Z637,Z637⟩,⟨Z1564,(R Z5805 u114 114),Z1564,Z1564⟩,⟨Z2507,(R (R Z7199 u80 80) u111 111),Z2507,Z2507⟩,Z3635⟩,⟨⟨(R Z964 u91 91),Z4972,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,(R Z6330 u80 80),Z1816,Z1816⟩,⟨(R u117 Z2789 117),(R (R Z7386 u52 52) u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4418,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R Z5277 u109 109),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R Z6855 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7649 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,(R (R Z5574 u114 114) u124 124),Z1364,Z1364⟩,⟨Z2321,Z7056,Z2321,Z2321⟩,⟨Z3427,(R Z7810 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z713,(R (R (R Z4870 u14 14) u78 78) u114 114),Z713,Z713⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5848 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2649,(R Z7242 u104 104),Z2649,Z2649⟩,Z3692⟩,⟨⟨(R u68 Z1008 68),(R (R Z5032 u109 109) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z6466,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),(R Z7429 u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),Z5041,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z6510 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2883 u64 64),(R Z7439 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4502 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R (R Z5288 u109 109) u120 120),Z1172,Z1172⟩,⟨(R u46 Z2149 46),(R (R Z6882 u64 64) u111 111),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3158,(R Z7657 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1412 32),(R Z5659 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 Z2354 46),(R (R Z7076 u80 80) u104 104),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3469,(R (R Z7832 u52 52) u64 64),Z3469,Z3469⟩⟩,⟨⟨Z718,(R (R Z4875 u14 14) u78 78),Z718,Z718⟩,⟨(R u32 Z1611 32),(R Z5970 u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2665,Z7249,Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z5105,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6702 u52 52) u111 111),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2933 121),(R (R Z7465 u80 80) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4678 u114 114) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1211,(R Z5444 u91 91),Z1211,Z1211⟩,⟨Z2194,(R Z6917 u80 80),Z2194,Z2194⟩,⟨Z3244,(R (R Z7686 u64 64) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z526,(R (R Z4814 u14 14) u78 78),Z526,Z526⟩,⟨Z1495,Z5715,Z1495,Z1495⟩,⟨Z2410,(R Z7131 u104 104),Z2410,Z2410⟩,Z3534⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R (R Z4892 u14 14) u78 78) u114 114),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R (R Z7292 u52 52) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4082,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z5165 u109 109),Z1113,Z1113⟩,⟨Z2022,(R Z6781 u80 80),Z2022,Z2022⟩,⟨(R u57 Z2951 57),(R Z7509 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z328,(R (R (R Z4745 u14 14) u78 78) u114 114),Z328,Z328⟩,⟨(R u90 Z1316 90),(R (R Z5483 u91 91) u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2238 u111 111),(R Z6969 u52 52),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3339,(R Z7716 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4842 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R (R Z5764 u109 109) u120 120),Z1553,Z1553⟩,⟨(R u46 Z2456 46),Z7183,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3595⟩,⟨⟨(R u90 Z895 90),Z4925,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1782,(R Z6270 u104 104),Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R Z7340 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4346 u91 91) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,Z5233,Z1129,Z1129⟩,⟨Z2050,(R Z6827 u52 52),Z2050,Z2050⟩,⟨(R u57 Z3015 57),Z7634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4763 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1338 90),(R Z5543 u109 109),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2279,(R (R Z7025 u52 52) u104 104),Z2279,Z2279⟩,⟨Z3386,(R Z7782 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4859 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1569,(R Z5822 u109 109),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7220,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩,⟨⟨Z970,(R Z5004 u109 109),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6374,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2809 53),(R (R Z7409 u52 52) u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3976 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),(R Z5058 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z6546 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2917 57),(R Z7446 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4558 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,(R Z5294 u120 120),Z1179,Z1179⟩,⟨Z2164,Z6889,Z2164,Z2164⟩,⟨(R Z3205 u110 110),(R Z7665 u52 52),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4801 u14 14) u78 78) u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1453,Z5665,Z1453,Z1453⟩,⟨(R u46 Z2362 46),(R Z7093 u52 52),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3475,(R (R (R Z7842 u52 52) u64 64) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z722,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z722,Z722⟩,⟨(R u32 Z1618 32),Z6030,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7254 u111 111),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z5134 u120 120),Z1087,Z1087⟩,⟨(R Z1975 u110 110),(R Z6716 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),(R (R Z7471 u80 80) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z281,(R Z4722 u124 124),Z281,Z281⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5456 u91 91) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2210,(R Z6930 u52 52),Z2210,Z2210⟩,⟨(R Z3260 u111 111),(R Z7694 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,(R Z5725 u109 109),Z1499,Z1499⟩,⟨Z2414,(R Z7149 u111 111),Z2414,Z2414⟩,Z3540⟩,⟨⟨(R u32 Z778 32),(R (R Z4896 u14 14) u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1729,(R Z6146 u104 104),Z1729,Z1729⟩,⟨(R u117 Z2739 117),(R Z7298 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4110 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R Z5174 u120 120),Z1117,Z1117⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6787 u80 80) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7568,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z333,(R (R Z4749 u14 14) u78 78),Z333,Z333⟩,⟨(R u90 Z1322 90),(R (R Z5499 u91 91) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2242,(R Z6976 u104 104),Z2242,Z2242⟩,⟨Z3353,(R (R Z7722 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),(R (R Z5775 u114 114) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2465 46),(R Z7190 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3614⟩,⟨⟨Z926,Z4935,Z926,Z926⟩,⟨Z1802,(R Z6294 u80 80),Z1802,Z1802⟩,⟨(R u53 Z2758 53),(R Z7351 u52 52),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4366 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5260 u109 109),Z1146,Z1146⟩,⟨(R u57 Z2086 57),Z6831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7641 u52 52),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4767 u14 14) u78 78),Z387,Z387⟩,⟨Z1346,Z5549,Z1346,Z1346⟩,⟨(R Z2292 u124 124),(R (R Z7036 u52 52) u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3415,(R (R Z7794 u52 52) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z706,(R (R Z4863 u14 14) u78 78),Z706,Z706⟩,⟨Z1573,(R Z5830 u109 109),Z1573,Z1573⟩,⟨Z2613,Z7229,Z2613,Z2613⟩,Z3682⟩,⟨⟨(R u4 Z982 4),(R Z5017 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z6426 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),(R (R Z7421 u52 52) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3984 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R Z5065 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1933 46),(R Z6622 u52 52),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2921 57),(R (R Z7451 u52 52) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R Z4578 u124 124),Z228,Z228⟩,⟨(R u32 Z1184 32),Z5305,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2178,Z6905,Z2178,Z2178⟩,⟨(R Z3209 u110 110),(R Z7673 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u90 Z482 90),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1473,(R Z5680 u109 109),Z1473,Z1473⟩,⟨Z2402,(R Z7112 u104 104),Z2402,Z2402⟩,Z3495⟩,⟨⟨Z729,(R (R (R Z4883 u14 14) u78 78) u114 114),Z729,Z729⟩,⟨(R (R u32 Z1629 32) u64 64),Z6046,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z7262 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z5140 u109 109),Z1098,Z1098⟩,⟨Z1984,Z6734,Z1984,Z1984⟩,⟨(R u121 Z2942 121),(R (R (R Z7477 u52 52) u80 80) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z303,(R (R (R Z4736 u14 14) u78 78) u91 91),Z303,Z303⟩,⟨(R u57 Z1253 57),(R Z5468 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2219,(R Z6937 u80 80),Z2219,Z2219⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7702 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,Z5737,Z1509,Z1509⟩,⟨Z2418,(R (R Z7162 u64 64) u104 104),Z2418,Z2418⟩,Z3574⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z6185,Z1760,Z1760⟩,⟨(R u117 Z2744 117),(R Z7302 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4151,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1121,(R Z5190 u124 124),Z1121,Z1121⟩,⟨Z2033,(R Z6803 u111 111),Z2033,Z2033⟩,⟨(R u57 Z3001 57),(R Z7586 u52 52),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4754 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1328 90),Z5522,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2258,(R Z6989 u111 111),Z2258,Z2258⟩,⟨Z3373,(R (R Z7732 u52 52) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R (R Z4851 u14 14) u78 78) u109 109),Z615,Z615⟩,⟨(R u32 Z1561 32),(R Z5786 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R (R Z2502 u80 80) u104 104) u110 110) u111 111),(R Z7194 u80 80),(R (R (R (R Z2502 u80 80) u104 104) u110 110) u111 111),(R (R (R (R Z2502 u80 80) u104 104) u110 110) u111 111)⟩,Z3619⟩,⟨⟨Z941,(R (R Z4958 u91 91) u109 109),Z941,Z941⟩,⟨Z1813,(R Z6310 u80 80),Z1813,Z1813⟩,⟨(R u53 Z2763 53),(R Z7368 u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4406 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,(R Z5273 u120 120),Z1154,Z1154⟩,⟨(R u121 Z2117 121),Z6839,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3078 u52 52) u64 64),Z7645,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4773 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R Z5559 u109 109),Z1353,Z1353⟩,⟨(R u46 Z2297 46),Z7043,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3422,(R (R Z7805 u104 104) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z710,(R (R Z4867 u14 14) u78 78),Z710,Z710⟩,⟨Z1599,(R Z5837 u109 109),Z1599,Z1599⟩,⟨Z2645,(R Z7236 u52 52),Z2645,Z2645⟩,Z3689⟩,⟨⟨(R u68 Z1002 68),(R Z5025 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6456,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R Z7425 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4008 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z5088 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1942 46),(R (R Z6666 u52 52) u104 104),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2929 57),(R (R Z7458 u80 80) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4634 u109 109) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1200 32),(R Z5422 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2187 u110 110),Z6910,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7679 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z514,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z514,Z514⟩,⟨Z1479,Z5691,Z1479,Z1479⟩,⟨Z2406,Z7118,Z2406,Z2406⟩,Z3505⟩,⟨⟨Z748,(R (R Z4887 u14 14) u78 78),Z748,Z748⟩,⟨(R u1 Z1663 1),(R Z6094 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R (R Z7281 u52 52) u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4044 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R Z5154 u124 124),Z1105,Z1105⟩,⟨Z2000,Z6752,Z2000,Z2000⟩,⟨Z2946,(R (R (R Z7486 u52 52) u80 80) u111 111),Z2946,Z2946⟩⟩,⟨⟨Z317,(R (R Z4741 u14 14) u78 78),Z317,Z317⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5473 u91 91) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2230,(R (R Z6944 u52 52) u80 80),Z2230,Z2230⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7709 u111 111),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4838 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1533 90),(R Z5748 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2424,(R Z7173 u80 80),Z2424,Z2424⟩,Z3589⟩,⟨⟨Z859,(R Z4906 u91 91),Z859,Z859⟩,⟨(R Z1764 u114 114),(R Z6210 u104 104),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2749 117),Z7332,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4182,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z5220 u91 91),Z1125,Z1125⟩,⟨Z2042,Z6821,Z2042,Z2042⟩,⟨(R u57 Z3011 57),(R (R Z7622 u64 64) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4759 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1334 90),Z5532,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2270,(R Z6999 u52 52),Z2270,Z2270⟩,⟨Z3380,(R Z7762 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z639,(R (R (R Z4855 u14 14) u78 78) u120 120),Z639,Z639⟩,⟨Z1565,Z5809,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7200 u52 52) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3637⟩,⟨⟨Z966,(R Z4973 u114 114),Z966,Z966⟩,⟨Z1817,(R (R Z6338 u80 80) u111 111),Z1817,Z1817⟩,⟨(R (R Z2805 u114 114) u120 120),(R (R Z7387 u64 64) u104 104),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4478,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R Z5281 u120 120),Z1161,Z1161⟩,⟨Z2136,(R Z6861 u52 52),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7650 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4777 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1366,(R Z5582 u120 120),Z1366,Z1366⟩,⟨(R u46 Z2349 46),(R Z7066 u52 52),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3428,(R (R Z7817 u52 52) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z714,(R (R Z4871 u14 14) u78 78),Z714,Z714⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5853 u114 114) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,Z7243,Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u68 Z1010 68),(R Z5034 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z6470 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),(R (R Z7431 u80 80) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,Z5049,Z1018,Z1018⟩,⟨(R u117 Z1903 117),Z6514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7441 u80 80) u111 111),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4506,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,(R (R Z5289 u109 109) u124 124),Z1176,Z1176⟩,⟨Z2151,(R (R Z6883 u52 52) u64 64),Z2151,Z2151⟩,⟨(R Z3180 u64 64),(R Z7658 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4782 u14 14) u78 78),Z436,Z436⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5660 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u46 Z2356 46),(R (R Z7080 u52 52) u80 80),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3470,(R (R Z7834 u104 104) u111 111),Z3470,Z3470⟩⟩,⟨⟨Z719,(R (R (R Z4876 u14 14) u78 78) u109 109),Z719,Z719⟩,⟨(R u32 Z1612 32),(R Z6006 u104 104),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7250,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4021 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z5111 u120 120),Z1070,Z1070⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6705 u64 64) u111 111),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2934 121),(R (R Z7466 u52 52) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z277,(R (R Z4682 u114 114) u124 124),Z277,Z277⟩,⟨(R Z1229 u96 96),(R (R Z5446 u91 91) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,⟨Z3246,(R (R Z7687 u52 52) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z532,(R (R Z4815 u14 14) u78 78),Z532,Z532⟩,⟨Z1496,(R Z5717 u109 109),Z1496,Z1496⟩,⟨Z2411,(R Z7135 u52 52),Z2411,Z2411⟩,Z3536⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4893 u14 14) u78 78) u114 114),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1703 65),Z6122,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),(R Z7295 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4088,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5168 u109 109) u120 120),Z1114,Z1114⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6783 u80 80),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2952 57),(R Z7511 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z329,(R (R Z4746 u14 14) u78 78),Z329,Z329⟩,⟨(R u90 Z1317 90),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2239,Z6971,Z2239,Z2239⟩,⟨Z3341,(R Z7718 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1554 32),(R Z5766 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2458 46),(R Z7185 u111 111),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3596⟩,⟨⟨(R u90 Z901 90),Z4926,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1787,(R Z6282 u111 111),Z1787,Z1787⟩,⟨(R u53 Z2755 53),(R Z7341 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4354 u91 91) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,Z5248,Z1134,Z1134⟩,⟨Z2052,(R Z6828 u64 64),Z2052,Z2052⟩,⟨(R u121 Z3036 121),Z7635,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1339 90),(R Z5545 u114 114),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2281,(R (R Z7026 u64 64) u104 104),Z2281,Z2281⟩,⟨Z3390,(R (R Z7784 u104 104) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4860 u14 14) u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1570,(R (R (R Z5824 u109 109) u114 114) u120 120),Z1570,Z1570⟩,⟨(R Z2581 u52 52),(R Z7221 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3647⟩,⟨⟨(R u4 Z973 4),Z5005,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z6378 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),(R Z7412 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z5061,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u109 109),(R Z6562 u52 52),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2918 57),(R (R Z7447 u80 80) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4562,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1180,Z5296,Z1180,Z1180⟩,⟨Z2166,(R Z6899 u52 52),Z2166,Z2166⟩,⟨Z3206,(R Z7667 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R (R Z4802 u14 14) u78 78) u91 91),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1469,Z5670,Z1469,Z1469⟩,⟨(R u46 Z2365 46),Z7107,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3488,(R (R Z7847 u64 64) u111 111),Z3488,Z3488⟩⟩,⟨⟨Z723,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z723,Z723⟩,⟨(R u32 Z1620 32),Z6034,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7255 u52 52),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4032 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5136,Z1088,Z1088⟩,⟨(R (R Z1976 u104 104) u110 110),Z6719,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2938 121),(R (R Z7472 u52 52) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z290,(R Z4726 u124 124),Z290,Z290⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5462 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2212,(R Z6931 u64 64),Z2212,Z2212⟩,⟨(R Z3261 u111 111),(R Z7695 u52 52),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4819 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1500,(R (R Z5728 u109 109) u120 120),Z1500,Z1500⟩,⟨Z2415,(R Z7150 u52 52),Z2415,Z2415⟩,Z3543⟩,⟨⟨(R Z780 u14 14),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1734,(R Z6162 u52 52),Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R Z7299 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4112 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R Z5182 u114 114),Z1118,Z1118⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6791 u52 52) u80 80),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 (R u90 Z2982 90) 121),(R Z7576 u52 52),(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨Z334,(R (R Z4750 u14 14) u78 78),Z334,Z334⟩,⟨(R u90 Z1325 90),(R Z5501 u91 91),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2245,(R Z6979 u111 111),Z2245,Z2245⟩,⟨Z3355,(R Z7724 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4847 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1558 32),(R Z5779 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2467 46),(R Z7191 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3615⟩,⟨⟨Z935,(R Z4954 u91 91),Z935,Z935⟩,⟨Z1803,(R Z6298 u80 80),Z1803,Z1803⟩,⟨(R u53 Z2760 53),Z7354,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4374,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1150,Z5263,Z1150,Z1150⟩,⟨(R u57 Z2089 57),(R Z6833 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7642 u64 64),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R Z5551 u109 109),Z1347,Z1347⟩,⟨(R Z2293 u124 124),Z7037,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3417,(R (R Z7795 u64 64) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z707,(R (R (R Z4864 u14 14) u78 78) u120 120),Z707,Z707⟩,⟨Z1593,(R (R Z5833 u109 109) u120 120),Z1593,Z1593⟩,⟨(R Z2634 u52 52),Z7230,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3683⟩,⟨⟨(R u4 Z984 4),(R Z5018 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6442 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),(R (R Z7422 u64 64) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5066,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1935 46),(R Z6646 u52 52),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2922 57),(R (R Z7452 u64 64) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4582,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,(R Z5308 u120 120),Z1186,Z1186⟩,⟨(R Z2183 u110 110),Z6906,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3211,(R (R Z7675 u104 104) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4806 u14 14) u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1474,(R Z5682 u109 109),Z1474,Z1474⟩,⟨Z2403,(R Z7115 u111 111),Z2403,Z2403⟩,Z3498⟩,⟨⟨Z742,(R (R Z4884 u14 14) u78 78),Z742,Z742⟩,⟨(R (R u32 Z1630 32) u64 64),Z6058,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2723 53),(R Z7263 u52 52),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R Z5144 u120 120),Z1100,Z1100⟩,⟨Z1986,Z6740,Z1986,Z1986⟩,⟨(R u121 Z2943 121),(R (R (R Z7478 u64 64) u80 80) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z306,(R (R Z4737 u14 14) u78 78),Z306,Z306⟩,⟨(R u57 Z1254 57),(R (R Z5469 u91 91) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2223,(R Z6938 u80 80),Z2223,Z2223⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7703 u52 52),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1515 32),(R (R Z5739 u114 114) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2419,(R Z7165 u52 52),Z2419,Z2419⟩,Z3575⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u114 114),Z6194,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2745 117),(R (R Z7304 u80 80) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4166 u114 114),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1122,(R Z5191 u124 124),Z1122,Z1122⟩,⟨Z2036,Z6818,Z2036,Z2036⟩,⟨(R u57 Z3002 57),Z7589,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4756 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1329 90),(R Z5524 u109 109),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2264,(R Z6990 u52 52),Z2264,Z2264⟩,⟨Z3375,(R Z7735 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R Z4852 u14 14) u78 78),Z618,Z618⟩,⟨(R u32 Z1562 32),(R (R Z5792 u109 109) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R Z7196 u80 80) u104 104),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,Z3620⟩,⟨⟨Z950,(R Z4964 u91 91),Z950,Z950⟩,⟨Z1814,(R Z6322 u80 80),Z1814,Z1814⟩,⟨(R u117 Z2787 117),(R Z7369 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4410 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1157,(R Z5274 u124 124),Z1157,Z1157⟩,⟨(R u121 Z2119 121),(R Z6845 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7646 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4774 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5562 u109 109) u120 120),Z1358,Z1358⟩,⟨(R u46 Z2299 46),(R Z7051 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,(R (R Z7806 u52 52) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z711,(R (R (R Z4868 u14 14) u78 78) u109 109),Z711,Z711⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5841 u114 114),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2647,(R Z7237 u64 64),Z2647,Z2647⟩,Z3690⟩,⟨⟨(R u68 Z1004 68),Z5027,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z6457,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2844 117),(R Z7426 u80 80),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4009 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5092 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,(R (R Z6672 u64 64) u104 104),Z1947,Z1947⟩,⟨(R u121 Z2930 121),(R (R Z7459 u52 52) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z264,(R (R Z4636 u109 109) u120 120),Z264,Z264⟩,⟨(R u32 Z1202 32),(R (R Z5425 u91 91) u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2188 u110 110),(R Z6914 u111 111),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7680 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z515,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z515,Z515⟩,⟨Z1481,(R Z5696 u114 114),Z1481,Z1481⟩,⟨Z2407,Z7119,Z2407,Z2407⟩,Z3527⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4888 u14 14) u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R (R Z7282 u64 64) u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4046 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,Z5155,Z1107,Z1107⟩,⟨Z2001,Z6754,Z2001,Z2001⟩,⟨(R u57 Z2947 57),(R (R (R Z7487 u64 64) u80 80) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z322,(R (R Z4742 u14 14) u78 78),Z322,Z322⟩,⟨(R u121 Z1279 121),(R (R Z5477 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R (R Z6945 u64 64) u80 80),Z2235,Z2235⟩,⟨Z3317,(R Z7710 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4839 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,(R Z5750 u124 124),Z1535,Z1535⟩,⟨Z2425,Z7176,Z2425,Z2425⟩,Z3591⟩,⟨⟨Z864,Z4911,Z864,Z864⟩,⟨Z1765,(R Z6226 u52 52),Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z7333,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4314 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,Z5225,Z1126,Z1126⟩,⟨Z2044,Z6822,Z2044,Z2044⟩,⟨(R u57 Z3012 57),(R (R Z7631 u64 64) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1335 90),(R Z5534 u109 109),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2272,(R Z7006 u111 111),Z2272,Z2272⟩,⟨Z3382,(R (R Z7766 u52 52) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4856 u14 14) u78 78) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1566,(R Z5812 u120 120),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7201 u64 64) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3641⟩,⟨⟨(R Z967 u91 91),Z4977,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,(R (R Z6342 u52 52) u80 80),Z1818,Z1818⟩,⟨Z2806,(R (R Z7395 u52 52) u111 111),Z2806,Z2806⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4482 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5282 u124 124),Z1163,Z1163⟩,⟨(R u46 Z2137 46),(R Z6862 u64 64),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5655 u109 109),Z1394,Z1394⟩,⟨(R u46 Z2350 46),(R Z7071 u80 80),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3441,(R (R Z7821 u52 52) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z715,(R (R (R Z4872 u14 14) u78 78) u120 120),Z715,Z715⟩,⟨(R u32 Z1607 32),(R Z5855 u114 114),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2659,(R Z7245 u111 111),Z2659,Z2659⟩,Z3716⟩,⟨⟨(R u68 Z1012 68),(R Z5035 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),(R Z6486 u52 52),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2848 117),(R (R Z7432 u52 52) u80 80),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5052 u120 120),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z6526 u52 52),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2914 57),(R (R Z7442 u52 52) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4542 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,(R Z5290 u109 109),Z1177,Z1177⟩,⟨(R u46 Z2153 46),Z6885,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3197,(R Z7659 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z440,(R (R Z4783 u14 14) u78 78),Z440,Z440⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨(R u46 Z2359 46),(R (R Z7081 u64 64) u80 80),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3471,(R (R (R Z7840 u52 52) u104 104) u111 111),Z3471,Z3471⟩⟩,⟨⟨Z720,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z720,Z720⟩,⟨(R u32 Z1614 32),(R Z6022 u52 52),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7251 u104 104),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4024 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5127,Z1076,Z1076⟩,⟨(R Z1973 u104 104),(R (R Z6708 u64 64) u111 111),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2935 121),(R (R Z7467 u64 64) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4686 u114 114),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5452 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2198,Z6923,Z2198,Z2198⟩,⟨(R Z3258 u111 111),Z7689,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4816 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1497,(R Z5721 u120 120),Z1497,Z1497⟩,⟨Z2412,(R Z7139 u104 104),Z2412,Z2412⟩,Z3538⟩,⟨⟨(R u32 Z768 32),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨(R u117 Z2737 117),(R Z7296 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4100 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z5170 u109 109),Z1115,Z1115⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6785 u80 80),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2954 57),Z7514,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z330,(R (R (R Z4747 u14 14) u78 78) u120 120),Z330,Z330⟩,⟨(R u90 Z1319 90),(R (R Z5486 u91 91) u109 109),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2240 u111 111),Z6972,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3351,(R (R Z7720 u104 104) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4844 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),(R Z5770 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2459,(R Z7186 u52 52),Z2459,Z2459⟩,Z3601⟩,⟨⟨(R Z913 u114 114),Z4930,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1789,(R Z6286 u52 52),Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R Z7342 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4358 u91 91) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R Z5254 u120 120),Z1135,Z1135⟩,⟨Z2056,Z6829,Z2056,Z2056⟩,⟨(R u121 Z3037 121),(R Z7637 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1340 90),(R Z5547 u120 120),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2289 u124 124),(R (R Z7034 u52 52) u111 111),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3412,(R (R Z7785 u52 52) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4861 u14 14) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1571,(R (R Z5827 u109 109) u114 114),Z1571,Z1571⟩,⟨(R Z2582 u52 52),Z7227,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3671⟩,⟨⟨(R u4 Z976 4),Z5010,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z6394 u52 52),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),(R Z7416 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3979 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),Z5062,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,(R Z6578 u104 104),Z1924,Z1924⟩,⟨(R u57 Z2919 57),(R Z7448 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4566 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,(R Z5301 u114 114),Z1181,Z1181⟩,⟨Z2176,Z6901,Z2176,Z2176⟩,⟨(R Z3207 u110 110),Z7668,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z470,(R (R (R Z4803 u14 14) u78 78) u91 91),Z470,Z470⟩,⟨Z1470,(R Z5672 u109 109),Z1470,Z1470⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7108,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3489,(R (R (R Z7852 u52 52) u64 64) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z724,(R (R (R Z4881 u14 14) u78 78) u109 109),Z724,Z724⟩,⟨(R u32 Z1623 32),Z6038,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7259 u104 104),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z5137,Z1090,Z1090⟩,⟨Z1977,(R Z6725 u104 104),Z1977,Z1977⟩,⟨(R u121 Z2939 121),(R (R Z7474 u80 80) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z301,(R (R Z4733 u14 14) u78 78),Z301,Z301⟩,⟨Z1235,(R Z5464 u91 91),Z1235,Z1235⟩,⟨Z2215,(R Z6934 u80 80),Z2215,Z2215⟩,⟨(R Z3263 u111 111),(R Z7696 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4820 u14 14) u78 78) u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1502 32),(R Z5730 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2416,(R Z7156 u52 52),Z2416,Z2416⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6170,Z1743,Z1743⟩,⟨(R u117 Z2741 117),(R Z7300 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4130 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R Z5183 u120 120),Z1119,Z1119⟩,⟨(R Z2029 u111 111),(R (R Z6792 u64 64) u80 80),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2999,(R Z7577 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4751 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1326 90),(R (R Z5504 u91 91) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2248,(R Z6980 u52 52),Z2248,Z2248⟩,⟨Z3359,(R (R Z7730 u52 52) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4848 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1559 32),Z5781,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2469 46),(R Z7192 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3616⟩,⟨⟨Z938,(R Z4955 u91 91),Z938,Z938⟩,⟨Z1805,(R Z6302 u80 80),Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z7365,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4382,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z5265 u124 124),Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R Z6837 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),Z7643,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4770 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R Z5555 u120 120),Z1349,Z1349⟩,⟨(R Z2294 u124 124),(R Z7038 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3418,(R (R Z7796 u52 52) u64 64),Z3418,Z3418⟩⟩,⟨⟨Z708,(R (R (R Z4865 u14 14) u78 78) u124 124),Z708,Z708⟩,⟨Z1594,(R (R Z5834 u109 109) u120 120),Z1594,Z1594⟩,⟨(R Z2635 u52 52),(R Z7232 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3686⟩,⟨⟨(R u4 Z987 4),Z5019,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6450,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R Z7423 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R Z5069 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6654 u104 104),Z1937,Z1937⟩,⟨(R u57 Z2927 57),(R (R Z7455 u80 80) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4586,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5310 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2184 u110 110),Z6907,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3232 u64 64),(R (R Z7676 u52 52) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z493,Z493⟩,⟨Z1476,(R Z5685 u109 109),Z1476,Z1476⟩,⟨Z2404,(R Z7116 u52 52),Z2404,Z2404⟩,Z3501⟩,⟨⟨Z743,(R (R (R Z4885 u14 14) u78 78) u120 120),Z743,Z743⟩,⟨(R (R u32 Z1631 32) u64 64),Z6074,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2725 53),(R Z7264 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4041 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z5146,Z1103,Z1103⟩,⟨Z1995,(R Z6746 u52 52),Z1995,Z1995⟩,⟨(R u121 Z2944 121),(R (R Z7480 u80 80) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z311,(R (R Z4739 u14 14) u78 78),Z311,Z311⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5470 u91 91) u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2224,(R (R Z6940 u80 80) u104 104),Z2224,Z2224⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7704 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4824 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1525 u14 14) u26 26),(R Z5743 u120 120),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨Z2420,(R (R Z7170 u52 52) u111 111),Z2420,Z2420⟩,Z3577⟩,⟨⟨(R u65 Z851 65),(R (R Z4903 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u114 114),Z6196,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2747 117),(R (R Z7305 u52 52) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4174 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,(R Z5212 u91 91),Z1123,Z1123⟩,⟨Z2038,Z6819,Z2038,Z2038⟩,⟨(R u57 Z3003 57),(R Z7599 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4757 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1330 90),(R Z5528 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2267,(R Z6991 u64 64),Z2267,Z2267⟩,⟨Z3376,(R (R Z7757 u52 52) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4853 u14 14) u78 78) u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1563 32),(R Z5794 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111),(R Z7197 u80 80),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111)⟩,Z3633⟩,⟨⟨Z956,Z4969,Z956,Z956⟩,⟨Z1815,(R (R Z6326 u80 80) u104 104),Z1815,Z1815⟩,⟨(R u117 Z2788 117),(R (R Z7385 u104 104) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3837⟩⟩,⟨⟨⟨Z175,Z4414,Z175,Z175⟩,⟨Z1158,Z5275,Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6854 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7647,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4775 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R Z5568 u120 120),Z1363,Z1363⟩,⟨(R u46 Z2304 46),(R Z7053 u80 80),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3425,(R (R Z7807 u64 64) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z712,(R (R Z4869 u14 14) u78 78),Z712,Z712⟩,⟨(R (R Z1601 u91 91) u96 96),Z5845,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2648,Z7238,Z2648,Z2648⟩,Z3691⟩,⟨⟨(R u68 Z1006 68),(R Z5029 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z6459,Z1871,Z1871⟩,⟨(R u117 Z2845 117),(R (R Z7428 u80 80) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z5100 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,(R Z6682 u52 52),Z1957,Z1957⟩,⟨(R u121 Z2931 121),(R (R Z7460 u64 64) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z270,(R (R Z4638 u109 109) u124 124),Z270,Z270⟩,⟨Z1205,(R (R Z5427 u91 91) u120 120),Z1205,Z1205⟩,⟨Z2189,(R Z6915 u52 52),Z2189,Z2189⟩,⟨Z3237,(R Z7681 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z517,(R (R (R Z4811 u14 14) u78 78) u91 91),Z517,Z517⟩,⟨Z1484,Z5700,Z1484,Z1484⟩,⟨Z2408,(R Z7126 u52 52),Z2408,Z2408⟩,Z3528⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u65 Z1692 65),(R Z6110 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R (R Z7290 u52 52) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4048 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z5157 u109 109),Z1108,Z1108⟩,⟨Z2003,(R Z6762 u52 52),Z2003,Z2003⟩,⟨(R u57 Z2948 57),(R (R (R Z7488 u52 52) u64 64) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z323,(R (R (R Z4743 u14 14) u78 78) u109 109),Z323,Z323⟩,⟨(R u121 Z1280 121),(R Z5479 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),(R Z6957 u52 52),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3331,(R Z7711 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4840 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1544 90),(R Z5757 u120 120),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2454,Z7179,Z2454,Z2454⟩,Z3593⟩,⟨⟨(R Z885 u26 26),Z4914,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1770,(R Z6232 u64 64),Z1770,Z1770⟩,⟨(R u117 Z2752 117),Z7335,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4322 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5227 u109 109),Z1127,Z1127⟩,⟨Z2046,(R Z6823 u104 104),Z2046,Z2046⟩,⟨(R u57 Z3013 57),(R (R Z7632 u52 52) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4761 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1336 90),Z5540,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2273,(R Z7008 u64 64),Z2273,Z2273⟩,⟨Z3384,(R (R Z7767 u64 64) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4857 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1567,(R Z5813 u120 120),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7205,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3642⟩,⟨⟨(R Z968 u91 91),Z4991,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z6346 u64 64) u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2807 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4490 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z5283,Z1165,Z1165⟩,⟨Z2138,(R (R Z6872 u52 52) u104 104),Z2138,Z2138⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7654 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4779 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1400 32),Z5656,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u46 Z2351 46),(R Z7074 u80 80),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3445,(R (R Z7822 u64 64) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z716,(R (R (R Z4873 u14 14) u78 78) u124 124),Z716,Z716⟩,⟨(R u32 Z1608 32),(R (R Z5860 u114 114) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2660,(R Z7246 u52 52),Z2660,Z2660⟩,Z3719⟩,⟨⟨(R u68 Z1013 68),(R Z5036 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z6492 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7433 u64 64) u80 80),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30348 ok30348)
