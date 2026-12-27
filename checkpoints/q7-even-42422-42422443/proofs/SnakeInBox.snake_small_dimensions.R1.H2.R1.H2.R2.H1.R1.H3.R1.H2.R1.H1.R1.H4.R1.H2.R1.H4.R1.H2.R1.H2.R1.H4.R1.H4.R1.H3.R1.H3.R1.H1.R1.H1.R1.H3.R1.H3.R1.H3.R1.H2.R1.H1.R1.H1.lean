import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s24559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263641554972) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 918836583665713182) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1044959918186889238) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1044957170078908510) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 138547391594550) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 9298122879135705120814) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 140753059471464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 15638143161)) (node (node (lf 12013723795) (lf 1144052852743716988) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399003) (lf 954865383100809274) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384921) (lf 792721505279934484) (lf 14564384921) (lf 14564384921)) (lf 3326229)) (node (node (lf 33537051025421) (lf 1026932871938015260) (lf 33537051025421) (lf 33537051025421)) (node (lf 175926021685304) (lf 1144030862041284692) (lf 175926021685304) (lf 175926021685304)) (node (lf 843875) (lf 1153018271965249562) (lf 843875) (lf 843875)) (lf 3490135))) (node (node (node (lf 1335431) (lf 138547525812252) (lf 1335431) (lf 1335431)) (node (lf 3959775243) (lf 1144027563506122782) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 124807858618438) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 7674674288259443916838) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000833945388945089052676) (lf 112159112249420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 927840485727911988) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 855771899526365196) (lf 14430134467) (lf 14430134467)) (lf 1153060609606910140)) (node (node (lf 954862087049461892) (lf 95661135872028) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 8412643151291691417676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107537437) (lf 7010591491709087449108) (lf 6107537437) (lf 6107537437)) (lf 3326247)) (node (node (lf 52231030431759) (lf 1026937269984591900) (lf 52231030431759) (lf 52231030431759)) (node (lf 97926681079912863791333380) (lf 1035953265466703962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 846768000148668454) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391845))) (node (node (node (lf 1613957) (lf 138547391594526) (lf 1613957) (lf 1613957)) (node (lf 11879620749) (lf 138546787385374) (lf 11879620749) (lf 11879620749)) (node (lf 114912858300615) (lf 1022418281623388198) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 1153035865627951152) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927820697673220230) (lf 117656670388310) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568025198314593337364) (lf 9298194940028278063156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 720657313769357326) (lf 972894631594852500) (lf 972894631594852500)) (lf 9445881521099197104318)) (node (node (lf 5972893717) (lf 1035926877187244060) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 9298185946023162839116) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 792721505414152214) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 55528894275619) (lf 139646433181724) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 124805308317708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 855785095008075832) (lf 62129454243913) (lf 62129454243913)) (lf 3539313))) (node (node (node (lf 79791760605869320014184452) (lf 1026919680013271092) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 837765195719196718) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1022431476971077688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 137454121795762)) (node (node (lf 11879456909) (lf 126452763508832) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 125351037239350) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 8191102044336818536462) (lf 122609976631495) (lf 122609976631495)) (lf 3326217)) (node (node (lf 50029725442067) (lf 918836583665713180) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576082975) (lf 1144027563506270286) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364418591) (lf 1153025968278323222) (lf 69825364418591) (lf 69825364418591)) (lf 3211591)) (node (node (lf 88859811084653856798556166) (lf 95663551791134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 1022418280415428628) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1044939577892864062) (lf 614443) (lf 614443)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 113258757996572) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 1135009369000722462) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1130507970409906202) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 7010555471708161441828) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 963872583764852794) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 95665028595758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 6051198665889813790732) (lf 941365585509941392) (lf 941365585509941392)) (lf 15571026104)) (node (node (lf 7748434236364146507923) (lf 102258473943068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 102261024571450) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 882793497827508244) (lf 6376087579) (lf 6376087579)) (lf 3326231)) (node (node (lf 1946329101) (lf 1144026463994478620) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 1135024762163773526) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1153025968546758682) (lf 1859747) (lf 1859747)) (lf 3391835))) (node (node (node (lf 1597579) (lf 95666571690014) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 1144030862041055262) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 138003608764510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 7010591507102250238000) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940491) (lf 1144026464464650316) (lf 9731940491) (lf 9731940491)) (node (lf 12148170915) (lf 954862084565925940) (lf 12148170915) (lf 12148170915)) (node (lf 5704933445) (lf 972865489838211084) (lf 5704933445) (lf 5704933445)) (lf 14093884496544902529118)) (node (node (lf 84022336846697872777953286) (lf 95663551791132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124085) (lf 954875277631717452) (lf 4094124085) (lf 4094124085)) (node (lf 6510256157) (lf 8560117993903508357140) (lf 6510256157) (lf 6510256157)) (lf 3457327)) (node (node (lf 10805772432) (lf 1144030862041055260) (lf 10805772432) (lf 10805772432)) (node (lf 117111747322053) (lf 126451354222682) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 999890387479543846) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615))) (node (node (node (lf 319495) (lf 837765197128482862) (lf 319495) (lf 319495)) (node (lf 15906250893) (lf 139646433361950) (lf 15906250893) (lf 15906250893)) (node (lf 131405666967751) (lf 1044959919260631078) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 7674701319752812838968) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 6443188229) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 102261024309302) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 720660612304289806) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 12416393367) (lf 102258474139676) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 8486466157483194499150) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 882793497961725974) (lf 53332690001951) (lf 53332690001951)) (lf 3350935)) (node (node (lf 10773348927599102173188) (lf 138546787385372) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486430125394151096454) (lf 1022420478901846028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960348811304) (lf 1044936279357980728) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539315))) (node (node (node (lf 1646727) (lf 1135006071070359604) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 918829987938271278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125265038) (lf 1044959921273897028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852564565)) (node (node (lf 14027202705) (lf 138547391594592) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 138546787516470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 7674674275065304383502) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260685)) (node (node (lf 50029859659795) (lf 102260621656092) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216672799) (lf 116554675732564) (lf 69823216672799) (lf 69823216672799)) (node (lf 139652943757518) (lf 1153035863883120662) (lf 139652943757518) (lf 139652943757518)) (lf 3342663)) (node (node (lf 783718705347707014) (lf 98959670804510) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 1022435872601735188) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 999906880153960516) (lf 1941707) (lf 1941707)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 6040027143) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 112156226453534) (lf 11879653541) (lf 11879653541)) (node (lf 5436448781) (lf 124805576917028) (lf 5436448781) (lf 5436448781)) (node (lf 1941733) (lf 7674674287159932289060) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 102263507648570) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 954862082686631988) (lf 3288719377) (lf 3288719377)) (node (lf 114912656949392) (lf 7674521151578461880332) (lf 114912656949392) (lf 114912656949392)) (lf 1007675)) (node (node (lf 83418980732527781374738436) (lf 6040043548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 1144016568389943354) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305365) (lf 1044923084413141012) (lf 6510305365) (lf 6510305365)) (lf 3178789)) (node (node (lf 34636696870935) (lf 1026933971449659420) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 1135024762163822678) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 846766900637040676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 112159112134686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 6443188254) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 1022408385884373028) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8560145030894435418160) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 116557158760532) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 1026919677798596660) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972254741) (lf 7231862344203410636812) (lf 48933972254741) (lf 48933972254741)) (lf 115457101795695841518534718)) (node (node (lf 83573018345606) (lf 837768490630152220) (lf 83573018345606) (lf 83573018345606)) (node (lf 68723570860085) (lf 112156629221452) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389304397) (lf 8560172037099036901396) (lf 8389304397) (lf 8389304397)) (lf 3408183)) (node (node (lf 10805772432) (lf 117655261069340) (lf 10805772432) (lf 10805772432)) (node (lf 8412670170696942895236) (lf 1035953265466703968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071984270166999238) (lf 855780696961564720) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342697))) (node (node (node (lf 1368199) (lf 95666438012974) (lf 1368199) (lf 1368199)) (node (lf 15906349197) (lf 8486313017503677579310) (lf 15906349197) (lf 15906349197)) (node (lf 131405666967695) (lf 1022431476434206768) (lf 131405666967695) (lf 131405666967695)) (node (lf 811059) (lf 8191237177614407335996) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 125353251864666) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 1026932871938015286) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 828750301896310798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479)) (node (node (lf 14563877013) (lf 117653515976732) (lf 14563877013) (lf 14563877013)) (node (lf 4228309023) (lf 113256140849230) (lf 4228309023) (lf 4228309023)) (node (lf 52232909938767) (lf 1044923084547358742) (lf 52232909938767) (lf 52232909938767)) (lf 3473729)) (node (node (lf 12148088997) (lf 1144039658134208540) (lf 12148088997) (lf 12148088997)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 936852087324147772) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3219847))) (node (node (node (lf 1646725) (lf 113258757996598) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 8486430111093989425198) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1044959921408114758) (lf 62127843434573) (lf 62127843434573)) (lf 8523800663)) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 918836585008037946) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1153030365788028942) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 10403070090) (lf 102262098051100) (lf 10403070090) (lf 10403070090)) (node (lf 17047216314) (lf 1026937269984690260) (lf 17047216314) (lf 17047216314)) (node (lf 139652943757518) (lf 855771900465889306) (lf 139652943757518) (lf 139652943757518)) (lf 3457359)) (node (node (lf 1035923583015338118) (lf 98963563118622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 1022408384944848918) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 999907979665588294) (lf 1958091) (lf 1958091)) (lf 95666437472284)))) (node (node (node (node (lf 1204357) (lf 6442680327) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 954876376337989662) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 124807187529788) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 8191210142822503530532) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 102263507779642) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 9297996781644673400884) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 747685508469276684) (lf 6107619411) (lf 6107619411)) (lf 2072701)) (node (node (lf 117110136283283) (lf 7516438556) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 1135009369001033786) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107603021) (lf 8560027921910960783380) (lf 6107603021) (lf 6107603021)) (lf 3309861)) (node (node (lf 52231030431771) (lf 1144027563506122780) (lf 52231030431771) (lf 52231030431771)) (node (lf 14161633475) (lf 126450683084890) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040516) (lf 999889287967916068) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375457))) (node (node (node (lf 565253) (lf 9060433950) (lf 565253) (lf 565253)) (node (lf 12684976293) (lf 139646433181726) (lf 12684976293) (lf 12684976293)) (node (lf 52232104501263) (lf 1022425978070679588) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 1153029268558086192) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370651179753903570950) (lf 1026937272199315540) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286613) (lf 1035926877187604532) (lf 33538930286613) (lf 33538930286613)) (node (lf 117112149942421) (lf 7674674273965792755724) (lf 117112149942421) (lf 117112149942421)) (lf 140203773386943)) (node (node (lf 1677910037) (lf 963869282075574300) (lf 1677910037) (lf 1677910037)) (node (lf 8389107741) (lf 1026932871938179148) (lf 8389107741) (lf 8389107741)) (node (lf 12839366270349736509468) (lf 8191048005539336503318) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3277113)) (node (node (lf 12013838499) (lf 125351037190172) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 138546787516512) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 999895885037682736) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408241))) (node (node (node (lf 335889) (lf 837768495663366196) (lf 335889) (lf 335889)) (node (lf 1062952877965000844) (lf 1035923578652377134) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131406606491847) (lf 1022420481854636088) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056403) (lf 1153035866970128452) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 138547525812314) (lf 10805715087) (lf 10805715087)) (node (lf 846777897163571348) (lf 6443188278) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441748119) (lf 936836692953399310) (lf 119311441748119) (lf 119311441748119)) (lf 3211529)) (node (node (lf 1269787) (lf 126450682740764) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 1026933971449806926) (lf 8523341855) (lf 8523341855)) (node (lf 52232909873183) (lf 7674593214670058078230) (lf 52232909873183) (lf 52232909873183)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 139646433361948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1022431474152505358) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 140750106132540) (lf 909387) (lf 909387)) (lf 3441021))) (node (node (node (lf 1384601) (lf 8926265398) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 954858784957300782) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418129) (lf 140752723771472) (lf 62127843418129) (lf 62127843418129)) (lf 7986667575)) (node (node (lf 10403094675) (lf 1135033558861054054) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 927843785336537146) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 7674521155976508391444) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195157)) (node (node (lf 102264984453258) (lf 954875276826345500) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228325425) (lf 1144030862041153620) (lf 4228325425) (lf 4228325425)) (node (lf 6510288977) (lf 972865490777735194) (lf 6510288977) (lf 6510288977)) (lf 3244369)) (node (node (lf 3825541159) (lf 6442893342) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1022425977131155478) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 1044949473497514064) (lf 2056395) (lf 2056395)) (lf 8925921308))))) (node (node (node (node (node (lf 548869) (lf 112159112134684) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 102260621656094) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 124805308432410) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 140752387833950) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 918836587491065914) (lf 1812045835) (lf 1812045835)) (node (lf 131403384938639) (lf 95663954804782) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461164236816) (lf 720654015100207116) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17181769944)) (node (node (lf 14161207443) (lf 95660598870044) (lf 14161207443) (lf 14161207443)) (node (lf 33539064422427) (lf 9371900854828492554298) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 828750302298963988) (lf 14564368585) (lf 14564368585)) (lf 3211543)) (node (node (lf 1946378253) (lf 1035940071326973980) (lf 1946378253) (lf 1946378253)) (node (lf 175926021685296) (lf 9372081013107238862932) (lf 175926021685296) (lf 175926021685296)) (node (lf 1876195) (lf 7010609509406131847194) (lf 1876195) (lf 1876195)) (lf 3227993))) (node (node (node (lf 1597575) (lf 139646903238684) (lf 1597575) (lf 1597575)) (node (lf 1433771) (lf 116554273030174) (lf 1433771) (lf 1433771)) (node (lf 130305886822541) (lf 124808529707088) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 8560118003799113007142) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797105876965343236) (lf 112159112298572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 9298086853637220974644) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 882793497290637324) (lf 14430134419) (lf 14430134419)) (lf 140754468946108)) (node (node (lf 954862087250813060) (lf 837765192095219740) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224218816401005428890) (lf 9298086866831360507980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353501) (lf 7231952420594004721684) (lf 8389353501) (lf 8389353501)) (lf 3359023)) (node (node (lf 10551960982613777399830) (lf 1035944469373550620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904068) (lf 125351842578522) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 855775199403425830) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1105927) (lf 138547525812254) (lf 1105927) (lf 1105927)) (node (lf 15906250917) (lf 139646433230878) (lf 15906250917) (lf 15906250917)) (node (lf 122609573945547) (lf 1022421580158320678) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992432) (lf 1153043562209460272) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 117656670437462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447603) (lf 1144013269855240244) (lf 103916265447603) (lf 103916265447603)) (node (lf 117112082825364) (lf 7674512145478718750734) (lf 117112082825364) (lf 117112082825364)) (lf 1148555359906676926)) (node (node (lf 5973155865) (lf 98963563118620) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 954876377143345230) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690034719) (lf 828750302433181718) (lf 53332690034719) (lf 53332690034719)) (lf 3473723)) (node (node (lf 10773132748219717271556) (lf 125351037239324) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393151171) (lf 1022407284762116108) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 882806692772347960) (lf 62129454227529) (lf 62129454227529)) (lf 3391859))) (node (node (node (lf 1187975) (lf 1026919680147488820) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 9297996778346138517550) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1044959920468590648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566565)) (node (node (lf 14026940557) (lf 126452897726560) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 7516979254) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 7674638246268285353998) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 32437539397643) (lf 927843783054671900) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216705583) (lf 963886874530332756) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364353055) (lf 7674728322658879438870) (lf 69825364353055) (lf 69825364353055)) (lf 3227975)) (node (node (lf 88859811120682653817520134) (lf 95663954444318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1022420479438716948) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 140750240350270) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 116557158711324) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 1144016568389681182) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1022425977399590938) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1153018272636338212) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 102263507599418) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1135002771931267118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 941365585509941392) (lf 7231790286609372577804) (lf 941365585509941392) (lf 941365585509941392)) (lf 1024123)) (node (node (lf 1220629) (lf 112155286552604) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1026922976333479994) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586587) (lf 936836693356052500) (lf 6107586587) (lf 6107586587)) (lf 3162395)) (node (node (lf 4093878293) (lf 954876376337989660) (lf 4093878293) (lf 4093878293)) (node (lf 4765294659) (lf 1144031961552732246) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1153035864151556122) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1335443) (lf 98964972404766) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 117653784674334) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 127558583844968) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735087) (lf 8560118009296671146032) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758472331) (lf 963883579015348302) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 9298113875234985246772) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 999887087602483212) (lf 5704933397) (lf 5704933397)) (lf 14093884496544902529086)) (node (node (lf 84023517438318590189256710) (lf 95663954444316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124061) (lf 9298113888429124780108) (lf 4094124061) (lf 4094124061)) (node (lf 8389402701) (lf 7010609506107596963860) (lf 8389402701) (lf 8389402701)) (lf 3375413)) (node (node (lf 1319064) (lf 117653784674332) (lf 1319064) (lf 1319064)) (node (lf 125908377247941) (lf 138546787516506) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563297027211302) (lf 140748629737510) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457383))) (node (node (node (lf 581639) (lf 95666437832750) (lf 581639) (lf 581639)) (node (lf 12684927117) (lf 7600869301964008489006) (lf 12684927117) (lf 12684927117)) (node (lf 114912858267791) (lf 1022418282294476848) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 8191210153817619808312) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 8926265434) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 1135009369000722486) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775720983) (lf 1153006176531857422) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 14563877015) (lf 112155286749212) (lf 14563877015) (lf 14563877015)) (node (lf 4228341791) (lf 963883577471844430) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701903) (lf 936836693490270230) (lf 69825498701903) (lf 69825498701903)) (lf 3375425)) (node (node (lf 11342749859) (lf 139646433230876) (lf 11342749859) (lf 11342749859)) (node (lf 8486466154191170060422) (lf 1022425976460066828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 140749837697080) (lf 15638257893) (lf 15638257893)) (lf 3252619))) (node (node (node (lf 1187973) (lf 1144013270325116980) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 7896134300734210031662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 1022431477910601798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852564533)) (node (node (lf 7674638256168252850316) (lf 138546787385351) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 1144052852273938486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 7231970431693979353102) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293453)) (node (node (lf 50031738740763) (lf 102261024309276) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866543) (lf 116555749474388) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967029966) (lf 792721505682587674) (lf 14967029966) (lf 14967029966)) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 837768490630152222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1044959918052671508) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 1044942876427747396) (lf 1941675) (lf 1941675)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 9060433948) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 112156629106718) (lf 12416524453) (lf 12416524453)) (node (lf 5167947789) (lf 124805711134758) (lf 5167947789) (lf 5167947789)) (node (lf 16980484301) (lf 8560118002699601379364) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 102261024309255) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 98962489393204) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1153003977374351372) (lf 1728595) (lf 1728595)) (lf 2072827)) (node (node (lf 83418980840614172431630340) (lf 6442696732) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 1026922976333529146) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510305357) (lf 140748226986004) (lf 6510305357) (lf 6510305357)) (lf 3195173)) (node (node (lf 52228882915351) (lf 1035941170838618140) (lf 52228882915351) (lf 52228882915351)) (node (lf 14161584323) (lf 1144031961552781398) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 855774099891798052) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195229))) (node (node (node (lf 106501) (lf 113258757996574) (lf 106501) (lf 106501)) (node (lf 11879669925) (lf 125351037190174) (lf 11879669925) (lf 11879669925)) (node (lf 52232238784583) (lf 1022413883442593828) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 1153025970023153712) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863553039) (lf 116557292978260) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 98963563429940) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 7231916387398939181068) (lf 5704818709) (lf 5704818709)) (lf 141304358887647)) (node (node (lf 963853893275631750) (lf 918833285130780700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860061) (lf 1035940071327088716) (lf 68723570860061) (lf 68723570860061)) (node (lf 5704884253) (lf 8191291198819703324692) (lf 5704884253) (lf 5704884253)) (lf 3424567)) (node (node (lf 2617548835) (lf 1135024762163740700) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1135032458745249888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166999206) (lf 882802294725836848) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391851))) (node (node (node (lf 1630343) (lf 1135002772535476270) (lf 1630343) (lf 1630343)) (node (lf 846773498378748044) (lf 95663551856686) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122609439695047) (lf 1022435874480783408) (lf 122609439695047) (lf 122609439695047)) (node (lf 679987) (lf 7674737355146901635140) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 125353386082394) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 1135019264605519926) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 846764700405825550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3514795)) (node (node (lf 12416458905) (lf 6040240156) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 113257214591054) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 140748227002390) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 15369314469) (lf 126451354222620) (lf 15369314469) (lf 15369314469)) (node (lf 5973286983) (lf 124805308334094) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 972880884343177276) (lf 909421) (lf 909421)) (lf 3375485))) (node (node (node (lf 1253521) (lf 116557158711350) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 927837188266770478) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192783) (lf 1022435876628267088) (lf 62128917192783) (lf 62128917192783)) (lf 8523800631)) (node (node (lf 1812127763) (lf 125353251962980) (lf 1812127763) (lf 1812127763)) (node (lf 3825655833) (lf 918836586081779770) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 1153035863346249742) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 12483518610) (lf 1135009369000722460) (lf 12483518610) (lf 12483518610)) (node (lf 139650796044462) (lf 1035944469373648980) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338137) (lf 882793498230161434) (lf 6510338137) (lf 6510338137)) (lf 3490127)) (node (node (lf 1384489) (lf 1144013269854748702) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1022413882503069718) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 1044943975939375174) (lf 1958059) (lf 1958059)) (lf 95666571690012)))) (node (node (node (node (lf 1335429) (lf 9060483100) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 113255738097694) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 138001327063100) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 6789194543922755797030) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 1135009369605242938) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9371783757939645825076) (lf 11879702673) (lf 11879702673)) (node (lf 14430150867) (lf 792721504743063564) (lf 14430150867) (lf 14430150867)) (lf 14020088513050675347516)) (node (node (lf 117110136316053) (lf 138546786844700) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 1144016568389992506) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389353557) (lf 7010555462912068419604) (lf 8389353557) (lf 8389353557)) (lf 3162407)) (node (node (lf 34636696838159) (lf 963886874261880860) (lf 34636696838159) (lf 34636696838159)) (node (lf 8338874188302428700867) (lf 7516979290) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040484) (lf 1044925284241702948) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408225))) (node (node (node (lf 1155205) (lf 8926265374) (lf 1155205) (lf 1155205)) (node (lf 11476967565) (lf 125351037239326) (lf 11476967565) (lf 11476967565)) (node (lf 100949364644900102929465414) (lf 1022431475628900388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712428351662) (lf 7674737344151785357360) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81605370723237347941498886) (lf 116557158940756) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 98963563479092) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 1153029266142167052) (lf 119311307415701) (lf 119311307415701)) (lf 1153061709118554334)) (node (node (lf 3825410071) (lf 98962086723612) (lf 3825410071) (lf 3825410071)) (node (lf 12685107381) (lf 1035940071327137868) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 1153006177068728342) (lf 1826911) (lf 1826911)) (lf 3309881)) (node (node (lf 12013854883) (lf 126450683035676) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1144052852273938528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1044931881311469616) (lf 1908841) (lf 1908841)) (lf 3441009))) (node (node (node (lf 598033) (lf 954862085975212084) (lf 598033) (lf 598033)) (node (lf 1062952877562298508) (lf 1135002771930923054) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 122609439662223) (lf 1022421581366280248) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859795) (lf 1153035867104346182) (lf 1859795) (lf 1859795))) (node (node (lf 11879456911) (lf 139646903238746) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 125351037190198) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 999887087736700942) (lf 122610110881991) (lf 122610110881991)) (lf 3227913)) (node (node (lf 32437673631771) (lf 7516635164) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148527) (lf 1035941170838765646) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451359) (lf 7674638250666331865110) (lf 69825364451359) (lf 69825364451359)) (lf 3227973)) (node (node (lf 1368103) (lf 1144052852273938460) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 124805308383252) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 936853186835775550) (lf 909355) (lf 909355)) (lf 3473789))) (node (node (node (lf 1646745) (lf 9060483126) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 9371900848231422787630) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 140754334384208) (lf 62128917192777) (lf 62128917192777)) (lf 17248887001)) (node (node (lf 12013707411) (lf 1135033558995271782) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 9298086856935755857978) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210304249880) (lf 720660612706942996) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227925)) (node (node (lf 15944730714125) (lf 963882476215304220) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094107697) (lf 9298185950421209350228) (lf 4094107697) (lf 4094107697)) (node (lf 1585320401457315920) (lf 999887088542007322) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342673)) (node (node (lf 7046766631) (lf 125351036895262) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022431474689376278) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 140751448309840) (lf 2056363) (lf 2056363)) (lf 9060139036))))) (node (node (node (node (node (lf 90119) (lf 113254932381701) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 102261024309278) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 137999447965722) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 140753058922600) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 954865384510095418) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 95665028546606) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858316945) (lf 5682263784414951669772) (lf 114912858316945) (lf 114912858316945)) (lf 17181769912)) (node (node (lf 12013756563) (lf 98959536406556) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 963872580879171642) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 846764700808478740) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 4093878299) (lf 112157702848540) (lf 4093878299) (lf 4093878299)) (node (lf 175926021652528) (lf 117654187360342) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892579) (lf 7231970438291049119770) (lf 1892579) (lf 1892579)) (lf 3277145))) (node (node (node (lf 1204363) (lf 139647037456412) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 116554675683358) (lf 1400995) (lf 1400995)) (node (lf 1062963875027697860) (lf 124809066578008) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 7674701309857208188966) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797112474035109892) (lf 1026932874152804428) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3959873587) (lf 954862083492184116) (lf 3959873587) (lf 3959873587)) (node (lf 963886882651390098) (lf 891800696545394700) (lf 963886882651390098) (lf 963886882651390098)) (lf 139105000063164)) (node (node (lf 1237015) (lf 918829986595848220) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9371873843126332932172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510256205) (lf 7674674278363839266836) (lf 6510256205) (lf 6510256205)) (lf 3408175)) (node (node (lf 10551960982613777399822) (lf 116555749425180) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289283) (lf 1135032458745249882) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 882796797167697958) (lf 57731273252903) (lf 57731273252903)) (lf 3457381))) (node (node (node (lf 122887) (lf 810743599364210734) (lf 122887) (lf 122887)) (node (lf 12685025421) (lf 1135032458745249822) (lf 12685025421) (lf 12685025421)) (node (lf 114912858300559) (lf 1022424878693253158) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 7010609525898806263864) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927837190414786694) (lf 1035945570965700694) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716973740197) (lf 918836583665713206) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761551593620) (lf 720658413281001486) (lf 118761551593620) (lf 118761551593620)) (lf 17249067261)) (node (node (lf 10268893333) (lf 1135006070465789980) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 963883575995449422) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 846764700942696470) (lf 53332690001999) (lf 53332690001999)) (lf 3506491)) (node (node (lf 10773348921001831055364) (lf 126450683084828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 1022413881831981068) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 936849888300892216) (lf 62129454227497) (lf 62129454227497)) (lf 3424627))) (node (node (node (lf 1253511) (lf 1035926879402246196) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 9371783754641110941742) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1022425979681292348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566549)) (node (node (lf 11879587985) (lf 8926396512) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 138546787385398) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962176198) (lf 8191147080333092323342) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195149)) (node (node (lf 50029725442059) (lf 954865381221548060) (lf 50029725442059) (lf 50029725442059)) (node (lf 69823216705567) (lf 963886874932985940) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 1153029266813255702) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260743)) (node (node (lf 88859811120685952419553286) (lf 95665028186142) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1022425976996937748) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 891820489096872004) (lf 1958125) (lf 1958125)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 6040027141) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 927853678659469342) (lf 12416524455) (lf 12416524455)) (node (lf 5436448837) (lf 1022431474957811738) (lf 5436448837) (lf 5436448837)) (node (lf 16980484325) (lf 6936804524210208047140) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 102263641817146) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1035923579323858990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912791199888) (lf 7674512144379207122956) (lf 114912791199888) (lf 114912791199888)) (lf 1040507)) (node (node (lf 46732801187861) (lf 113254932398108) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124557991190806554) (lf 102262098313274) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107521051) (lf 972865490375082004) (lf 6107521051) (lf 6107521051)) (lf 3359007)) (node (node (lf 4093878285) (lf 113255738097692) (lf 4093878285) (lf 4093878285)) (node (lf 5570601027) (lf 1035945568885276758) (lf 5570601027) (lf 5570601027)) (node (lf 64328477483045) (lf 792723705108496420) (lf 64328477483045) (lf 64328477483045)) (lf 3473755))) (node (node (node (lf 1597587) (lf 98965106622494) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 117654187327518) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 17181728928) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 7010609521500759752752) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758505101) (lf 113258758094926) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 9298122882434240004148) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 1044923083876270092) (lf 5973385285) (lf 5973385285)) (lf 14093884496544902398014)) (node (node (lf 84023517546404981246148614) (lf 1135002771930857500) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 963882476483821644) (lf 8389107771) (lf 8389107771)) (node (lf 6510190621) (lf 7674692292762348781588) (lf 6510190621) (lf 6510190621)) (lf 3424565)) (node (node (lf 1319056) (lf 117654187327516) (lf 1319056) (lf 1319056)) (node (lf 7822338331541218279556) (lf 139646433362010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 828759099197292592) (lf 128108608413863) (lf 128108608413863)) (lf 3539303))) (node (node (node (lf 1171591) (lf 95666437881902) (lf 1171591) (lf 1171591)) (node (lf 15906349221) (lf 7896017207143898185774) (lf 15906349221) (lf 15906349221)) (node (lf 131406606508239) (lf 1022424879364341808) (lf 131406606508239) (lf 131406606508239)) (node (lf 974931) (lf 7969876246530466807864) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 6443188231) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 1144016568389681206) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 738678309348737038) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 10805780629) (lf 113254932594716) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 9298122896727891165262) (lf 8523341883) (lf 8523341883)) (node (lf 53332689936415) (lf 972865490509299734) (lf 53332689936415) (lf 53332689936415)) (lf 3408193)) (node (node (lf 12148056227) (lf 125351842578460) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489772093574) (lf 1022431474018287628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 855787294031331388) (lf 15638257865) (lf 15638257865)) (lf 3449251))) (node (node (node (lf 1253509) (lf 102263507337270) (lf 1253509) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 927837186790375470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 1022435875957178438) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 1204243) (lf 139646903238752) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 7600977394952135344186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 8191210130727875624974) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 85232590831888008332066826) (lf 1026922976333217820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819316910) (lf 1135023662652145748) (lf 12819316910) (lf 12819316910)) (node (lf 17047478486) (lf 828750302701617178) (lf 17047478486) (lf 17047478486)) (lf 3408207)) (node (node (lf 1035920284480454790) (lf 98962086723614) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 124805308399638) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 140750643003460) (lf 1958115) (lf 1958115)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6442680325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1026932871938015262) (lf 15637749925) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 124806382223408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2072813) (lf 7010609514903689986084) (lf 2072813) (lf 2072813))) (node (node (lf 11476885643) (lf 102263641866298) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 837768493180338228) (lf 7583703081) (lf 7583703081)) (node (lf 5839167571) (lf 720660612170072076) (lf 5839167571) (lf 5839167571)) (lf 2089211)) (node (node (lf 83418980840616371656237060) (lf 125351036698652) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399648923) (lf 1035930175722487866) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402715) (lf 7010501419716539875348) (lf 8389402715) (lf 8389402715)) (lf 3227941)) (node (node (lf 34636696870927) (lf 113257214492700) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 882795697656070180) (lf 130307766132933) (lf 130307766132933)) (lf 3277151))) (node (node (node (lf 172037) (lf 116557292929054) (lf 172037) (lf 172037)) (node (lf 12685025451) (lf 7516930078) (lf 12685025451) (lf 12685025451)) (node (lf 44535523106831) (lf 1022418281489170468) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 7674728336952530599984) (lf 17114718415) (lf 17114718415))) (node (node (lf 43433863667727) (lf 116557158809684) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579237) (lf 1135006070466101300) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 7674638245168773726220) (lf 119311307530437) (lf 119311307530437)) (lf 141304358887615)) (node (node (lf 117657945956486) (lf 927840484519739420) (lf 117657945956486) (lf 117657945956486)) (node (lf 4094074909) (lf 112157702963276) (lf 4094074909) (lf 4094074909)) (node (lf 8389304349) (lf 720660612841160726) (lf 8389304349) (lf 8389304349)) (lf 3473719)) (node (node (lf 11208532131) (lf 1144031961552699420) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 126451354222688) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8781695141208057757862) (lf 936845490254381104) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391))) (node (node (node (lf 139271) (lf 1144009971790233646) (lf 139271) (lf 139271)) (node (lf 1062952877965000868) (lf 95663954509870) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 113813078204559) (lf 1044959919931719728) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 8560181070686570725444) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 8926396506) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 116554675683382) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 855771899660582926) (lf 122610110882003) (lf 122610110882003)) (lf 3547567)) (node (node (lf 14563942553) (lf 6442893340) (lf 14563942553) (lf 14563942553)) (node (lf 4228243487) (lf 1135020364117262414) (lf 4228243487) (lf 4228243487)) (node (lf 52232909938719) (lf 6936714444521079078934) (lf 52232909938719) (lf 52232909938719)) (lf 3547567)) (node (node (lf 125906229469349) (lf 1144040757645852700) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 137999447867406) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 999902482107449404) (lf 892971) (lf 892971)) (lf 3391869))) (node (node (node (lf 1384593) (lf 117656670355510) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 9298086850338686091310) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434513) (lf 1022439175163199568) (lf 62127843434513) (lf 62127843434513)) (lf 7986798679)) (node (node (lf 5570256915) (lf 1135032459349426276) (lf 5570256915) (lf 5570256915)) (node (lf 3825639465) (lf 9298077849736501100602) (lf 3825639465) (lf 3825639465)) (node (lf 103971162662587912732344344) (lf 1153043559927758862) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260687)) (node (node (lf 12483518602) (lf 1144016568389681180) (lf 12483518602) (lf 12483518602)) (node (lf 17047216302) (lf 116555749523540) (lf 17047216302) (lf 17047216302)) (node (lf 6510338129) (lf 891800697484918810) (lf 6510338129) (lf 6510338129)) (lf 3178833)) (node (node (lf 2751782949) (lf 102258474139678) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022420479572934678) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 972891879459455056) (lf 1859787) (lf 1859787)) (lf 98964972404764)))) (node (node (node (node (lf 1138823) (lf 126452763508764) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 113256140750878) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323589) (lf 124807321747518) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 8191147093527231856678) (lf 8523751535) (lf 8523751535))) (node (node (lf 42333143965709) (lf 1144016568860000314) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318457376912) (lf 7600977391653600460852) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 828750301762093068) (lf 14295916739) (lf 14295916739)) (lf 141304224653501)) (node (node (lf 810731505810817156) (lf 139646432690204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 927853679464792140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107602973) (lf 7674638249566820237332) (lf 6107602973) (lf 6107602973)) (lf 3211559)) (node (node (lf 52228882882575) (lf 116554273030172) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 138546787385434) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 792724804620124198) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490145))) (node (node (node (lf 1220741) (lf 125353386082334) (lf 1220741) (lf 1220741)) (node (lf 12684976269) (lf 126450683084830) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644900102929465358) (lf 1044959919126413348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 8191291214212866113584) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113811198713999) (lf 1135023663256404052) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 1135006070466150452) (lf 33538661720085) (lf 33538661720085)) (node (lf 118761551708356) (lf 8191291194421656813580) (lf 118761551708356) (lf 118761551708356)) (lf 1153061709118554302)) (node (node (lf 5972893719) (lf 98962489376796) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 1135019264605683788) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 738678309885607958) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 7516930076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 9298194966416557129828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 140749300826160) (lf 62129454243941) (lf 62129454243941)) (lf 3457393))) (node (node (node (lf 598041) (lf 98964972716084) (lf 598041) (lf 598041)) (node (lf 1062952877964951692) (lf 837765194242801710) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131405532684431) (lf 1022424879901212728) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 1153043563685855302) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 139647037456474) (lf 14026940559) (lf 14026940559)) (node (lf 846776247694688404) (lf 7516930102) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610110881943) (lf 1044923084010487822) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 50029859676187) (lf 138546787041308) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148511) (lf 113257214640206) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364418639) (lf 7674674279463350894614) (lf 69825364418639) (lf 69825364418639)) (lf 3293509)) (node (node (lf 56628540203047) (lf 95661135872030) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 972881983854805054) (lf 811083) (lf 811083)) (lf 3506557))) (node (node (node (lf 1646761) (lf 125353251864630) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 963865983809404974) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 1022439175700070488) (lf 62128917192721) (lf 62128917192721)) (lf 17248886969)) (node (node (lf 14161191059) (lf 138547391594608) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 954865381624414266) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 7674539170375017906196) (lf 14564384981) (lf 14564384981)) (lf 3277077)) (node (node (lf 33537051025429) (lf 112156226453532) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441185969646010416) (lf 9371972926716181774420) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859683) (lf 1044923084815794202) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 3288670245) (lf 126450682740766) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 1022435872735952918) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 999917875270238296) (lf 1663147) (lf 1663147)) (lf 102263507337244))))) (node (node (node (node (node (lf 548871) (lf 113254932381703) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 102262098051102) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1022413882771505178) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 6936723459416915230756) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 954865384644313146) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1135002771931217966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199944) (lf 720657313635139596) (lf 114912791199944) (lf 114912791199944)) (lf 17181638840)) (node (node (lf 14161240211) (lf 3624124444) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 963872581281824826) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 977398781112287384) (lf 855771900063236116) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293463)) (node (node (lf 33537050976269) (lf 1135019264605519900) (lf 33537050976269) (lf 33537050976269)) (node (lf 175925887434800) (lf 117655261102166) (lf 175925887434800) (lf 175925887434800)) (node (lf 1859779) (lf 1153024869035114522) (lf 1859779) (lf 1859779)) (lf 3359067))) (node (node (node (lf 1335435) (lf 95666437472286) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 1135023662652096542) (lf 1532075) (lf 1532075)) (node (lf 936861435992506508) (lf 124809469231198) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 8191210143922015158310) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461060) (lf 112159112429644) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12550840499) (lf 8412670159695316156468) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 936836692819181580) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 47832447049751) (lf 927837185984806940) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 954875277229064268) (lf 1548349) (lf 1548349)) (node (lf 8389402709) (lf 7969822183543728963604) (lf 8389402709) (lf 8389402709)) (lf 3440943)) (node (node (lf 10805772432) (lf 1135023662652096540) (lf 10805772432) (lf 10805772432)) (node (lf 125908377182403) (lf 1144039658134208602) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 936839992696242214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079))) (node (node (node (lf 188423) (lf 95666437537838) (lf 188423) (lf 188423)) (node (lf 15906349233) (lf 138546787516446) (lf 15906349233) (lf 15906349233)) (node (lf 122609573945543) (lf 1022431475763118118) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 7674692312553558081592) (lf 958547) (lf 958547))) (node (node (lf 927837190347636870) (lf 117656670568534) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973740181) (lf 102260621656118) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1153003977508569102) (lf 1761367) (lf 1761367)) (lf 17249059068)) (node (node (lf 10805780631) (lf 1144013269854748700) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 963883576398102606) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701911) (lf 855771900197453846) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 7516979228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 1022418279878557708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282128667113555558440) (lf 999900283084193848) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506547))) (node (node (node (lf 1384583) (lf 98964972896308) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 7600977388355065577518) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 1044959920737026108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566517)) (node (node (lf 14027071633) (lf 138546787385349) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 139646433230902) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 8560081961807954444302) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244301)) (node (node (lf 50031738724379) (lf 963872580610506780) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307647519) (lf 9298122900026426048596) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699579599) (lf 7674737329858134196246) (lf 140202699579599) (lf 140202699579599)) (lf 3293511)) (node (node (lf 127005338427555) (lf 1135002771930857502) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1022431474555158548) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 936856485370658884) (lf 1941731) (lf 1941731)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 8926216220) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 954875276826345502) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1130525562596212762) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7010591500505180471332) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 102261024309253) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 9298194936729743179822) (lf 1450033) (lf 1450033)) (node (lf 114912791167120) (lf 720658413146783756) (lf 114912791167120) (lf 114912791167120)) (lf 1007707)) (node (node (lf 83417800140907063963435012) (lf 116553869934620) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559987) (lf 1135009369000984634) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 999887088139354132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490079)) (node (node (lf 17044242358287) (lf 113256140750876) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 117655261151318) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 828752502127525924) (lf 57731139018789) (lf 57731139018789)) (lf 3490139))) (node (node (node (lf 1597603) (lf 9060139038) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1144031961552699422) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027648652) (lf 17181925536) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 8191210149419573297200) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 113258758144078) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 98962489688116) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 140748226920460) (lf 5973385237) (lf 5973385237)) (lf 14093884496544365527102)) (node (node (lf 118207768879251) (lf 98959670804508) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504349) (lf 963882476886474828) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402653) (lf 8191210134026410508308) (lf 8389402653) (lf 8389402653)) (lf 3359031)) (node (node (lf 10805772432) (lf 1035945568885194780) (lf 10805772432) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 1144052852273938522) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 846773497706807344) (lf 131407143297191) (lf 131407143297191)) (lf 3309929))) (node (node (node (lf 1237127) (lf 1026916381478387758) (lf 1237127) (lf 1237127)) (node (lf 15906152589) (lf 810743596478529582) (lf 15906152589) (lf 15906152589)) (node (lf 122609573945487) (lf 1022425978875985968) (lf 122609573945487) (lf 122609573945487)) (node (lf 974899) (lf 8560172056890246201400) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 9060483162) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 112156226453558) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 792721504877281294) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 12416393365) (lf 116553870131228) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 9371909873022863589454) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701855) (lf 999887088273571862) (lf 69825498701855) (lf 69825498701855)) (lf 3440961)) (node (node (lf 15369281699) (lf 1135032458745249820) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 1022435872064864268) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 882808891795603516) (lf 15638257833) (lf 15638257833)) (lf 3187075))) (node (node (node (lf 1384581) (lf 112159112134710) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 927837187193028654) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1022439174492110918) (lf 53331750412365) (lf 53331750412365)) (lf 8523800679)) (node (node (lf 1543675923) (lf 139647037456480) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 918836584605384762) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1153025967741452302) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 102264984453258) (lf 1035930175722176540) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 1144030862041104468) (lf 139650796044462) (lf 139650796044462)) (node (lf 17047478478) (lf 846764701211131930) (lf 17047478478) (lf 17047478478)) (lf 3440975)) (node (node (lf 1035923583082487942) (lf 98962489376798) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 1022407285433204758) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 936857584882286662) (lf 2056431) (lf 2056431)) (lf 9059942428)))) (node (node (node (node (lf 1138821) (lf 8926265372) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 1135019264605519902) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 124806919094328) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 7674692301558441803812) (lf 1941709) (lf 1941709))) (node (node (lf 13624369291) (lf 1026922978548154426) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 8412553066105004310580) (lf 7583703057) (lf 7583703057)) (node (lf 6107603027) (lf 738678309214519308) (lf 6107603027) (lf 6107603027)) (lf 2056379)) (node (node (lf 117108257235091) (lf 126450682544156) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399583387) (lf 102262098362426) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305309) (lf 7674584206371291693076) (lf 6510305309) (lf 6510305309)) (lf 3260709)) (node (node (lf 52228882915343) (lf 1135020364117164060) (lf 52228882915343) (lf 52228882915343)) (node (lf 14161600707) (lf 125351037239386) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 936838893184614436) (lf 128108474179749) (lf 128108474179749)) (lf 3318163))) (node (node (node (lf 303109) (lf 8926216222) (lf 303109) (lf 303109)) (node (lf 11879669901) (lf 138546787336222) (lf 11879669901) (lf 11879669901)) (node (lf 52232238784527) (lf 1022420480512458788) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 8560172052492199690288) (lf 17114718383) (lf 17114718383))) (node (node (lf 81604190059559036492267526) (lf 116557293027412) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 1026919677798645812) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307530389) (lf 1153018271025725452) (lf 119311307530389) (lf 119311307530389)) (lf 141304358756543)) (node (node (lf 117657878806662) (lf 954862082686615580) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107765) (lf 1135019264605634636) (lf 8389107765) (lf 8389107765)) (node (lf 8389238813) (lf 7674539171474529533974) (lf 8389238813) (lf 8389238813)) (lf 3522871)) (node (node (lf 11476967587) (lf 6443188252) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1135033558256894048) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 972874287273410608) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375473))) (node (node (node (lf 204817) (lf 98965106638900) (lf 204817) (lf 204817)) (node (lf 1062946280492531852) (lf 1026916379263418414) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 122609439694991) (lf 140752723509296) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056419) (lf 8191291225207982391364) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 138547391594586) (lf 9731956877) (lf 9731956877)) (node (lf 846777897163571364) (lf 1135023662652096566) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748167) (lf 882793497424855054) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 14564139161) (lf 125351036895260) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 1144027563506221134) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451407) (lf 7305658333195195957270) (lf 69825364451407) (lf 69825364451407)) (lf 3178821)) (node (node (lf 15369412773) (lf 138546787516444) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 1022413881966198798) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 1044938478381236284) (lf 909411) (lf 909411)) (lf 3416479))) (node (node (node (lf 1646737) (lf 8926216246) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 954858784554647598) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 1044959922079203408) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647)) (node (node (lf 10134659219) (lf 1144039658604183652) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 927843784262795322) (lf 3825639449) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 720658413683654676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178773)) (node (node (lf 102264984453258) (lf 927853678659469340) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228358201) (lf 1135023662652194900) (lf 4228358201) (lf 4228358201)) (node (lf 53332690018385) (lf 936836693758705690) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)) (node (node (lf 3288670247) (lf 6040240158) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022421579084578838) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 999913477223727184) (lf 1859755) (lf 1859755)) (lf 98965106622492)))) (node (node (node (node (lf 1204359) (lf 138547391594524) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 113257214492702) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 124807724400708) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 8560081975002093977638) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 927853682484691020) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 918833286473154612) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 846764700271607820) (lf 14295916691) (lf 14295916691)) (lf 140754468946156)) (node (node (lf 954846693886673028) (lf 810743593928343580) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 927853679867445324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353549) (lf 1153018271562596372) (lf 8389353549) (lf 8389353549)) (lf 3309863)) (node (node (lf 52231030431767) (lf 116554675683356) (lf 52231030431767) (lf 52231030431767)) (node (lf 97926090784102505085681668) (lf 139646433230938) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044961022799544484) (lf 828753601639153702) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3514795))) (node (node (node (lf 1351813) (lf 8926396446) (lf 1351813) (lf 1351813)) (node (lf 12685025445) (lf 7516979230) (lf 12685025445) (lf 12685025445)) (node (lf 100949364644899552838074382) (lf 1022413883576811558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 8560226095687728234544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783705509597364358) (lf 1135023663390621780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 1026919678603984948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118761551708308) (lf 1153035863212032012) (lf 118761551708308) (lf 118761551708308)) (lf 1153061709118423230)) (node (node (lf 3825410069) (lf 1026919677798285340) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 1144026463994642508) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034767) (lf 747685509140365334) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 1351717) (lf 138546787336220) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1022398488668962828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 846777895753318456) (lf 57731273498665) (lf 57731273498665)) (lf 3482023))) (node (node (node (lf 598057) (lf 98964972765236) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 837765194645454894) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 1022425979412856888) (lf 131406606491791) (lf 131406606491791)) (node (lf 1728691) (lf 1153043564356943952) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 125353251864672) (lf 10805715085) (lf 10805715085)) (node (lf 846777897163456660) (lf 138546787336246) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441649815) (lf 140748226936846) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 32437539397651) (lf 139646432886812) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705591) (lf 1135020364117311566) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232641437727) (lf 7674701301061115166742) (lf 52232641437727) (lf 52232641437727)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 918829986595848222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 1022413882368851988) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 999903581619077182) (lf 811051) (lf 811051)) (lf 3539325))) (node (node (node (lf 7379454317793767374980) (lf 8926396470) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 963865985285799982) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553310987325458780586000) (lf 140754334498910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17248755897)) (node (node (lf 10403111059) (lf 139646903238768) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 954865382027067450) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 738678309751390228) (lf 14564384969) (lf 14564384969)) (lf 3293461)) (node (node (lf 1946378261) (lf 112156629106716) (lf 1946378261) (lf 1946378261)) (node (lf 1441185969646010416) (lf 9371981933915436531796) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 827491) (lf 140748227035162) (lf 827491) (lf 827491)) (lf 3473751)) (node (node (lf 3825541157) (lf 139646432886814) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1022439171270885398) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 140751985180760) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 102258473926663))))))
set_option maxRecDepth 524288 in
private def p24559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba0dec58903790e6e2c3839a824300f4090411f807a047a08ec03d0239030e02680c2818f013406345b98b0a16e2099c04f026504de0278136826b013c09a40c5809a031205fc04d017d030602680c08263013c0984123807a048a2cdc5830b35167e2c1859e8b6f16142db45b58b0a16d22d9c5850b6516c62c285b083b300fc0ec43af80820eba1d6c04107590ece02083b2876301041d843b580820ed218ec69706390c7e34b831e86431a5c19043238d2e0c8a2cec5830b3916862c185a08d4b1a4c35246a18d261a8234fc6930d3d3dde0268f76804300fc0104edf80a23b7a753c0411d4d1b263648014812302fc0488f85812617fa7c1c3cb0b0e0e5c3304f81991e33dc0bd8d349ef719840848f7a9eff17dc118822f0cc23df625084a300613dee2fb85f501323b4a7bcc02d004a10227bbc0dd088a3dca7bac22301ba038c1448e8104ad3dce04980c09ee3160c2cd868504263d9a7b7c5890bee076412b4f6d89fa1a1a791c029080e3c8a7b5c15503613da60a581490d0d3d9e341868502ae0bf27b2c3ff08cd0086033802103b13d8e65081891a0d3d866648c8302f6330266bccd71a92063c6b94f5f803a007c0b84f5d8b02189c33b8f5c9c0f381c3fc4f5d83ba16a2706c6630c121a6e345869a9c0f14d44394d559c1a35541728e069eb705ec6014f59807a00fc7374e619cc20e027abc21f1d811ece10f87b29eab0bc47a9cd4319a2063c6b64f51846a17fa3b8c7bf0ee13d3e2a986a89e9b327c0bd8d6e9e971f7c36a837e9e93076c1434f4780d606c27a2c2b10cc13d0e1538327053e226c348821f06b60c127a0cf3706f93cfe15082f105d13cf639487429cf339e432a47238fc61c8a79dc1f518913cb679680609e73018479680a69e6f1cf43a54f3589fa13923d2c7bf0f493cce450851511451bbe02287cf0dde02e2798c6950d2e09e41b945a78c46169a36dc7cb0db60182797c6630c1215fc16d82d9037e0c9c2c9869b0f461f343ec47c38fae1f0c32a48ab886a133445546f98fa21be2796c6e50db12ca628a851f0a362ca25a7cf2d0a7a14fc2a08b4e9e5b3cb45b0855117253cb62a98557168d3cae5a8855d17093ca65c5854516ad3c9e2a3854b16892cae7938b2b167a14645bb4b2b8a22144c5954f27973a2cdc2928b6c9e4b052c0984f23879611aa399c7cd0e653c8633587c58f9a1f1432a47838f961e0a469c7cf0ddd1b963e886e4917f144445f48d191a6234403f4f1f80c2071438986d89e3b039c0d84f1b8a3626e236ec0610dba1e1238ac7cb0e293c6606e807e9e2f39841bf417582ae01fa0b9c175004a05ca78acba5139e145c5d94f0f86123c3c2874f1381ce06bc03d848e9e230abc1568eda9dc71a5431b8ee29e1f1d1c3aa87909e1b1a5431786bc9e0719e478146af8d1e15041a686ae8efb1f343be47738f3e1dca2f1c61d0aa619c42f14f0b81d201fa784c7550e8d3c1e39a87ab8f7e1eaa355c68d0d56193c1824f058e7a1f4a760c691068e3b02781c12705d93c062de86429dff0fbc03f470b8f9e1c2a77ec6dd00c11cee3cb873a8fab187435446d18da21f5277dc4710c893be632f84be8f0f1f8c3c34ef78d1a1aba77ac07700f606a2779c3831de31f543eb874c8f3b19cc35646d38da61e72777c0ff026d3bb624e849f00613bae203840500613ba6346866f0c461aaa2d5c5810b553b9e2c28631078a16e2772c3ff1d993b8e1b586bc9dc3083c104859a9dbf16142c481ea8bc7178c354478f8da61e3a76ec7d70f113b6e20184010061123624687889db300b40b84399812e0e6408380309daf0cfc30a82549dab1ea43f34ed38b0e16240184ed18ce21574354476b8f7e1daa767c1ad0f6d3b3630b8e9a9d971874764c68d0d553b1e2c1860d0b353b160dd81f09d7f160c3088e9a8fc33afc3f047278e4e1ea63e687a89d87038414e4ec1854a0c12354c68d0d513afe3f187d28e531efc3944ebd83d218cc0f646dd8f6a1b7275dc38f07913ae601f8209036a076275bc0e503613ad6028820b04e607a207ec0fd01f61982759c2a706393ac61f2844909153abe32f84e49d5b13543304eab9d5636b41038dba9d57080c1028dc8894b041c25a84a49d5300f40a7807e8b5f16142d785fe9d4f160c2c383ae9d3b3a746f583d71bf137966f283d1079e379a6f2cdef07ae3792752c60f0ba13a8e61083d118453a867508df3079e37aa750c3d507b6379274fc453072a0f1a74ec3df07b6379a74dc697044e17fa74cc3ff0bfd3a5e07c811c9d2b0db431b83709d2703e40a7811c89c313843304e9187ca111c2474e8f80a60fa403f4e059c0a18fc6fd4e8d9b721adc6de4e8b815e3a2630b82549d0f0c440b74e8581be069a389c7d10e253a061048e809d07054c0d74e8180a206d40f64e7f84e639f6028820b03dd39ee1f9807e9cf31f143e687409cef01cc28349d393a62ea273ac63908d51cf63f1873c891b1b443f24487890e01dc24649d38a2e274a739c68d06c618ac10f86af1cca0c22738c2f1070139be15382dc8b33160c2cc47538fda0e0c36ac6d50ea539b61f686829cd705ac1864799835a1e620d1c127034539a60eb8e678b060eac2d04e658fca1cfe3eb873e8f670a8c18245e38bc61f943eb87b29cc71a3c0b583089cc31d2c0d6c7e30fc106ae0d580730359) (q (ReplayFast.packedGroup 6 0x234c05b854d0d55419603e8075091d3c4e1f983f10d053906787877d1c82417c78946ef810a1bba720cf0f1c82390c7e8ce030aea37ea721c0e51fa20a72720ce430aea3902831c0df1ed5418607e811e9e273c4c6de505f81d2123c82ec07d05393bc67388ef120b7181433383370d3541662f485fd04a9415e30a86a4a0ab106421085fea0a707fc01b804702763bf2828c4b50cc1413e22580c2a09b0414044831502ed411608286608dff03bc08846eb8372076202fc2cd0239017610481e88013017402d805f03861c6437f86eb021e002404f400b80ba016c005800f2089412e03a85d0a093131c283504781f2047a822c09f20160442821c0f102f60442819d03301451e5637a8794a083112c247503f811202ba81ec09502e140ee0f190398dc21c4281bc7190dfd40d604080b9014240ce37286f0a06318442ff823b0b351c2e039848e8d57020405d416d8106027c0b6870b0dc5030604380d7018119463a6874b0e7e06b4355464b8c961944817cec91cca0c12816c21103b140667759018a0570a8417882bea053147c291897e9dff010477f40119dfa01843828769025a00441dd464f8c9e0c12813c0cd1b69409604280b8a047033c6674f7d895e0442798c0db04f23cc40484ed59efa139a2c0c66f1dd23b542c0426b843e09aa3e4c3e30f9140860d981c29f630a9c18fc3231f620c7a80fc151024540761138320a037036406247038df21c0a80cc6310bfd405e0448170a02b023c0b85013831e3352808c66d05e20a8408682c0a0030d44800500f85763272806c3210be61af2805c6e90df940261518329060d401e039829ca00b08ac19250039dfa3ffa800c1270cf23fda7ffc78509ed3ff630a833f0d413fee33886ac9ff303fc0994ff785e20a841754af982e635c2579caf908de2bca7fac1ab02e635fa7f9c36d0d792afe3368abf15513fc631883c50b612afe3348abe9fdf0da43ce4fed8bc20c323d3c361043e1e9a7f5c22305153fa611185fe9fcf18dc1b586c29fcb075c16e4e71866e39c27f1c3150cc13f8604380309fbf05140984fdd83ae166a783c67703ba3d7478382e8846308c41904fdb8bfa096221ec3fd016a18b421e4fd9854a0c1a7ebc14b026929861b3835d14c13f561ff856a9fa701d47e8c07903513f3e03b81ae9f9b17842874fcb893612fa7e4c3a509793f1e0ad83069f8b0a9c16c4fc3862205ca7e0c24d0bfd3efe0a381309f7b1be436b4fbb83ae3ee630885a09f6f0c441b84fb5844e0c727d9c2a70cc13ec6115837495c72b74571851712b53ebe1138eb29f5b172c7454fab87260eb27d4c62f0d753e9e0d58de28fc31f8434d4fa58c6616c27d1c38f078d3e8634d8f05060d17362e686831f3f18bc1f383f50b613e7624d84bc9f370c3c1b84f99841e07a27cbc14f05f93e5607e82c702393e4e1cf874900c13e4630685989f1f023c05f4f8d81fe3e2e0a481309f13086c2e84f75842e0bf27b7c14f0239031e04780c69e7303f408e4f2f83ae0b5a791c08f01813c3e31b86ba8d8318dc3604e8b8c1e0eac2cc4e6b85461f123f1c6130d411f5e309869e8fa3183434f47cf843217423e6c0ff02611df631a86ba8edf1dbc3be84d08f97036c06244638be2118a3e4c38f07951b2636486ce8f8f00cc79c47bf8d163cba3dec6911e1d178e34685e28123013404847b585363dd23d9c5831edd1ec600e8f228f5f00ec74547a78d2239aa2d3c6910f6516062c085a68f43052417e479d8d1a1e72252c4d509490c2634883088b2315fc2c8410f806a043a0e2c0370389071e01b81c6838700dc0e143a180720e821cfc039073d028e01980a2814b00cc052409f8066027a050c0330141029e01980a6825b011c096412b808e04aa094c0470251044e01a8112816f011405b40bb808a02ea05cc0450171078602481e083c701240f141df8092077a08ac03502290e8e01c83a2839300dc0e441e580920792088c03502210ef602583bc877f012c1df43bb80960eea1e0c04b07811ab634686ac8b5316042d4479f8fae1e823b2c7e30f4d1cbe3f1872e8e1b1f8c38647178f6a1c5a374c7b50dd11bd63da86f48ec71ed43b2475b8f961d6a37dc7cb0df51d563e587628e6f1d5439b47818f3e1e02387c79f0e1d1e8e3df87bc8e5b1f34396475f8f9a1e8a3a4c7490ebd1e5e3a487b08ef71d243bd47698e921da23c9c7970f5d1c7e3cb871e8e331e5c38c46cb8fa21b2a3acc7d10f251c6e3e887588d931f3c36446e18f9e1c6a32ac7c90ca91b7e3e3865480c31b8403046d98dbe018236bc6d900c11b3e36b8060802b1b3c00a46cd8d9a0052365c6cb00291d1e3a387550fda1ac27c3c55b06ca05ac18386530d1a0c242f0864f0bb61ac43c4c7e50fae1e2428743058d220c12186c69106190c1e348830686171a4418546b18d1a1ac2287c68f0a1d164e2bf85929ee701347b94f25809e3c92762c0511d893af60288ebc9dc3160c7704ebb80a63aea76bc2271dad3bbe0278eee9da318a47684eb38d2e3aca74fc0531d3d3a4e01e8e929d2f00f474b41e980a207a20f5c05103d507b602881ec83e301440f843cb80a60f2a1e4c05307910f1e02983c6879b014c1e646bf8d2a1afa35ec6950d791b0634a86c08d771a5435d46c38d2a1b0a0f7c05103dd0c9634b83248d471a4c35140af8076) (ReplayFast.packedGroup 6 0xde42c087370cde3ba43f387e50e7e1e7c55f85290956164473589708f3f26945808bb11551160680f8bdb0b06161c31f8c2307e20ec460f84b30b0226845538c690496436a2c0c5850b7a163c4d18c11049631a2234c245047e31a486d8590871b0c9c61285790ae6308c2c085170a522dac1c6834d15f90e3630e8c23184a0c9c32d865d0b06161c77b879f0fd20bbc3d186890b7643441f9838d0c82048c1d8824b0c062f6c60f84691821160661285850b0230ac34482ef103225c439b834d0c461e7a40cc5830b0a18743cf834d12de16f44b6479f9cc23bda2c8c5830b0a250c4a085bd127d16062c185850cfa43441f981230ba22f6c10a84af21b624da160c5830b0a0b044ea894713a2276430d866b0b7a16044d4851113811606301865b185619ec61284bd0af20e74320879f0b210b0628b8529058216ec2c088150cfe31a412582451822305440c84bb0d92436c611863f158520662c18c1f0b1e2e9a40ac65b0d1230942bc8c23097a12fc74986c90e9f300c0c18bc08d930fac071841f092116062c1858516fa2e042de8b7e858314a42f6865b0bee160c2c28c2b071a19ec1228c25182a15e42b98c23184e0fcc07185d10922123c107841f089e304c25e8bd30512098c53d415f8b06161403480670ba103d619f83410c2a426463e815f01e9070655c81c082bf160c2c2807100de00ec2e88bd081eb0b04193874f02be07041c680f4838303940e0438d98562f0486881830312300c74b8bda82c317dc12b87b300ea01e410a81b11855057e160874f064e091407a838d182a305c1bc8ab702c2057c865438d81be07067a381658362058e868868882c30d3486b415f8b0a057c58a8a95111e224c58b8b090c461604774866b05ee0bd4301816102ca1fa43d287a30b22164c320864307ae0e2c0e0415f8d1a15f42c2816702c6057c5cd88c9119a2abc5cc861d0c060a8c33582f705ea19bc77487e90fce1e943d187c50b22164c3208643071a0f5c0e0c1c101aa1b2207ac68d0afa160c2c289c5138624f440a881912d6271c3378623054619ac1a686031d921fa43f387e50fda1e943d187c50e7e1b542c885930c82190c1c69009060a0e041eb81fd0382035407a822105ee1b22753c4a90b211d3e2c285bb0e9e1a241a68ab70b1a3d1c634824b048a160c2c38c11182a163c60f83ed07623a9c25d841f21b6308c31f8aba98bb30d42c78c5c9e8f03947b54c699782060c0c48c03216a2f6a2c6c9c50b7a271a160c3270cfa0b0455c8c2b0e9e0d342c64bd18bea160c2c2804111c2237c472842d0b7a228c5e8841318d12ae686c81531e8d1d3e2c18585162a2c4c2de8b168b1b0bbc2c28bc107021d343a5873f035a3ba458a8ab9138a060c80442c185de0c9c2c2803b049643648718c2b156e30441c0858d0e9e1d343a5872d0e7e06b47748b151572271415182c1176305fc8044ab78b0616145898ab713862ec477487e50e7e40240b38b96a1c7160c2c2834d162a2c4c58b85bd1855438619f8370a1bf17447b350dd84260762795c6a7169e3caa86dcc1718220aec5ed4c7d8c2a1a7a5ffcc6f18fa13345ff50d981ca3a0a86bc3531591426619f909912d628140d58173180643360ae8b08a1331854866909913954336866816702b628c286ac0f921a7022476950d18b061614867c07b00f21742072c07501ca037c3d950cd867e06ac865c173180543261f990c781d2123a36ec6dd09e943160dd82b0a1873ae4860c6110b3142fe07b811ca17b0e3c1d850bb841a07b285cc0f7028a04ca7ccc5b91f3216c2533c47708e6299a85bc61704b542d60a88e96a16703947b550b18932143a857c6731d9142b619b8e0ca157126c33050a9805607a2720c2011c81429e6da8ddb06f23712852c1271a9d428e0a48134a1430f142724f4f8ce23d3a496c92d12552ed61fc843a925b2ed4496909f867e415a84ec3531d913b4676485db060939b61da83ef1cd915761dc8ed10aba1fa484dc77108754266362869ea12f187430384770c81425630983410d4939a630b8e6883470da40d15093824e354a3cfc79f0f7142460aa8f1ca11f097412c81cd045200c2846c5bd0b213f7633383310d353b3e76786a8976b14bc28a892893a70eac26147ad8c223f7239bc9d317690bb63d6873705d93b56243849101ba11aa097c02b004a04bc76a41c38576070a845c1332113040c0808660a10f021c06b80af018202fc842c3ff0c7229b2841d0790d9d10be2dc85d0884f10bc2f48426a1030ab411783228e030f3c1c581110e020e7a83fc7190eb941f61418a6ca0f716940f050798dc2077c12f80be8b2b165420e83ae9d330fcc24845ad87d216b47528e9907911c263b4870888d3042c15d84b109820b6c553446388c611a283bc62f0d8539060248037036639040f086e10e221b3c2e181c4a0671d2437640b7810240cc05b507581d21242839c0e3091d41c682a8490a00f01e4803506f8dca028a836c6350bfd41ae7b58e830d0d41a610b829ca0cf0fa41e64f658c6a3d9253ec5e50be210aa536c6171fd105b6284816c8e031d243804a6b94d614f42a28a6c94d729f429f8a6a8d5706ac3554f1f8e7a3c4e3a583808d571aac7e84e41806e17042de8f1e8d57390414b82930efa121c2058e031e26123c06e80e319be32bc04080a30dc6))) (q (ReplayFast.packedGroup 6 0x106c12b45d396ea18145bb8b29154a180c5b89135067e2bfc15183270ba617541a6902f060a19bc3388f0916e62d943f685cb1fe244727a0c3491e82436221ec55908791a861a086a0a2bf449c5b4515d84460a1a817c5d30baa40ba88ecb431dee155c5b44175842e05d2819c3ad223a0ec2382c3db0b1e02bc205812d874641fc8ab40a781a6103c1d19033014d004625c866080071334079812c8003004400180010e0a04b28adc02b02654566023813d0db5455e0fd858f038b06cc0e2515581ba113c79151538c7211927bec0f1028205fc7be5151840e453e0a186da8eb7050c27d400780721d6c36d8007073d453606d8f8e801717cc2fe846a8013002c0044115857604528a5c4132069452601183aca28f17942f98254a283449c8a04e7b843239ea04ac097012a17fa8a2c0e709210976071825ca2870aa40185141937e267429389b680bb06d402e4fb38d2e3eca89fc2a905563baa89ec0db012144ee1498642a273161c2c2865b09ca44de1f283c8a26b183435251338fda3bda898c7e50e7e3f62897c617084944b678685d0834715840d1508d8b0e160c1d847998c064232387c7d50f3215ea0d1cfef03461c3c3f55127a24e144428b8515134d44ae4db8b690a6a2e72894c0ab04520262094c0ef0251449e89389c90a36267a893c5230a3a2dda37fc1390dfd449628489aaa2470f1c87a83caa24310440c4911f8102447a733c60f1ccd447e06580a0a23b183c2cd40138026071288dc1b303bd446682a80aea22f007c00c815107e201fa88ac3e700fd43c604290f0a2270364880504588960f1a27ccefd0f0a13e212ec41f015d041e083904484a7094c2f5825c8e1304b438483bea21b05ec886511187de0ec2887c38f07c60eb2244c41f09111e561f685068acb033c21b85750a1202e43ca8564a21b020c050510b8ace4372381c21b00fd04a609c87030251442604080cb0171441e04380d7015d3a3e10a8e8ea20b03dc099510381121eba880c019003e01fa87fc017003a01fa162c2c50cc143f620980a0a1f70e441d750f980960e2c7c950f7858a076287ac6310b653dbe1688f6e9d27041c0bb408d85a23a4a045c08b011a17fa875c4dd21d543ce0678cd0a1e310d405c50ef831e409261bc035186d25b64b6893f0662273a876c38b0b4a0ef2051c081081e028a875c14b1ff143a601d80df00fd439e22284510bfd43961f88490a1c70f3c1c583bb073e1c6c3b050dd8c6a1b0a5eec46307fe118453e863917b9436619483490b4d435e2b38fe6a1ab159c3be4b2b8ce60d4c1788f171d912ca61a0905688bb2cac594845d0a6a14c44be445d9652267429b8b2688ab115422e85fea1a709c413e85fea19703c40bf84b30e0142fe07882bb021d078e38f81e2a16b116c1e34e7780ee39da84cc1f50366071a816c49b09fa1302381c7030221000e3b18efd00060eea73dc0e91cf503d630a80f50d493d1e12a825b01c202ba79dc5f70b06162461a80af00ea03840ec82549cd7023c769458d8b1a270a62ccaa721a530d62fb8e6a97c30134031828d05392c065808c3518b20af45f04e6b84b62e0412c4c558c7e308a61ec2b9027e043a094c0ef02512ade55b8f3b187930fe15e9020986f3bf437e811097c7035c5eec087017d2f4601f803b04b52dfe2fb865d0b06162412c825502c22dfa5d8c083013d2e062c1858920592dfe16c81d896fb051407b811e962b05340d84b0196022f8c15b8bdc96030ae415d8c36958705347424abf80f207440914ab9982e30641bd8c14956f08040fd8c309553036c13c829c954f007403180ae94f70b4c44949a3810e030a4b7c96f18aa07dc624496f840a07ec61f457d87ce15f2095c705025523360a381a681cb01ac07248c9828a42fa449c5830b124372447c025015d20662c78c1e902b012c0238bf88fef009408e47f38cb616142c384e909ce111c1e447b38b0a16240f6479f8b06162410a81d88f27085412b45818f261b622bec5850b0e136c1e5447b8fea1fdc03f44698fe21fcc03f438d85ca2fb20b0c03d21a903d630a85f501ea010401d806b00da10b40d8804100e216142c1806f0ba200ec01f8c1f18222f0420988a50b1e30aa07ac16101e90b060a781228383160c2c2857d1349058630a8341067e1a7c36281c1064e196c2c1858505820e342c0847b184611a425e83eb0d921e7c61587cf02c11e7e61285730b76205434482ef103111a623d8c23094e160c2c285870cfe19ec28184fd182e30ac1e58c2100960f542348c15052e1e7c28b8c6904961b246088c1f0b1e2ac41788ada8f3f081c2c882f70f3e092c36480e31822307c24880370b1e102c3a4c0610e920e8a3cfcbc10f661f1c03a840b092111a62fa824508d241d425d842c88f716142c3847708fa11ec2bc8c250cfe19ec28184fd182e30ac1e582070c7e308460a804b048a31a45e0859105ee1f1a2c0c1c10b0a161c39b879f183a160423685750af2309c612867b0a0613f461583cb1842169460985ed0bea15c41b9828108c91e7e1a689710a2e2c322c0c1c118463ba43f587ed0da61b541c0838305de0a3c2c084ed09fa15ec2a08547170d160632d84bd0d121b242dd8160871b0e34160457d934616f44d044ab934a14444de438d8d1a15f42c18585071a19fc33d901f182e30ac5ed8469182a) (q (ReplayFast.packedGroup 6 0x3bee1498efaa28b3bd48a2521f889a17fa90ec4fd0ad5402e80586fea437023c0bc470387e61c0a90cc547242f19c43ea521586ae45aa84ec6732139484e24d84fd09cd48461789160887f1dc421f520f86b225d2906d089026145fe1f68041009a036c0ba50f7855e0c92841c7a30e8519360778c3686cb0d9432643a187b60e82117c22f22fd15960cb8564825f01940974b418c0a2d023c8c1b921ed1e2e02490828bbf343c0c48caa86171e2c3c887c51e12177c1854e958d763a5435f518b80ba462a905c35b13c9183630691c4a413187c2398640a40f186c3205205843e0c1277dc6071df50afe19482bea3eb0cac8fa520386560ca44a25201871e0eba7f6c73f1dba3fb284cc4730c892ed623b86070c891b362378bb48b3300dc3669098882b19042cc8414823712f425f83a902353fb67f6850ea3ff17c421651fd82b628d28fdc18d19412c86239847716412a7623b8a9c9fd31a4c7f451f987da130a08dc11b00fd460611191809f0f0e7426146a18c2a1a82732c6391fd519367c38e650c99176678487ed0e8a1e3c24c85530d6217642874d39824e34e28fbcfbd022547d60b38fd8a3e718e414451f18c52155c35842338466090c2ff4fe98c723fa28f7c167146114d629a89c6a3db040409b5167804e459a8f5c5e514fa10b41f5848ea3d3085c75447aba11204da3bfc7ab0efd12362468f4ea3cf02540bb51e58d7a1afc31a856aa3bf17cc12c4aa18546175a516c55314592a7e5508a9e9577477c4b5832d13912a8655d84711541478e164866085bb00fc01e82dca3c315845c251dda3ba2a5419b8b18a3bf0ce41958b18a3ab037c7414ed1a3aa2a522ebc68d0bad1d06195834702b63c7a32ac7411da1175e2eb86550f8a3c24768c7e71da1175e2ef85d6a3b7476c8ef85630ab62d428efcb9f0ab22d828eec32d06522af28edca431462155c50e505d80ee41728ecc15d1afd475619491d4a3af1d0486c51d5865624f28e9c15b1afd47461138324862f0c5c2ff4a5586aa29528e7c15b1add469604a91a4a39b061c64a472f8e5e1d2a8e5c62f0b613fa630a80f51fd14636149918ca3930fb41da51c78526188432251c5808200fc2d051c386a20e128e0c351070146c60ad91b0a37f05ac0ad89c0a37b16ec1778688a377183c21443a18b1e0e828dcc3df0db516662dd839d0b310f661ec84f8a36f014402985b8a36b17f412b51a38526468a2cec60f0b3946ce30f8642911f01cc4474f4581fa0482017c02d005e3d128d8c3471fb10c2610f8349061146be0448176a35b0ec4213508186f6375a716c16714711c9e1a48e2c8b5309a439385a88d9b1c643664d2785524202691c62f0b651ede6938d228e471edc391826aa103089484051ab88ce46462f485fd04b5447611183ad0c2e088c2c18fbb03ae44721d6c5830c223eec8c883ac9e3f3c7c7ec51a9807e00ec129430982b60c248d151a782b605ac4df43098e9a1cfc18443ad9f761eb41f783ac9683181c3018b4094c70ffc21549e794c628241a489e6a34b041c0bc4a6386960d5453151a386aa0e0a0d2c0b50ab206928d0cdb91ad6064c6a04e4d99a635140ce8dd49a4f12bc2598e4c95d32ba41498a5a948f291c14989e69a47348c2568d26a33f371c6a1819d19a1467667b8d0f033a33028cdccab190606746475199829e411a8cbc227054e0cec1914faf86763eba77dc61f1df5108e20d84230bfd40161b59004a32b3d1c044825aa32712cc6945191872217fa8c7c3ed0761463631086429db300a476c518b8b36167c1f1838f0c1e0eb28c4cd0102fe35aa8c3c20d03d51d963b287b6a30b025c044842aa307041c0b8518184b2441c7f54eaf9d5e3c94275517f855a00ac19244978d1e125c3e147ab8f5616aa8bec353215d45ee1ac855b1ded45e604b817085d3087c15281dd05d209a4394c7290e6945de2dd8642a2eb428c09a814505b139e6152816b093239e47ec4ec18ce606b439e8ec90bb63b0289dc621227545ce30b842ca2e300c40299166a2df00bc1cb9166a2db08ac15381e7210307340de4f05805642023f0c32d043e38347828ec08f7b0cb434d87d30e7a0d343398ec10bb61f82326c55b02d63bdc35685db0bb219343de4f0185263c02015c027005605c28b5c62b05261d4c77b5169804e08947a347e18fc23b227e3c5bd1eb90cbe151832f1f8d41c607190708b5b083c2d650198b0a4062000c0470001458e2fc9162a1f30f3c87c4be180ce2f825bfc5e716fd40c62c190309eff1a5c7bf4f8380a63e0a053c3d7014d45461f09150a297032c8a5513b8c0a44ea2b2c0850ac93cee2f38f3a825f01b4097464b81ee3f7a2aec6290ab9175e2eb864aa2cf18bc7cc50af8c3a42ba001c13d00051d6e1f0875a822b04fc08a50bf827e42fa878c0cf21e143b61ed90ec8147033c0514c3f83ea30fa62cc03b18b140d60659034a0f707ec83d41c383fe070a7f7c54f1fdd40a628a90288b2b0fcc2ca5129880644a287bc21321ed40860fa902081cb179c0724c358bce30d2813c0cf204d408e06a9022894b0e4c2524923925a248a85ec3e32179268e06b89a2a2cb184c3524fa387c63e8a75dc3e31d75458e083809702f13d0619482931e81458619b82931e96416a8a1c2ab2285174e5ba860516ee180c5b887d10ba61b145bc511d94da) (ReplayFast.packedGroup 6 0x10aa5a4cf271e55132e6358c75086a31ba264cbff169213242658bf8969331b42678bfc968f120400080b1051a17b42fa8c2717b61b742338c23086e161475d8bdb0dba308c61381890aea2d1c5e040ff809e03fa5a3c65b168e22bc27580ff81fe48d236ec5830b0e0fac1d7841f0db91206000828d0cb6160c2c3848107d642341d784bf083e42447ff448183561202455c5830b0a1f3a240c001008a0a342fa85830bce161c5ed8c23019e22ac1f692470afa43ac1d784a71d4630845f6840b0856062c21a813901de30641228c1516921de42408c55205319ec6164b49806a160c2c486fb0db6044c0f981fd0566076460848ab800202c414685ed0bea196c2c188ab08ca12fc85e48ab9846309400088ab051a196c2c28ebb184210d4814923501fe13a45f684cd169244e493192610d1144e632d85830b0e12fc888502980023ffe5ed86dd83122f02000c28d0082160c2f3858724a203e436e80011ffe22ac7698161230a2f041d7818d07de306404686889157308c61280b10bda17d4027805320522fb423288ab18413ffe2fa85830bce161c0a68fff075e3a142154fff829a3f3a7fcc64b09d13f7e8c28170800303e489c92510b0616142c383eb075e107c0008ebb094e011432d927d1fbe30945e08c21098e13a401980cb031a0f4c4648c1905aa02346088c1703fe050c8014fdfa4fa30945e08c210196063460c870b24fa023460b814307a6129c74b8ff905aa2fb460884cd20a63ffa000c5830b0e0fac1d7841f24a210c4242927f088e3f7c58a8c251782308401980810196063460c808d02c6023460b814307a601142c285891d2e3fe416a8bed182213340ff86db00021bcc17280bb1826097c0f84fdf81f2196c7ef84e8a4ff2c546135139a11a01ec08f46dda4fe0a3494192510b0a1b7475d9139087249f461046dd87d6423425385830b0e0ebc29d9251008a02c402085ed0bea196c2fb85e70b0a11ac24280530f92131c2738145119201fc0f981a9184a2f042b980330196063460c808d05aa305c0a186dd07c230ac73d8256a27314ec89c9285168f2d1c5a8855514394a162b9927d18494a0e29d85f5051a494405885ed0bce1614233842b1d7631ac94185730aea31ca941cb1f0a422d42635c437087231aa814c65b009e014c2744fe1809a3f8259ed0292506145c2908b3ca50740a44e48513130d4a0615988c8971326fc295897c966f14b42978b36970b2e144d5852f171149fe7af8160a4fb053478e51bf809a46fa91dc5850b0e48ea91ac5890b0e00ec91a4edf841609d476f527b8bee179c12b52798a4e24f293bc2791f1d3ba6361925e983f197411f82d917010a360d58c1e83bf07e417281de85170a34938828a8ea71d4c7745241a4821a1293ac351068e282a939c52f15cd490e2c1858524861a12938c5850b12082c0f6526fa4a21a22936c0d9162949ae5f6818f17a549a61928342a37f00f42c48587011e03e40184e2d86220d0a62dd1bf1c5a2472621c5850b12300610781ec97e32fc460085a517f12fde62d8c4305ca2fda1c6cc17071a304a174c6770c4e0d6c1745265a4ca31aa931d2631841499e2fa85e70855499663b85a5188d498e60985a518552fa62598be899eb053c67a52618b0a162485d525f81ea1b1c0d58c2ca4bb0b44160525b903230aa92cc0f9202931366268c52a4af304460b82b718313d6e7ad8bda986707fc1018c32a4ab107c1d752538b0a161c26f83ca988b30c42c78c44a4a312ec9234f4b9e96383240cc81918213a3e10a8e8f249f0fd4217524d81ae01fa626cbdf09623132925c20f1dbd49262c18585209701dc825473985f21ce4810524787da423262bc63f18ad31566158c55182949162fa865b0b06179c2c383eb07da10ac25f83b2a4871a1c1fa87ce9cd703fc73552418b061614107923f8d0e48b61fa85d0a36f0fc4247518b9afe060c6574e5f9cbe344a78cc3f11e3145069169127228214a45b64e5f831232ba72ec511139538ce1ab82931c65172e30885cb0b35396e27e868299eb0b4417e489599e610e472d488d9cbe397421a8cf4900318d41ff846a8abb2234400889487f30fe42ae48018a2e20028b5c62f236d45a670085a51be1445619a916a9d1f00fc7474f3f8ce60d4c79f4fed8c22073c8b447298b96462a358d0d3012111061f28eb1091611042ff45db80a644522d5c39b1d221092136cf030e5209b2176c2ed0b5509a631382688bb3353c35b8d52846302fc7c78230861b154c24c85d91fda0c343f285db0d6148f63968654a4770f941e54495892a19c42eb52398cc61ef2857c35f215d48de302869a9e7b0d34327426986b63d5c0ee8f3d04d146661d384c2a2c3124c2874ef186a23bc2738c3511ce13f961a791609e5f0cec8cb82a71fca3cbc7349198a46b02240185233807e00f416d4f29969e3ca28c5c62f2396462c2d94e89844e0cec744503b836640ec810523182b6267a1f4c3e9079138e671c858f1c152d5e2a68b56a45f1b548e0522d8a5e45023cec3530f391dfe0b9903f044e0962327cef70d5a176c32747398e2e1ce2269c77f09a548ae30e8ef6a40f16f4903522985260cb41a48ef39de638320d2c35503490c2619583088b931f6c3d1913a8b0316042e45227890e37ea912c6c521a9118631a8460a4471184910c3e70795)))) (q (q (ReplayFast.packedGroup 6 0x42f492984be814b30ac02685f50bce029408d8c17040e07045ed8c1f0b7e00d409f842b01ae1324612924707da308c60a80d518aa30ac1ef80410b0a13f428287c900fe3084104804b24c61602264c4ed0d110706937811b98560294109889314f60b3c60c811b184a2f6c615865b097e12bc0c581c08237013402085f50b06179c2c383ed02ae0ebc926842a814b0134020865b0b06161c1f580dd211a0ebc0528213112601fc0ab811a814b305c1038585034e30841ea804b0b06161c1f583af081612045e080a524a22f6c60f86dd027e30541f0c0d10f8d02962c1858707d60ebc205908d094e12045e0865b184a12fc1f08143237e300c0c18083014a1b9c3c1875b09ee15cc2638c27089e15aa05dc0bb18590f0610d8ea881770a3405d81551e3a13220d3c44b1d7502ee14686830b060fbc2c28f890d0d000614680010176069c1e044c98bea179c2c1858707da0ebc831842a88ff10c42a591da878316142188ebb0b06161c61084350872308c61383eb090242341d78bc1094e102c88f86e70df61e0c1e09251184a0f4c3258bed099a04f427b43c1894e196c5ed84bf0dfe2fb426e856a8177000414680bb034e30841e085830b0e0f8c1d7840b217a161475d8053016217b42fa865b1846119c2be8c2507ba499c25f81610af2138c60143c18b06161c61083e3075e102c85e85851d76196c24084471782309c81a819d17da494c32584be834f0a340a2c1a7051a13242c1858724ce11fa05dc00101620a342f685f50b0616141db8145078202ec0d3846518ee264c4c885bd132914e609c864c81770edc1f780bb0196033429c848111562f1205dc5830b0e0fbc1d7840b076e02ec373911f034e14e61f780b10bda17d42328bcd168a20248748219041e14e46288263188d02ee1db80b10eb21dd405d80810a72069e07381a6817702c41db87750eb2160c2c383ef075e102c02280bb0de21b94050853909021bec2c385832222129c1f785850ba23e240f98215178e2f0c01b81150eaa2efc9288bce8a730fbc2f685f50bee11945e68809168a249c29c90e88eeb0fbc455475987de097c92586e3188e098c4558c508eab0f4c8a746e381ce13d686881ae8783160c2c2858718460fac240908d075e2f0420580330102032c05086e70dc6234c05d825f0782492c60982630f9e30521e0c6fb0eaa129c0228c2b07aa13d4612925117b61bfc5f683c1182e04fc10386da8783498461583d5076e498c1e084c7214513d61ea80450cb613b48a884bf182e29ec608820122b2192c5f6447f9dea0eba0a2c3b707a20004146814509ea11fa2dfc65b0b06161c1d983af07da12fa27ac5f5076e17b4058846d08ca0a342c185e70b0e13d421583af12ee0fb42088bcf0af2263a27ac4c9051911fe2fa85ed016211b423280cf008a160c2c28c0308fe03fc5f68991132620240b0923517b603b409c84f507da491c2538c3703e616fc2e88c2a89eb2f6c32d84bf184a12bc4c5447f819e11b42fa85830bce161c2158bc1075e020420880a107da1bb4612877b0af211fa0a2c5f5076e17b4058846d08ca051427a851513191bbe35b856e89eb17d41db85ed016211b423284f48a73083c14441458bea0edc2f680b108da11940a2816909eb03d44cb41698a3e26320a2c5f502b20edc2f680b108da11941e880cf0bee197423f877511a643c40a283270646258c0b5898c828b033c042847f0eea234c0cb87770dca028487787590ef21e0c37d85f50bda02c4236846502d2051460c8bc917ea037c46641458bea179c0a2842b12ed05160a284c981be069e5a281a6828b02c49358c251efa2f6c46480f721720514168811f098e305c253814309e905a62fa85830bce161c92883ed248e0ebc253842b0a7205a4831926b184e2f6c26e8111214604fc60b400181620a342f685f500021324601874f0902308c067817f17b64944612857907ba2c7420584e308ca308421a847f0eea234c878815d16a1138e06780b10bda17d42c28ebb0f9210c4233847f09c61dd493586ee963b120461180b10bda17d42c18587075e0f8c2328c2101ea2c72264c28d09922d325aacc8118ae31e25a6cb451f9e2d3258ec43516392d362fa85830bce161c1d7842b01ce3dac32d908d097e179c2fa85830b0e0ebc93e842a968b010432d85830b0e01ec03c806500e605548468b45075d2c8e28b8b84899302c414685ed0bea160c2c2858701be12042648ebb07c6119c1d7857d16991326000828d01be3dac2fa84810bda02c423284c901be2c8c5a6c1b10082196c03d807900ca42345a2c11b0cb60ea425f814d22020472591c0f5163b2d14591852316392d16290853716a913262648481181a05fc5618be6899316142188ebb008a033c21a8c0b099206140bf8c6517ca49446368579168a42342538c6d07ba053406f85830b0a2d346388bf918be050c27d87850ba207cc10a8efd006e30e25fcc21b22023dba5a6c0df0b762d1e7418688968b49441f783a924ba1a22264c5830b0e0ebc03d8e848903160c2c383eb24a90006058828d0bda17d42c2800109022d1c5fc808904ba119c75d84cb17f203fc32d8585051a17b42fa80b1011209742338ebb09d603d45a2906309912d162f685f50162119c5a2852316992fe614685f50cb6160c2f38587248a42341d784bf2122) (q (ReplayFast.packedGroup 6 0x14544e14055980600041ce85f70cba160c120811b048a496c60c8323030a02ec08c896c802b300c007803b019200041ce8583013a2f4c93580cd010a3054120811b1822496c938801500a648ec1f281a702ea0e344fd4015800230841c58c2b00aa016401c8c1324c606cc00a86cb0ed21c7487680b303c103b60078001073a160c2c28145184603b491a809d00a2014c5e980cd182a090408d925b24c623c2076c1451846003c07c80ed17a6033460a8241029903b6000800f028a308c07c8bdb09660e7432d84c301da032481f840b0282015c09e91551842309c2758701099e148c5b1414d80022f6c259839d0cb6130c2c182450236306492d818b134105160078059019205320a0c00f00b203240a081451846053606780d517a630548df824124ee08220a2c00f028203d4000839d0cb619742c1814501f22f6c26184b303c62dec4d3818b1832092c92d868105b6436c55541458b0a48d404e806900a2014c47d8bd324c603344558c148283003c000839d0282051404e8bd3019a3054120811b24b603d4601926b0b0629120a2c1411806003c000839d0cb6197408480f5028a07040f1814d2052496a0f1c001184a069c256923b16ce133461041c1819203d4000824b157e306488b8185184a12b44d341458cb6003c0a080250cba042406480f5003e300c000839d0b06129c25e8119222e05340a2824b14f63ae460c838d030a25720a2c0c9001e02bc205805b00b200041ce8c11028a091460a80cd17a604f4610838b073e1d5c92d8681041e0e3460981b320f105362c18f14828b0fc4064803b0bee1ebc60c811b02ea061461592570b210506601800f019217dc32e8c23019e03545e98c151dbe091460980f518320c8c0a08c1d05ce0c04565409d807616242c38fe0801f051406881c1029a069c91d800f189e2fcc0688c53099a30540648b1501a2032c5eb80c900020e7432d84c117be31344cd817b013a301c87184311e45003e0a681c1034e48ec0a280cb019200041ce85830b0a046c1d9800f24e23a0c5f68bd3184a30ac609926318420b9c2668c1d172a09e440c8f8f14f63d6c4d7400f8766051406580c9001e3b7c7418bd2801f0ecc0a6811b0382069c91d805700b60164064800107c23a0c6128c1324c630841c584cd077e1c243b3800f03c50f861d980c91d062fb21d9c14d0236070434441a78cb6069c274414d8382051406880cb01a60324000839d0cb619746118bfb17b231446398edf188e3a0c63082e5035e05342608be7183e0b6c2588c3b05762a420e0c1450382034c61180d1216631420e0c0c91ed60702146c001073a163c6228c5d05ca2fba0e0c3f1028a034406580c917a630540e0844f091d070609e811b1dbe498c6158c21009a2fb41f880c900020e7432d85830b0a309c27584cf172a231440c81750422307c0a88f18834f0f943f9414583562f020a0c08704f202fa09ec44b0b0a161c89b411b87e622aa08bc96f04822ada07bc0db24ed02ee4d08f1b139d0296208911e80030a340a2800081370b8c0944001851a02ec0008bd3014a160c2c3809b2222196c33d84be814b160c2c3809b07de0ebc888804d008217d42f3858924a230940528c2308560f7406b8087006203dc08b811917da3bfc3cf813d03e6086c10782191822305c6098c15006e0b940d980d50f1502962c38583013646fc6019251184a0fbc1d7840b0b0a12040d3867d11562f042e88c21182e30540c181f300960f4c0a183e08137013404d83eb01ba046c05291e924dd0296052809b023630ac1f5908d0cb619745ed84bf0dba45fc86d82db0b21046e24084ae813730ac0528c11040200dc2c2858918460f7c08d9251184a026c60a8c55099203540a0871522b22fb485d8c13250240820a0c0d50ef2494461285790906102c20891071781026e08d92510d12046c02685870b120104611809b01a62f04043803101ee2fb49288c250af23b7c06d865b0b0a085c75483e31842498c27484cd1719026e0528c111dbe304c0d980db0236494461291bf1856308c1ef8201006e013402085890b0e026c5e08087006203dc5f6813d0f160b9c1728c1d182e09e4834409b982601249288c251856308c1ef8c11040200dc2c1858703823bf43c28141182e026c1d984a70af21d6a04dc09b24cd050604d85f7042e3aa41f19263028233d485b41c1a4a230940a1813d182e2fb410b8ea907c6498c0a083a916f9050660185850822060c4c1411b9856308c1ef8bdb02362f0406984e3038204fc0a08c1722fe30920e0c0a518223b7c60981b3009230ac10080370082160c2c386d70dca1be427b8c03221a070482144f79dbe304c06d804d011e39ac5f6878b05ce49dc60e44e3823612be052927a8383129c20583b282372f6c08d813f0282305c33f8c24823701342c385890082021c01880ed17b6308c61580a51822080432d85830382035460a8edf182606cc5f1825f04f208247358c0302fe12bc08786f70dc241ec08d8c20895f2f6c60882bd048a3062104cc1d18223b7c60981b3010e035c5ed8bed05ce091483c8c190e2230fa0e0cc2b014a3044100803718460f7c0e08efd0f0a1b5c37c804d0b0e16240208087006203b45ed8209248e129c089867f21b508265ed83df184a15e425784fa8383196c2c1804b008e30845f6811b87c6) (ReplayFast.packedGroup 6 0x11a60b3884a87830434035806f06820a748d442dd821a01b4035806f00e211a4426851710950a4601f80410b3907860f0851f0a56232a0f0cf33008201ac01d8071084e123c0e1c3ff22e5070647981c3114d043616e8291008204347dd81df03820f0444088fd11ea226c339917d0afe19a415281e0878304340ef82dd0522199427b83c111321ef443f43c1821a0a440ef822305ba129c1e087d3035a45f470343c18cca00ec01f92370a620c9c19690b711050706086834103810ac678b8ef6821b0f04086860905ba19a4148803b007e010411184a90562125c19b8617084e1a6c12b846d0fb60a3c3d185910c3a19122c8c2dd0a362352254c10d0a620b7224bc2910562229c82d87d3035a45f443742b58c3a190a158c2dd0a362172086c2dd00da01ac0378071021a11ec294885e821b0f0408688fd11020b74334857f052219cc1a982a11d9607863f2849711ad043616e803d0082043430a869f0cf619f43db82f10ff214a443c410d8d260434319858505ba129c0368019003601bc03885b105fa1a2428384d70cc20784158410d8782162c16e806f00e21744086881d0a522382086c291007600fc0868869044618540f081c104ae2164193828f069a1d4a086c591021a0ca419a87fc821b1644148866f05ba0f04334810d11fa226c30185bd069a0a8c2eb86550ebe3a9a086c2910c4619bc16e83c10cd215fc036803b007e01bc17e810d0b7a21fc11186150d96095a086c2dd05221a3401e803f0082043468c8d311a5212a417882b50f8a21b41a68654821b0b74020810d0b7e0bc43fc45bf8966393a2c8c3c105ba01b403782fd03c200f402088fd110216f417891931c9d16060d6872a87830f0429c886087830a4401d803f0a7223cc111861d078223d40e08615064e095c1478b2b10f90f06148858120b50b76036806b00de01c416e85910c1a23441e088a50a26237a2c8c2dd007e01042c88fb911e91646036806b00de01c429c88df0a2a234229cc041007e3ee227dc0470a710b762c886dd05ba21e443b851310de0f0428a888085bb010401e902d09f60a44339864d05ba1f94354861d11c90b76020803d0986197c24982910ce615fc34685bf11d2198c70687c3064e0a8416e885e8b7f232c1e088a30a42205a27dc2910ce61a342df87e50dc213ec1e086e5114214b440746e58a26145c40146e18afe00f402086631c1a145419384c30926197c3e182dd054221722dfc291008200f4816864d0b7d1b7643985910dc21b7444246e183c2077c45e90ad10b51b76148803b007e088c45d861d0c0648e445e81c10c2a0d04193825710b61b2e1478b2a8b7f1e7414845918b220a442df8673008200f481687d3035a1b2c30e864d0d511b2e14886730fa606b446388e50a8e1b2a326c64d1186150446046cb86a61ab2326c5470aa6232a2dfc041007a40b43e981ad052221d443f861d1e9e21da2c8c7d3035a0a44439867311760d4c76545818fa606b48be887c878301ac01d804100e216fa148c2910782236c035803b008201c42c088a90b2224042dfc613084e078e0f1842c8b230a441e0851511d9160614883c111b6144c47645638afe3c8227dc8d70a2e207a27bc6010c1218148e288f287830f0441b883b0a2a210436287d70a2620c227acd0d195205ec6bc44e3832e063c6a744cd99b6064c66244c99b1e0af46df44c1807a01041f1923289630cb490143c18782010401e8019002e05c480283e38cbe130a1e0c3e30d8a0f04448889b0a2a222a1e0c3e300da01ac0d78041007a40b400c801702f20e341a583c102d6150c257cd710d6e35ea1e0c01900da04cc4608877024e0f0435b8d46890735c48098d46871b01b403581af003204cc01e803b07190f8e34a83e31e1d0e3640b8879071a230a1f1c06d00d606bc00c8041007a40b4099848107c62224849886c890301b403581af003204cc460909310ed0f8e020803d205a15ac00c801702f20f8c63e8b3c87c705ac036806b035e300c84243e19b2e37e42c78de68783152485243b38d8a0052148c291116a202c28b88b0873f1b146bf438d824e3e02148c2910a3a0a4428888168523203c29488ca8413185c12b41e387fe123a0f0c33f0381077e19d8f588387183c8e241c1844618545e841a7834e156c2b188ac834f20cc2ab883880c30e2c03090f90ed2129c82483ba8027163c00983a0828b03740a2416587c648020a6c0dd07ca41020a2c3e50896122a0a0c1c3206e42fa09ecebd1fd607a208dc35906962992076c6930d2e0d0a05dc4b70cc102ce28a8968801f159c8504003801e000c5f680c909e9003e0018bed01923dac0018bed01922d1a001c00301923dac064800f02ca000a02ac01f023900568a091272255003e00180c91d05000e0078001073a17d42f380031846033c5e98425220d000e0768c0301e6050434c800f0192196c32e8015003e042402a8c15019a2f4c05d80b307e60f04148800f028203b460180f3002a196c32e81090192009434c8055182a03345e980bb182202cc6218c130366000409e8c21071602bc205805b00b2305c1c681df20f21c7c38887570e0e40841cf80030566129c80f8c24816700041ce925b016502ee09e824b1832061405d844f018102ee610865b184e13ac26791248167160c059852f0a462e5a059c5831372))) (q (q (ReplayFast.packedGroup 6 0x1d7e00b8e7a8eb7005c8474759802e40623abc0171efd1d5600b8f7a8733005c1cc4753802e3c42395c0171dd51c7e00b8eda8e2b005c7764711802e3b4a018c017006101fe00b807e8a631c4420985308e2332d42068cb28e1340f412c47078cb63e1c00047038d2a1982380c57f0cd60a843e146fb8cb619643d541eb8c6e18bc0f546f7802e0fc478546f599be066c6a946f186ae4452009c20100251b960a89060861b19c418646e18cbe3aba2ccc0490b311936301864c84d3196413446dd8a2e2cda23fc6a708fd1b3e1a992748d9707d481d40078272001a086c2a702191a360fa911a8cd31a4473c4655812a05c22ccc1b30b3119462f891ea8c9b186c78042bf85460afa0d2c15d0349133e1a98ec0825717d48b1410f807243e2050c05117c1006e1a391f4800f03bc0874005881e001c37380a1000a003400d40b9833a04e407784cf017204aa311c6d10e7e0a8c7ee85d50609183619991b08c13005c1d5849f1dda3b6c055842c8b3b1b1c70141a7809a014c0d384630ada167446785c9116e147440d459d8b3a18242e4c49b0b9118263048515117d1826459852711b116760d3804d00a6175c2ce8065003e1a94193833f1652047430086090a2214a44094609916620d41b288868c03126c27e84be8baf17942f484648b93014c02784fd09d1069e2b7859d034e175c45785c9035f019403181ae8baf069c0328063035e175c2e488ac8baf069c2e4851710111726029804d1bee336c21a8df08b7f15e46fb459d91de237428b882488bf08e4126845e828306cc0a0445f88be115c2ff459189ba3f5a29cca05140214ac50445098f96117c89e44f781ba123a260c6290a9612641fe84d10af210ea254c43108fe476c29f8a38892f005c38144818a12060c208897c87772cf44db40b7853a097c05b40bb82a202ec83040b98dea1d8c05c800d077511a601980cb0d9d0e36057824901150e1e24d8f34869f0fc483a42b587ae0f7c72a4291806a00cc643426982a212dc83041e1893e05c20efc029005a05da086c33b05ad01be06e904e80d7185c11480ab04ad010652189f906be281201fc149241900f623b847115ed00ee00b807f02ea0864342401b8072103c1eb8f92802f005c0868041007a006c7dd884e803700ec086803d1092211c152803f00360cb430486631f4211a43f8403f8076043401e8849068e211a01ec01b002e010401f803d052621fc7dd87e111e500f61a4801b065a087c00b84f7007a383434d86490cca48143a1873d0f461d2c1bf82ef098222ec45c86210b2100fe086806b00de0a7401d801b002e010444c886d1f7646a4149834f112e0c9c779403d802e1f4c3ef873d0daa0c141bf829f05de48ca01dc1df002d006e00b803b00823eec47e803b021a214c149810d00d601bc14e803b11ea180c00d85bb007622040868853231a1ee43e0873f0daa00f417791c3108100f601d810d10a6005c01e803f05be3d0c919401b80762204037810d003607a442981e11202348c47c85bd03ba387a0e0c5c920b500666738e3104ce387a00bc01703c223fc01d8901021a215400c905b0fb61e8c89d8605238e23b42dd81e111fe00ec0868855052601ac037829d007e010423b86c7115238e414888f6802f043400b80190076214c41381c120b61f7c36a8e71108d005e00b8293038300ec47e8019066e14e44798e0d0fbe1b5441f8e7110fd01b60cd8d40802f070401d810d10a621041aa801700d602fc037829d003201b401e803f035e34046d88ccf1d1a36340ce82bb1a821e846d641c18032070482d87df0daa0cdc086806b00de0a74036803d007e06bc6808d8d05760e1a0e0c019066e043442888e504d207041aa883e84d30064178887e83833d2c29581c08033078443582691056005c086806b017e219c422829300de0a740368019035e333c746819d02623502134c10d108a20ac1aa806b10ce0a4c037829d00da06bc6d8403b821a01ac037829d23520d0401d4071843e09a201dc03b0d260434035801b00e21b1415a859d0b0a18bc7d48f0d06220c3c7cc84a91d22138474f849709021b941c6459d80761b14306806f00e2437a254c10d00d601bc14e806d035e209c41f82931b790ad601d86c50c1a043403780711ece0db4896403b83c201b4035803d007600fc41181b1056a33fc0c48c968783340416ec18919350ad60f082b5078221aa15ac1e100da01ac0d8810d10aa00f401f806f11fe0a741498ed71a02227415d8f4083c30434035806f053a0b743158357056a0a4c0f0821f23520c9c3288382892f00ec0208613085107860f083c105ba0ad4149810d00d601bc14e81e10c5600fc8d48ed7064e125c16e82b505260d5c086806b00de0a7442c87f500da01ac01e803b03623d8c1889188856b0434035806f053a078401f82b51dae226215ac2dd0c560ad443390d91e121fb446a86af11c90ad61e081e1856a0434035803f00de078414e84a91c1507860f088fd05260b7215ac1e111fa0b7414984a903c223f416e810d00d600f401f804100de0a741ab8d1f0b3a21a415e82bb06fe14e43a888f50f46180c71c82b48b3b00ec086806b00de0a7465b803d1a3e0b740f088fd1c661a9c01f836f1cde0c4440f817b1b01164601f8041238a167c30091768a63104471a44a98d4e1b1a24bcb2b10d9) (ReplayFast.packedGroup 6 0x334a1d1c051041601fa0e3cd3d1a7e35240d9858f081a071c83f83a28f2b403c64b46ff991e327417c8c988993132415c82bb1b210a4637f8291198233dc6438d03117e344237fc0cf1981029623688cd0f2a1bfc37e86e911d2235c64e80a519a123a666e80a519591e5623688cd0f2a3312472cd3d1a860adc6a2489f88ee11cc44f46f58dea378a46dc8db19f501160228cc491c334046ce8dbb03f6230209fc8d1148104e609f81391a85029e09d80048103163c05340079a16329c00380811a9520d6026883491bf0324466804d00fd237671f83db1c69236e67b818f198123566858e9d1a0633dc6438d111a1204ec46a48d98d7a15b217cc2e505f1235e1ef820709f52356103800488eb11f423c8475163d234e64d80d31b69233e3958e74919b233c46648d188ee11cc50648cf81a6033c64148cd994e032c66c48cb8e2a130c084885a918f35fc66f818f1aa523166858cc11a1e159467d48c3a0a210b2460cdb51b7635041ef84fa833b352c0ce8df68f2b011401a8c8f1aa2350c890813f0f2922fe05283df008e04ec1038f2c917b43942ed8801091d22ee87f8178800f00d46688cd9198a337409f8047000e081c1ef8fbc9173013406b807e916f409c8118ce2916b333c6a0819d1b7119a633c866891673a54458856a83c7078c24848b18c6a3fca457cd25197233a40408d5c915b37641bd8dca8eeb1a5431780950ee908b61168f850511207e533881f14d122ae0668cd8915303ac03f48a781aa37e2004ccad01a20022452c6c9098900266cd8d51195a07f400484fa914706f438a487587aa13ea1cbcfa3078e0e5c2614469808a21d437988d30db611a401c8c8a90eb40948848c848103020443a48a1991e328c1ed84fa8b87170c0e4489d8e0e1b1c34485050c02226e34a908a9133038c248416d81e6064c0b648979a2213ec6a8487f8a2a14bc4e045478a8e14f44e0479590fe1b9a0aac1550f29224e34a86930d8d222e34a86930d8e222c2ba8c7e9123150c5ab488b8d2a1a4c3638c7a91130b2c05d4887859a1982442c885110e08140fb8e22910f221470d81fb1c5522160fc82070406387a441c1fb040e367a440c2b9057a383a43fc207237121f60be8181190d21e67a68d0490ef120c0ca81911989138e48986ab1231133643b84e3099921de6648d35033a35ea39ccc99190e323c64e8c9702720b940fc82bb0e7110e6064807300ee32646418cab194a0a4464d8c87191e328c02483cf087207dc09c80608107020c0408cc890eb402c04f48739ace357467c8d63192234dc09f8413219521be2598413031225e23c8c4390f2110de21b8411081a32ea21bce59082632fa219c88d086e10cc678486da00e141a435c98510d3144c4de48678e563fa2430c5411355217e36286a090b30a9c4b58969054e21644b98513212a258242ec9650a2225aa42dc3a5006109b60ee855f077209b242cc2a712d60a9c05948558a2a254a429c94d12aa256c4a8895312b211cc3124851925224ac289892486c30fac248435b86b60d841ae892086b7240c1ad8906909b2134427c34b068e241a426c2a712120d444a4484b831a32ba3cec17f1a251e1e0b587870e7a3f3473147018a821e7433987010fc9125e38f8ecc82a7054c07384969093088c39ac5830c2217fa316c5230a3e260221fc0f9202d09b605a862d1e0609b439a85e1087d005e02680168f23032c05c46ed87d641d2244c5f50bda119221ac3eb09110e4e2cb87910cc2126c1c940a3879e0e2c21a80a3077a1da4376448b81d20fcc24545a786920ca42d3420f80ba083c3d7407d8ab201f2423c67912bd07b60dd81ec908b379c2098ca6908328f45ad8559173120fe0b38a069077316c50543ef80f604741f74837935a154c4db483581b601fa419c831122647bc5024831906243344b5483182b605ac4db4825902e20945218b930aaa2e7a415c051041e01fa310c6210c3e186c5384827830e343a412c82523c228c2412c55b1459208e6508dcd030e341a40fca8908e229ba237c47708de265240ec9c712fe11c44c74819807a2bcc58b403d807a2bc42398aec902f205c2a785490a862e2a40bc817147214f451748178a8e1504515480f807200dc0198cb090172d3c405447f88fe15042a78a1a80fb05ac6bd407980fa01e4283480b96923ca45cf480384fe3ddc2ff47fd866a2caa3fcc54f24551fd670a8e45057634aa3f9c1ab1ae11fc6151832906091fae33084bd073a00023c6d09b0f191f8e36287e28fb744c485747c980e60bf23e1c9cb13b211dc4c4420d83d2083410786848cdb3b840f444958cda0a8c24a47c19e1a48fc342440f9ad2103c649421b842a086c16d47bd8546158a1f7d1f9097d0e4e1f7839307611ede10b821304a505b60c1816c8f5f0b5c15481e88f4303bc61e479f81c608ec04591188eef032c5d843bb967a2cc420583bb0a6e1dda311c3531cc21e72198c3310c451e2e2c186608f0b18442cd478384220b5a260c6ad0f021dcc1dc84c08d5b15043f586ad0a821fac915867315c51dee32983068c93192491b45a787063cdc2d3477986a20e0a3b7c611044e0cec8cb81d71e5e4652312c675077218942a883fd09321dbc21d4777967a1b745ce4017802e3c622edc0170bb51dd600b91708ecf005c89f4763802e450a0bac01702e9)) (q (ReplayFast.packedGroup 6 0x42cc36285050cf61a5411f8247046a09141ca83cd00fa12ec05b85f50bda10b43618e7f0c5902de4448f3880fb1c1c52686b5048e140c33f90b3047e141444d8695046a17fc798867b072a0914527812d04e60dac14d8299236e01fc87f88df0046157443b840b016e204c404807d0fdd02de2668739016e3d82096c5050e0e226c859867f0a0619ec82f812d084e12d444b836c825b417c25390fb1cfe21d42ef89a1025a28ec2de8841099a2342096c12d1b2d293e083831123cd293633d8247046a0e5412290b30d8a141433f8503094e13b4361863720be29f444e829120be39f451e809b0bbe3d8c5268a3b0b7a15d44204a4d8a721b7452a89f89497160c25d805f0b41291611b82490bfd28f64bb853910a528ee5908b59164211c459c48dd8aca235c31f88dc9473179c2fb825880bf054407e805f017528be656818d1bad28b67d7817294571a5450dc0892305285689780ae890335f47008cad090237e2506ca010e2e062c504cdaf0c7e3742500cdd7031634424fac5e91fb523de7af807e814f17948ef40a58e2a23da003c9dd014e02946e888af0572001a4eec9dd0316063464349dd993e062468240958d2a02547bc8170935f1c5c0bf8d7c872b3e7c1ca49a78d2a46924bbc81d08de11cc4bb49a19a2232b40bd8d7c932b265468543e7a312240c484891700e2241a09cc885090604e47c091891ec63d84079826513b90f361f383cc933708e47e04047822a011c6da49959aee05ec653498b8296226a2b2cd7d1bf233742b28e009303054479c496f92b6077c1d7462da4c6496c5de862d1741028e000926317a6308c61080a3178125b60448e928b5f08f421188c0872b1a5469191cb072a16ba4adc617085503ae3b183428127109c204809301d643fa2e1c63f23110b7638b90a70b860de416e49518d2a38b435a831105b6478c04a8e9287a304544a886fe813737846568d511b920f446888189013525464428717214e254431f82dc92a31c5c09c8927831232b2490cdb906f2377a480c6cf13ea0d344ff48f7a33200c243dc63705111f76569847715c91dde23b8ae50a3e2b6227dc6db09f61b9c6468cfd0eee330a312ca51149e292c3128a4c8da723dc46987dd0da621ec541851f14d121ee535857a90e321ec239887091ff17a48da402f896a00bc1d745a78526169a47ec0310e2a0e6a393c29306521c9a1eac3db07aa394a264c4c919fe340c15b8d04857b23f415e8d2d0576385a47dc8fb1a1523f615e82b9056e345a47dcdc50576365a472c8e51a1523e65518ac1156a189455648f794ea2a045478625150d234e3339236857b384469282bd1c8d00ce01a80390066322a09cc11511a904a609c8cf70276340a023c0471bca37bc6f38ca71b8a352c1c58413040604ec7c9404b9b5a36c46a08ccf1a020b8c0cd8128808f012c0238d66914f2a7c2398a9c8523036c41a8299017e0314014809307961182052c0a5052105b66b98ca31bd205b46a440819b8637246c780811939045646980d501a2329a004c8a1001218fc08a8dc490eb233405380a51bf2371410386d8814f0a446854037806a00dc0198c888013366c6e48dbb1a220aec004400d894e3a7443a80a70c7e379c6538d4b01a200321b0c3611141029e75588d3014e36b243ace9d1b7637ac6568d51114e003223ac3f103c50d86755887508ea0d8245fcde10c7e376a450ceab0e2e36d44508c9a87a333746a8819b1bc10ad61e882b48b33342c6f38d771bde04e486545398a7239246af82e51c4914e629c8d5d05c2356229cc2e305ce3882079c2e305ce367a042cde719b2352c6e28d771ba237e46cb8def1b4e021407982b70b1e0e2c2cc419d833a336223ec0cf08fa43cc45f89ee860335dc6e88ddb060214e2388c1090e2100be2c3802e91eb3734479c1911add23c645586fe91df361467585651ca123b66a78d350aca3312474cd410c7e354237fc6ff0e2d23966d38dc51aee05046cb48e18c7e42042e148dd9ad6333c2b28db88dff3a7475586ff0db1235e6da8dc506f63742202c63508ce118c20283ca8093011c0244877a246118c2044483890621dc664819b1a691c5e38b8d0a916f0b8469f48ab915622da46ac87511c123061ce80010496094411e859b21f617fa44bc695061e198243ac8971bde352c68588751bf1225e31f8896915703544554205840a07f410187491c250036755800d0276170c6e290e5090e03742188cd12296467c0cd86b71b810036253804700721b6c373841321fa00347c943d787ae2372053cc9b1b66350474e80a71b690d8606480d106c2329a44bc89707a237ca450c46d01a623023a4d0c311090f5e1eb83df1c6d1cee50a847714751c5e680863f1a211bfe23688970c7e23022e1cdad0c7e372208acdb51d56352c6858df91b2e0aec08a86fd052e1c5c2e19052872b0e541e346ed806e163c1ed8748825b37e46f38e9d194e369c2c7841302591b6674e84fb1a95105e07486950dda123c20b906c8093012c0248d56800b00140ff8dc900af08046c7400588da3a74002805708f21b62002c46d1d3a225c46a8139114213ec0028d488db3325c6ca80d3000911e6069847d08f232b4651858f1671071e2368e9d1aa223940e341ff83fe081c6cd4045808e011217cc13b0db21cec37f82f9000a369245fcccd056e) (ReplayFast.packedGroup 6 0x37c02380b70bce17dc072808585aa095a041c48720e6185c023842d0bea02da01bc0350cfe00dc55c8695006a006401b80470182141425d867f0a0619ec79c80bb01fa017c15382a920b244bc3538aa701060f1c0ef88dc81071a9c47e808911b9011e1298a3900bd00de2828019006a19ec34a8c55016d006601a85030d2a1c1c01b802103560062010d065091e121c83980630c2e094c4fa8259085a06dc82883a503b20aac3ad40198cf619fc01a8503072e14143838019113600dc02386b50d2a020c01082d905be0f8c11d8422804302b430b80ab0d6a1c1c34a8085047600842ff842300fe100426181cb093e00c2042c6b50e0e1a5482c8ecd14da0db2041c67b0cfe00d428183970a0a1c1c44d8037008e0304353808309860ebc76c88dc81071a9c0de88dc808f129c4fa89dd022a256c4bb87171d560d8436c403783561414383801911361ad433d8503072e00d4362867f094e1a5401b8251047a03042d79071011617fc1f184c312a21274204840b11e246244d7863f0b3100de00c86b50e0e00d436285050cfe140c33d8695006e08e412685ff008e478c0e881cd093a127c25a8093091e121c031871e808f1c1c44d8129072e129c34a8e2d1d7200844428085008e41942478017090e102c0648033009210e4750808320de1b5a023c033084e011a01bc5050e0e006444d86b50a060e5c01a867f0cf6129c47f803706760b6c15582a907c607ac2478ed500c601ac42d41eb91fe256c4b781b9132a0d8201bc03711fe1414383889b0d6a140c1cb86c50cfe19ec25383431c5a225c76684b5090e011e02381b992ee462431f89a0803300d43618019014e418c28186c3006a006405390730182451c31b867b072e472c36285050cfe13b40dc82d905563a040998a2d090609ac4298859122a0a4448d41b98a061b0c01a8019014e41cc06091470be218dc2f985e50cf60e5c8e587070d8a141433f869511363ae4010870709da07ac82886eb037201d410f80ab074a00c408282af141a120c429891512362424148c7e11205087e017877f064107ae1f184c3084a0c744b682bc80331b0c31b867b0a060e5c8e58707006a1b14282867f0d2a13b410f824b05223dac848807501b229f41e891e30592073424f84b503d604cc51e80190a720e541498ae914b2295c2de87be87a30c9c8e587070d2a13b475c86eb03b241448ad8a3d07a2006651d881f0526006429885bd1666145c59d43d187a20a4c1cac3d707290f463698624872b38f468e8ce3196a38ec3c88d5a8523087c12586c30be2179433d8503072e472c38380350d8a141433f84a70d2a13b4148833b23c607440e6849f096a07ac019842d090e04cc0b98a3d060b46244d0863f008d0a462f885e50e0e1a541489065090e1bac461429186863ae431b839723961c1c34a84ed14fa0a442618661075e1bac18a82af005201d409980c3057b28f4241826a8523129c24f84b502660f4210fc6c30be6179401a825720c61b0c2f285f3006a095c06083270c6e19ec28183972396141433f821f06760b6c15582a9026607c41f1904d0d92120c13583e7109a22fa10fc6c30bca17cc01a8257018218dc33d8503072e472c38386c50a0a19fc34a84ed0686087c26186610d92413415682af1d8a04cc241826b147a1fbc055885a84d746244d780eb0c7e14e210fc6c30bca17cc01a82570cbe0c940dec08903c103ae4fe85bd13f500d62b580348163082c1d1829b0f5d028674b807c812b1c1c07082370492022c1d180a10bfe3d1c20d83e31146130a042d05121f60e443a9840301d501f68e88342806b42cc28285030cf601f401a84b70976021486386950422017c12088350f66161c1e380a2810b441404a86b5218e42cc362867f0cf602c4070823704920e8c1ca83cd010a19742fa82d70fee2852042c0c10d6a19fc33d86950d4e3ce405d80fd011617fc7d982a9015e05dc38f855d010a21c40de881b08e620220dec32b11de355426685650b1e20f2058c0b1027f179c2fb825a816346448638427068a441414786951e7202ec7d982a9053e3ad469183cd073604fc2f58173037a25dc51d803d145e16f431e82910ec602640588279103e087c13587250e7e0cac1824291913e238a0dec2a91d6a348c863842716820d1414781bd10b2021405882790c4221443918644837b37440c68ca6827f17fc096c22306d9025686390b30d8a1a5483b86c30bca17cc2f885ed0c6e109479c805f232a3ebc14884830602207c51d803d245204fa01ac67f21661414383803511361ad4281839700fa431c362867b094e1a5435380950182038412082370492022c1d182df0bfe02bc20d83e3098606f438a80671d8623dc1b5855d010a21c425888ef1aaa0af450087051b410256281839723961c1c8638505094e1a5427689dd025a090c1088233106a237c73f8049012a100c213840120a21bac3b182bd9026206c28a8820812b04a404a90fb12ee1204439803307aa22bc10384fa825b464416f895b12ee0af447c89330a3e24ea01ac6c30c6e417c33d8503072e472c383807d2166141433f84a70d4e13b409682910e7203841208ec3074607cc0248a2b090621042b282df02520f7c462847d099223b401a80ef23ed210616f82bd0a7227a239cc63713ba29f473e8a3c825b1c1c282889a80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc139866c801b184431a86c313ea096475f812c801719fc00c81ab0a0a1c1c00286350d86226c36285030cf610c42538695008e002c1a7823f048e08d47988a4f0bfe233487d8875099a268401981ff00ad002e00285030e0e19ec36280190c6a1b0c023850511360d1433f81ab094e1a54005805302ca0f8c2618f83093a127c87a804911fe0b6c1a18e2d1fce0114822800d2312268431f8994808b10c423390e50192011449684cd123624149088906808b46244d08205099a00ce0198129008a3d847c0816d07b611a477e86db01de1bf4379811322121e52024c24d047206d43ac400b800a140c383867b0d8a006431a86c30a0a226c33f81ab0016012447f804b9daa1182024c707008e18d42538695049a08e44cd8a4f21ce43ec00680330609011e3d690c1068612d444b400b8cf6472c00c80050cfe06ac28287070c6a1b0c44d81290d8a140c21884a70d2a118c235800b0f6243942f488ff00c60324527804721f6130c38a81cd036a0d0c3a4887b0092012c49684cd1236245c48289150b7a0702025c0330bbe3d847c08ea1099a11a477e80b90dfa35d48218ca4808f1c1c3d690c1039e02941a182af20a100d660c81851805002648589110a26244a002c0190d6e06ac31a84a70d2a19ec281867f0a0a1b140418005001202ac1ff8617015a00d425b84bb217216ac897844f088e472c0258047048208dc1d19071000230ac60887051825011e7f5807d04aa17dc1138f39017605cc023876280fb2ae402f404b8a0a140c34a8245049602dc7f585890cba07c4050821d02320cec03f88bb008f1574241882f107a210c3f08828806b185c1ff80ab0e0e22748428ee5210e17fc0b9823d047608dc112848305be00d412e83e3119615744168727105100d685380370109002600280830d8a141433f85030cf6006435b81ab0c6a1a5444c8aa7220e002485c802f016e3ce405d80fd054e1d9c8d78483148a429c00388e11ad606146d7402f8afa1222004c6b70c6a1a54004802f04820252017c6950c6a1adc004889d220e2264017905908ca05941f184c31f6a06f42418301006e001a017d1070d6e18d47f58695001222743838899049e00d4045845321f602bc8e583e3098601d47da81bd03de120c135800706010026460824b047a0f8c26182db037a49a2002c019000a12ec0e1802f0032001485c84bb0012020c36285050cfe140c33d86b70356129c34a834f008e04fc79c80bb05660a9c058817321ea012c4268d931bb6001c241845b106a012415a81f3101e02040e3847905f1012e2538093145e01f444181c7009623d43ee877706662b1203eca2f0e7603ac2e2804b838e03cc8fd8dcc808f017c108857d106a1222017c0050976002404186c50a0a19ec0d58695047e091c05b92710b0a17d42be842d0c59001e48584771225001600480830d8a19fc281867b00321adc0d586350d2a1c1c44e804713ba001430b90851dca14240824005803206ac34a86350d6e140c33f86c50106002402389dd0cf6227428284a7069e001c16f813901b620d41d18299229a08c4017800511c9001e34a8635008e129c10888df106a001a023c707047e091c11a85ff080e0ffc87d83e309860b6c0f0807c8013020c362867f0cf6006435b81ab0c6a129c34a8009008e094c51c889d13ba02a42278feb0096185c7728105934e120c042c9031236245491489088097439404d80750906041c0158173207a3acc0ec40358d6e18d434a84651fd6059402e83e321ea3e0a004c6c50a0a19fc33d80190d6e06ac31a8695064e00d4383889d00120ffc30b90851dca256c216899b134e0d0c227844720a20e94035848323961d8c1f38293105100d605b85e70cba17dc04280a080131b1433f867b00321adc0d58635094e1a54383889d00124394221844f088e01d40648feb239607bc4cd80350136120c0b9892d0526012a04dc9111226145448d403582523d8c04d83c105260de46c78e411b3d002633f86c50d6e19ec00c889d03561c1c0418503094e00d41f184c3093e002419386350d2a093411c845f0bfe3fac203845300ba05c48e58483064a09ac1f38293120500d63838635094e1a540b290fb08ca117c004c0350011020e282867f0a0619ec00c86b7035618d425386950b06184474590c10b36422c5259051039e074c041824b04821e7c5539031230201fc3958453019204148548885214e00dc46a40838cf618442cd81d30b061a5486090511496141400c908b1d161b1433f85030d6e06ac2538083047e20d41a78139919a001a041c6110b36074c0e787ad0b0618d434a8083002e110c7f587351d7e08e44d389dd0906240c48287271211020e04180a9a14e277447088a0810718d434a82390686117c2ff8315027a3fac2298138806b0b747b140198356020c33d801921823e8c8e58e8b090e1e140e981cf0b061a5482884b509761eb4282867f0a0613b401a824b018208ec553807f0152029484482af03da21ec1b68a0d147900d633d8e8b090e19fc01a89dd01cb25dc46b40358cf63a2c24385830d8a19fc1a188970069024e6e28ddb06ee3742041c67b00323a2c86084bb21661e14120823f090e074c281850511be20d42c1867f094e226c00340378b86280201ac3150372429a00cc56b006a14142818695003212ec04180371ed6) (q (ReplayFast.packedGroup 6 0x1742095c0050d0902a61f890730c6a1af41208685042a02a207dc899084241c418d91a481533f0c0448f5f16fe02a207bd085248e070a02ec0050172017473b91b70c6a439402281730d7a0c4410d405d81ee1a0405c83f1000a017483a80e9043203ec14e405d800a011405c80f70ad618d4223844303c2094c10a81731dc63afc02e924e81ef0014342850501720fc402280f701d2085c14e90ff22023b8c0bc40f7800a01148f280f71f8628e207bc005008a1a1434a81e104a61a8c3db80f7094a15ac0e180ea81ef1a141628f66817302e402280f70d2a0fd4095850721a2286a136c36704d903de0958e7700f20be47ea80b9008a00142b591e50c6a1a5434280f702ae3b8c2ed8be308c90be602280b9072a04ae02280b901121c1c05440b985f202e207bc6850256055c2ed846501ee486c5aa81068173078400281ab0d46277405c41e183c23f0c02243959cee40fa180cdcb1aa60b946d542bd831605fc6b74289884e184c3e8842b08020ec210dc7e3002905b630b823d0bfd057e1ff915281f71a5492190850ad501160f58045000a185c052c69f0029022e32e865b0ea901160f5856b07fe18d40028695014a057c223844f24fa1214022842102da04646168a4b0976141428180fb01161a140338051249d022e838808b044a23f20b6c6950a0a3ce40028c2c808b12ec2828503008a044c2f5860f1e7203ec07e80bb02da1a1415488fd1056019c927415f89760ffc89740a583d615ac0028301088e113c0af8fd7057a12141ff86350d2a029432e82a7210a22c2052c5050a060e940b681a9014a1a1417d807f1cbe231c3f740a59056086c05285b91d4a17fa0afc1eb0ad60c042278288814b057c05242898a0a12141ff8635000a1f5c7eb8395057a0a243db82fc857b0ffc31a869508421c1c74d82bc851318d42828503000a1a1441587d707fe3f5c1ca8695072e0e9c1d28289248642121d3c65d21090e5e002869511660e5c19183a58bd617dc8288044872f18d432e8ee4872b0d0c30b8e9b22520294033815f1ecd0c163ce8d7e86031a541808fd7060a0d860269087010e0292182c69503d615ac1808305005e4212182c1eb0ad618d40028be3116600bc772430183d60be62b582dd87fe256a15eca6d11610ad62f291fe80770384761806700750a4635c85fe827304e429b81390a4228da145c2790f9509ae4258dd884ab22b46de40e5890e0392127c02f243903ee79c82c70175028608e80fb014109366bf8d530322378a11dc4570d6108e60b58fa0846312cc2068978825b04b446380c1195e344c4378dec825b04b404a821f9222243c28c890a812b0254685412d825a087c299851d1421087e50c8471141d08166b58ccf031e35020ffc0db007507b66a58cd9031e35da0f5c00518fa03aa0f0c00523c9077e63e8342839738146de41c78bda422a0e0cfb3130106f62938511146d06de0db81b99bb6352c0c88d76836f23a40da863f117e06446be41b59b6206446b5419da48e04a20b6c403013104f60c2818d192904e650b8523142104b64868471121504a62f385f50849044e2f385f5085904168c4863f135d03be38f885b11f903ae03e80b9967a2e244db40b18bee0a2a054c6952305029632e865b0e2102560bf8d76812718dc14e80a6810b009450a408381ea0052040c151208d017e38b86ff096637ac6d9863f1bcd015e48789130a4e246a023d1b70851011623a8426806f091c7a84005800a0eca019c87910fa473467d40199eb62f02006c0bb05962602005c219106900160058005003206ac31a86950cf6140c33f85050d8a1b0c01b84bb218200cc1ff912f008e16242c2865d0bee48ec40088b9013a46fc08c804506462ae41208279006a495c0064045848a092c1a1821d1fce07c2019c6350d2a2264883803308ce02dc02f85e90bfa101c7a34037800a006431a86c50a0a19fc281867b001606ac34a870700ae02ac1ff8617015a3b9484285ff047a08ec11b8225006e12d438a912f00ce013445e403785be3a2c261841f1eca3e3c01b804480af001400c86350e0e262c362867f0a0619ec00581ab0d2a1a9c44c8aa7220e119c20285e90bfa101c87a80af01c2015c7a381b50e2a1cac33082af020e0aac01b8565099a28242588908806f00dc46b40578016006428188990c6a00148838467080e02bc07080c90cf6101487a85e9154e1b0c383898b0d8a19fc0d584a70d2a16bc52784c30e2a079c37f9189135e18fc0ce8a470526277c28f89e08017006400584bb038619ec86080050356140c33f81510d2a015c019805f130202dc05882528067161c2c285f5079600ca02bc6350d8a054433d86951a46015c05d80fd00be260405b825323220a9c1a78467243601f442c84810b1a02041968987139e11dc1f040819ba215d46ea407d8dba0eea02bc5870bea448c019404b8312329a024c92508ee24aa005c707000a006431a86950d86002c023cee5210a0db2022c4c9001b24bc49f891f12621f844a2400b8a0a19fc281867b0e0e001400c86350d2a002c0068045069e011c0b283e305b23e0c87a820b1d7220d48d5404788c2118c8c882111069011634a825313ea00cc0b283e305b23e0c75c90f4806718d4025400d8c6a1b0c28285030cf61a5430890c10f0a3fb40e983a7001a0d3c1198835080e) (ReplayFast.packedGroup 6 0x6ac362850109fa19ec00b84ff064e14ec10f804508ae3fa41b98048808b01140f688db239208c466b409989fa19ec076801708ba1b142b781ab013103b60d5801705ba087400b87d70d8a19ec2b7809980d6086c0d3401789fa005400b8c7c8117077c0b980990ec500b61aa811a802f13fc00b9073005a07ac7e1910b0d8d00b627e801501ea13fc00b889920e6106401686c70d2a18d40b6402d805a13fc00b9073113210640d584fd0d26072c0b681d50c72022a016c4ff002e41cc44c841901da05b431c844d09fa06ac016808b84d64622016c0ed210e0e9a00bc0170116087419e8172802f13f427f80170bce195c32e865b248e044c0f1848700c6037401684dd0ea9005e0d58079011613f427f80170922037400a81d5835613f419e86c507820b1200bc4fd002a06ac28084fd0cf61a4c34e833d0d8a0be41e083a71eee005c21682cf03aa3b1a1e0c6930763140490642f989fa13742b7844f058b0dc41d9408b89fa005404580f7867e05ca04ac34b241d022e10e80ed09fa1a7404582c501ba114487282f901ee0242045c6c50d3a06ac03c80ed0762025424383c1074e00b62fa85ed005a022a1e0c48701da06ac26a84dd088611343aa808b0bfe0c4c111800906e6120a1d8c6c50d3a03b40d584fd05f20ec41e083a6878f2444489891d0a8207421e0c3ff01da13742268ead0bfe0c4c84283bb86e60ece24183a4876315bc1d3c50109fa0e9490684cc874b243c488851112250e5e3eb851912fd0e5633f8c7c86f7179434f421d89fa0052016c4df08d5008e187824b015a40cc011802d00fe431410e43678682407a17cd24702250b3e8c790bd094213aa128c42704a2256a166cfab221e13aa128c391231d01167c891490089029612884fd01490b2682680150d261a7c2f38660858b03748db42bd8a2e14b42948b26853717d42f6846685131a5c7f1426b852609ac28b852914ed09ae541851d14f1086e10d826b133215044c6426b8a7e152c4e0421b9396263c2ab89b683ff31f400a41eb81ea1a4c0838089067e05da0f0c7d107da0a248e441d39b8e0dec6ea41d19242371a0a0cd7b1b8e343c6cc81411b51072e0608be3220e0ffc7f441c78b0e16142fa85ed2445069e7008db90c7e37da0abc157108903566dc80d51bed06262978517150d052e14d829900fd04ae09589cb0a8e26d2095c8370a8e2182082cdd5030a35ea081c103057a061467d4103857a3412072cd7b02fe343a04ac06321ca069a03cc079192a062467d4079830605fc643404b8096342a024d0a700ba1f0c90a804880d70f04035863f00961c5a02ec1050129011e584851f163101163c281d3049622a2010cecf0c89001600280450efa008201dcd7f1aa6064c70140218042001402286951e1e1aec2f680e5008e1b940a885030075011e00280450042039485990b91e1e3ea41e680791e1e417435d80470bda1afc34a84bb096e0ad433090c7020613340068179063201746fd40e58042011400280e5158642e47d483cd038e04ac0a541c78d761a542f68ac30182140c07e90730206405c463414b80420544002850707ea072a072c021008a001435d85ed0d2a1b9402280050d7606ac01085ed0d2a12ec15a84870396052c3408045000a1aec2f6802102a21a5405b80e482ab01340ff414b82a202dc135413381ce46da010c021029600140228695038e1aea081c1030d562872010c045000a1aec2f6877d0042030409986951436231c18284e28267418c01041038866225444640b98686092c16d40a98172344a049c1cf0b4101ae4938d10808f0a2c36087ca8053103c6b24021808a001435d8029008e01ac17d80211cee024a035c005008a011c01482df0d0a3ea41fa821503ae1742023c005008a1df435d8021005207ac05483ed0be617947d48f0f10da095c16781d103ae17443424029800a01143be802903d6008435d80a907da3c3c4364029808a001435d85f30bca096400280450efa1aec01081eb0152011c73b877d1e1e1aec2f280c30052463c099806a815317c42f2812b0851011e00280450efa1aec01081eb008e179435f80a90d3e38b426681028267165c7b8412b9cee46da081c30500ad02a634a814b026600b408181010151011e2f885e51cee0554023407980f239dc14e4021800a01143be86bb03d61a5409585030bda17c42f985e5085a29f41d58417004104ae34a8045000a1aec0f5812b0efa3ea40f082c305921a14733904b0ca1078602280050d7e1a5435d81eb02560c3c3eb8342825717b482882b480bb00f445383291bb10116022805d01f2405c09541799f6605ca095c05d008a0544095904682af10442068ca2825701740a88045000a04ac34081570d7205e40f085e70bee492492192411d1e095a0f0c005008a0174095815702f2140c25b81510d2a198418c81e1001a094c3e7821922d601fc14d836c83c30b3410a86ea82f31ae4022805d01f21a542c186110ca9055e09586810a061a5478686bd0bca17cc52587c10f9e1e4a095c6950d0a02340958a7b027d04ae3db84b702a2198416382fc81f7059487d84648173062c6ec40a98f16463a02ec045000a1a5405c83f100ba41cc31a86bd0152055c283870701f502a6022805d000a02e41f890730c6a1af444c84210d921a54054812b0b4203ec2c2870700f2))) (q (q (ReplayFast.packedGroup 6 0x2e6a0c9cd6f032635121cac3951bbd067e1d38d71033e34d21e0ccd3032e35ba1bccd431a820de46a343bf8ae636e21ddca39110e094a1dac65d0cb61faa03dc07b0e1506466bc8ddd03223532016c02d12010ece35286c6876303a474c43a7832606646a343a59482148c51843a3993e060c6b740938c22024a1cdc41d243d0e566bd81911a9d08764bb821c86cf0d9c6ef437b9b6a15e46db436995c60d7c1b48a0686cf15cc6ee418b8316179c352865b0cba195c3f5801486af3cec0448c3486271874246850e8317415c0c5430d8d221ef2181c56d102e0dc40f642c58cca48da0e9c1d31b710a6e14d82c485f3089401842cd9bfe15e46fd42c58b7e37f214dc5730aea37d2118d0071ee9062e14d82c5046203ac0c58337067226dc4e5893d135a04ac4e391970ede126490b815913861fa43f287a31dba143c1fb83fd1d9a263c31c8631125619344e2418b8d8e27240c581851a26212c21f8d7e85930ff43c491f0858b1b1c16482898ada380a118c2c505120b34587851704610b36166829a859f19ac55042cd858a0b3419589bf0656276c00a834d09620cac075895d1cd20a944e7830d060614344eb857f0c06178a166c32b13650b262b98dfe858b0a2428a852f12d20cb414dc6c71bb10a263638abb1bb109be584852312d509ae19c832d12d508ee6978e4b05763862077c0010dda043c61c40ab815603ba118c0b312e5087e297851717550876237898482f7343c655817b1af508460008413081a2f32106c00107b60f3c63841ff9e1244ca0f6c3591bbd07ae3628ee283c70dec35e41e183c2150c2a68b5283c328d429f8a1e837b0d2c1a489e483372da41b28a2482db2db4297899c82ab199c55241418692481205bc4fd000e050405b408b8a52022a0a0c4fd000e12ac045800709fa14a425540b7938e012e0258b7481330bc4311408b8a2e2daa025c51d173500262938534800f002407a8009000e03ac000839d025100f61728ad0800f001c07483f1001200041ce85e7048a078a004c4fd007a0874912803d000e42cc10e869309fe140405b81bd048a012c26a84dd1d5a02647cd8079001218e41d980db02aa1a7411d40098d26091c28484830011012e00381bd048a08743498501016e13fc01e90b302da08fc123833f0d3e19fc02580db074605cc03c80450281012e23184df02e601e4266821e807b13f4003819b048a087401e804b21661a4c37284db09ba13540b684ff0a021b140aa8ead01321a7c0f080790bca17a42f589770d7a0e6c0f6830f0fde022a0cdc21d00961b143eb404b8ade00f2024c357069225d201ec4fd043a001c01e86c5048e1a7a01ec21d0d26140405b84ff000e42cc0b681bd048a066c34e867b06820cfc11f8785076a07fc0f58f63009601241a6803c83ff07ac0258079114e469413d803d0b4e207a0f5c977043632f472b886f1a65066e0f0819a837b13fc10e816d000e184c3eb867b048a08fc3c281bc838b3dcc86941bd837a10aa0cdc4371fa2397c4bf4049833601242398b24837b10048d6416d800e0fc483a90c707fe0874349816d08a200da0b6d091000e0fc4863907507fe087430981bd22161a4c0e284d5089a3ab404c800d02da17fc189807905f1071600383f1218e41d41ff81c5043a184c0f580e903fe1d7c37b82111d8e13f41678245085907fe03380531cea0a720dec693037a07d6137827b0bfd07ae7f4900683ab09d414e41c589b2137426f821d0d26198484486e0837b0cfc1b7869521aa1ad401b41bb832e33520cdc4770091063e0c7819b03220654663419b9996066c69d418f99de35840c78d88836f0e2c1e783be833b06ec106415f87fe3dca096cc29180a065c5ea411b853e2164426830680e30a4c03840458226011208ac115131e15644db41158a8615344c6411381da272c2ad89b681db150c2a789c0816312a48ed847f14410296302920880db0cd4808402f805e0a6a02fc5ed016101760fa81c480af181c20a404996c211c459f4045922224742a08912804736c40368cce802f005c5208a310a362892003c0070439005e0de8a230a2a289a003c395000e13f41b38014800f0124052804909fa001c0f58014800f13f4011845d00461b1c00b889309fa001c024819d008a421c7b2404589fa005c0ce80231126140433d80070092418c90680c100ba133402b4023800e012400b802309ae011402490630046136427e867b002e017400380c1099a0e92022c46301ae2f74883402380461b1492f88930761008e00b84fd0cf60124831800709fe008c02e91071156017a011c04920c6001c275869d0d8a140427e867b002e017444984ff033a198402283ff0786109481991e3004613340db8be304fe1152011c023078d011606084cd00ba0e92003c00709aa012427e82c909fa005c02484db09ba001c00a90630fae1a7c3e891071cda175c096400789fa005436280171126140427e84dd09b6012427f856f000e41340e5802f1d59001e362867b20c603b4883811300ba01140034113a0c6441c33d805d03da087a076c67b20c60cfc2b7805d0396057c1dd4099851205ca024c04909fa07fa035d1db08fe2242024c4fd00920cfc00a404981da012427e845c8093140427e867b0132005c44980ed09fe03d40d5811500d60124906805f859a017a024c4dd02e6) (ReplayFast.packedGroup 6 0x499c2c28587016e48840068f6b1fa603643d9802f0422260c4c2897724c900e600c85830b0a48b47e980028033000c00c80e7168e000c37180198cae00e434483b524ba00e4344803d001a00041ce81290cae0ed400c403da3aa000a01cc0030b0616142134019842225e400c80008007003400080390cba020c01e8081011a30b433d808500d2013c021805100a6018c032800302760284106805505ae090404e834f081646dc3e3843100c22f2a04ec081011a197401e805505ae09040418c2d0cf602140288053009a028a02ac00d007a02040468083185a19ec04280510142014c10680010072010c027800302761b5c37c809d00ca015204ec05300a2013c32e85830b0a307c16d8b0110ae218c432828d17e2318c63387a117d50216040808d0cba00f404282d70482179c3528001073a17d42f3842d01d50216041809d02a20204060834f0dee102c0f980811702020c616867b011a407c464813b01090306040803d010602740a88b8100020e742fa811d027e00940708a148143028410381fb1881028663181f9189102760468081007a003432e85e7183e0b6c58086a50e0e251493c8936811b020c33f8c2c810b000c00085850b0e129c27e810f244231c440a80ee810300f40418c2d0cfe2ae201ec083016e30b433d8585001a160c615858d01ea00f202fc6710e1d00f6363800513ae00d628a89bc803312b45f4400d8356020c000839d0bea196c32b85e700320a44006803518d210b41a783ba806b00341488083006a058401e85c9010100f6148800d0106006401a80e3207e102c07f800302c201440a883f1000216142c392210a0e129c616867f0cf604ec08b803c801b000404182910032003463482d5073a17d42f3842d0bee0d3c12b400d81060a440a8801907e202dc28384a70b0a161c910800101c600340b080ff011a091481f824b00a2000c09d840b030e00f60878c20801b020c05b85ed0cae00f40068825010a1aea01ec0f5010630b4148815100320fc405b8507007a046404e80830cfe17dc32e90b90ada001435b832500bd00f62b686b7014100660418001073a179c00c80b701810066000839d0bea179c00c8429017200643a7803d0bda3f0c77440c1825202e635280ea803300f404180190172035c6138001073a04a40e390b90182133409c86c50161035e01e8083038e17b435d880b184d02e6000839d01f202e2042c0050d8a0e9a01ec083185a19fc00c85f721720214634803d006a46fc0178571000a1adc759805f80be094a01ec0830032021463490b9185a19fc18d85850b120b543a791bf005e15c435b805f03e200f2042c01901060544000839d0bea093c08f8e77010902e60948c588033020c32d85f70b0a161c00c80b9016e13fc280847103ee03fc27583c9005e2f8c06b88b90532440c1098ab881733ffc0418019038e03042c2858724422f4c2658c27104a00140f08b5c8033020c000839d0cba006433f8fff017202dc0fb82d902520d5a05cc08300020e742fa80b90112119205cc01901721b142b640b983ee020c00c867f01721b1a00cc08308be17b41b0847103fa00621b0c31b0d0a020c212836088cb28543838e76884b020c0b9856b0ada3b8c5f1802e86c30d84017856a86c3195c85183608637020c000839d0bce19ec34f812901d5093e18d808302320274127431b810600041ce901f243a04a4883802e83fb3f0c46c4187830e07f2041c657076a020a148c0f508c902e62fb865d0d6e0c9405c41fd9866312a009c7130e36004a0fbcc19180605f45ed418783fa07dc6184185980a061460d41579982061c641403d8bce17d4000839d084a160c60b8bed24b6055c01e8c128277305c09d8bec84a72b8c2c2858903e22fdc1298a6115c50046008906084a72b8c9058a0683b31a5c18d8290814f029c12989f51d7e07620dac1b51a8111c65e08c19030e2f6a237cdcd11e63512235cdc105ca368a234c0070009119e30b848514c511963838014874b0e94231c5170a5e28da230c7570649117e05b80a888bb01ec08e43a7843e0e9a22bc4490c75115668d8e29057638220b2c4e902ca12f2097c8c9242604ba226c8c90c0110e66e984391ba9111e2bb84f4862f1a5c18b43a3866a3b4209ed09f0d8d022e09e83a28097022c025417f9ae205fc6834443916e350a160c16509d1058e4408d15056e3482091c2c10246407c0b18f44885703d42154423866a108a097c1230242407c09744398aee374221bc3e5091d10ce8168ebb070d10ae1138615014e27d42ff407580ea1f22213d04b219e06c2211c32b06722a6220ec52f0a522b5a20dc5171621105e1a382f11e3d0d8e2968517165907fe1b181ff240910562c785c6882718447b844118a5e145c5d7431389320c4a207cd6d03063272204c34d0929101e84191c6880b401c3af4403851e4472200c1d70b950fd630b860883c71b140f143ed8f7646321f3c2f11fc901c60388b728213046408443e3893a3f22036d17d0b0201b2185c6910615077e0ef86a287c339a407541558cca05520e0c69703810f7e19f901c87af427c00a43d58aa22d721e8c33f12d504161e88dd4801b04140728c270019096612c861701d50f464138caa879f133c1788f1284cb09941338e1c874f0e9c5dc43cd8bde17e423343cb97720f1e4e383a78a46)) (q (ReplayFast.packedGroup 6 0x20c7fe40f581ea050402289b70936010404186931eda396c177810f205a093c4e382b1064e1a8a158c9cb06b218741588365051e3b5c4b540f581ea0506160807081eb020c86a87d702820a7c4db898f0082020c40e8487072e03d40b988331b150e5e041843d0eda1cfc3d38ffd12d50b064db8083072d03de1778f40810703dc4db80410d8a271c4e58083064e0d941e84083a2ca010408989cb06b248ac3f38733136e206c4bf851900e2020c4198f051f62255418f893d0ce63fdc1579001024a26b490983df0ade219c1ba408380820d644bf851900e20fec91587e51dba020c28789ad0926180427e84bd226a192c16040f7936e1a4c020815902e63b6436289c71396044c1ac922b0fca3b7407b8083135a041c8b2897f07f614642878071092613f425e81f1226a0fbc1d7408381060fec8b2897e832f133432581968737361c35b8d82808328c44898041075a0eea020c3b5008104e627e8004808327e451f89131486187484e83530fca1cfc0208a05065620cc7ec40418736278c115869713f228fc521861d213a1f9436887e70e660104489813913de416c3fe8f3f14820a3c0ed833f0856067c8f9856e827301044898a310ade148409c8a12873728fc521861d13f2244c12f829306ea1ff41cd43ad922628c429087d714250106020909f07590eee2918a40808328fc4898a0506560eec521804110661f6c4fc43bb9d2a0ed636283ad874a244a1d3c5dd21610e6e7d789ee86bb25f44b0816b12150c1e0d58dbc85d70b2c09f40b1889e13da035c06b0161032e0658cda853302dc344425b8c6e1af211cc62703ba16a20d0c1a11e4907ae30b816104b5036e3e580db017e116c0138f9882ab3da414c414189360802038c14116f201c457f838d22bd0506512899f16ea07ac5b4855b02aa29e490a8339028107ae5b4855b02aa29e43788aa482ab05544cf8a2503d62de45528ad505e20cd45ba917d245e1fb20f5ca2500e22bfc0aa8aa515aa07ac5bb8ef116e905564cf8b690a4605065948b7680e301c45bc8ad516ea45f43f2873f133e006c5b4407195aa28941ae82a516ea0f2411c8b65000a19e409380710d0e0bbc17587310e7e46c44cf4071944a48c43628b77144a2b545ba83c906ba1a5415285d3060e3e843318b7100e218dc0a08155168508e61d683a682832dd478487df07362dc43a187a302822a942e982390b76100c8d943a795aa28941ae82a507920ed418387450f1e0eec34a8141154a0bfc86a8e95074e1a1c5a1853b05862da41f8c13f07fa45821e4c141154a0cb442f8b7687772dd423483ad074d0ed69188a24847305045528f090fbe383411c43a795aa28941ae82a516ea0bfc86a8e95168614ec5b4816b074e0ff418387d30e8a1e3c28786470d4648dc5bb43ad8d8a457a11cc7ad16e1066e26a800482830ca40a0819b16f105065ba8329075a0a8c11c8b7720b61f4c39e814114f23c3c512853b074e2da21d6ca2516d205ac2e9832906960d948048b791e121f7c7ee86c516ed08e636282b305fe077a0aac6350d2a174c11181f3075a055411c8b68874f1cf40b5834b0ef61e1a1cec699002901c653c8ad50e5201c21cdc663246d0b1619682c4872b0ca41a683ce86c72cbc1b1897a87271cfc368864902810e363628ffc86f3126c27e8601027e13a416588c886b70d2c3f942f9a0ba41d216bc92306b624b41b681ab125205cc17c8d7085530aa416b43619396144c4e04357937a276448c836512e106360c6919a85f3059c0b58902845308a417c41979a1e33040cb8cfa822f316c4ba811716210d1e4ba834712bd0b5e0e682d6869f00fc34342858656473a129c15d107d07661428252800300040ec40118002004218bc001062d070600081c0863700043d5431380020e6a16dc001148907d600081f4853300048454179800205e201bc001006d0a460008980851b00043ba42698002125a116c0010459094e0008802849f00041c9423380021e7a01fc001007d0846000838c841b0004119420180021c0a0ffc00104d102ee00080ba83fb000437241fb800211020fcc0011dc907de000913c83e7000484241f180023eca0f6c00121cd078600090d2838f000479c41078002041a0e2c00120c106ee00090aa83430004844419f8002421a0ccc00120f9061e0008a6c82eb00042d6416180024152048c001012103f600080fc82af00042704151800217fa09fc0010cc104ee15384608273000434b8faf210a0dd2046d107011904a6732802c817302e4411411f877226ea017c653005d023604684828233049c7778d4e822f057441d410f8002053c7ca8660820b000434b8fb31e7103fe07f89b50aaa270207fc55b0ac226aa07acee3125903be3e5800101b60712074d1970461038e1a68a02817302e408240d9869a252206bc8c705160932060c19f072902e60d0815719a5028e05180b90332068466440b9814635ec0ca8cda8147377c0dd8d7081430d34484409da20e1334046c135111e04da042c3710905020e2a9831281030ca420b40618402105202ac62b03fd014e2a781ec80a347b48ba4043815a119a01ec68f0e0100e62ec8378805f19d4269401986ba19a2006c6750981000e07483f102e90006001808321220034000839d0252179c05c400d800600348488018801b006401c800320c6) (ReplayFast.packedGroup 6 0x1a1c3258031051a090c35b808f116906664aa8faf127a0bc407d8faf127a199c11389550d2e271c1f3833720b60b5c3ec87df0c6e1cb439986d5205606bc0df900106a226b41bf90d7051e015c7f5828712fe067c47f81988437146c8af416983e2113205ec22d1279015e02b840b01d500be13681270abe0ee4017405780ae1854352869f0d8a1a6407d821b0c3e0c0c04f81670fd21dc43d186cd1df6425c1db82d70b7605a405e851307f23e944dd41698d3203ec34983790a26149415e409f8c2a1a7c362836080af05a44cb8057133206ac36283030816489a02bc169132e0c0c303861d02ce1fa43f387a30e66471c32082d70b76015c4c986330b6625340ed8f3f165224d202bc169132e415c19f8963069a05a44cb830302ce1fa43b586070f46187432286410b761854903899120ae0cfc4b183270f5a24d42e08297052a1fb436a87e50e7e201c40287f10bc2088402b809f0dce1b6c17b83808607102c4bb422da0b61f4c0d681678c3a026c8bd917d12a503ee04189c880330a944db88310aaa126400c830b074d039e4d680e701ef059c4d940e781f626d436289ad13621aac07b80e70ad503de07b82d681cf1a540f980e682ef26b40b3c5151355057631a81f881ef217c49c8005071a0efc07b896681f702f44d640e786c6144c4d540bd8d4e02f404d854f0d4e1b1c0d58288817b427c4da809b03560c0a03bc9c100ee147472e807780ee2c0c4d4816702e628a4581808186e20d6a03bd09f1706148c4d44047893e0abc09f402980ee011c1dd86c5005101de01480470d8a2c62023c52b0d32011a013c6370d2a009c600822c805305dc04090d500522c140d5817323b2259a014c15d01020d24563812721aa18dc34a840b0636354c83580df00ee02f407380fb00510d2604090d50d2a0c6c2898ac9024e05cc4198d3a82bb020486a815d02ef01042898a0282bb1a5418d815d160a144c583415d881605745638b09161a049c23b8d53228a35a20aec5130a3e1f4458c4081881606ac40c922680db297c16b851714b9014e0d5909f06e2014c0368081159a056c1a58af88103427c029808108362c6a040d09f06e206ac02986cf00da056c57c406d93fe27cc5058c5b0101014e84f8371035601b41a4835902e635c4419815d00a605dc0384349a13e01041a4851713da280c48083cf13ed0d2619a832b13d501b628e834906b214a41d1839300da2b621c9ca951526056c3ed434993ee01b44f6423d847a05820becd7b1a1e05f46ea433d86e62be216ccd7102fa341a15fc54f1c05019e0338fe882db1b14351407180e205b415eca2300e2267416c8b6f07ae2bf434982bf064e153c0ad81ab02e639cc6bd8a770ade07cc15e42d994461b140d583d715fa26740b991d2857f0e7482b8b6c84d30cb41a48293044a1d341c14225865a0e4a06ec17305090346151834d065248f415f40a19b72034465540918be617ac06e80908137026c05082d7165224140d7891d044a427c484805585460ca402a422986ea0f7a050c22501422462112c1af008902860d7891d0c3a0894111909f1652241411480a11dee1f9c399890706e23d2479f4229808206bc48e861d213e242459489050d260a3c050832905623bdc3d187e5176a1cfc48587f103e617541e3890c844b427c30c8633122e18e44868919035e2474020866f0a961aa43f2873f0fce1ccc3f487a30ee211cc594890512120a8c483835f06521fc479f902f0bc248242d2843a83eb01940c341e785260c1a0d7c1a90135043e24d8f6d021e18020d4c6c518f9007600e822482df00741144003803a000a09dc01d0275054e00e81528297007420240ab803a02aa09ec01d029503ce00e8268810b00741fa407f803a0e62033c01d0e55019600e871e806300740184063803a01fa027c04f01e611aa027c4431a8d013642a895c803f00747738ff1078a0a040f3867b09ca128c467401d803a019c0208517107100760fa8f5f003a019403181a9009a013c09e88c6803b07d40d7801f003a0134027816f010907d60d7801d003e05c4026804f03ea0fb424141f5835e013402783d0817702ec16c41b1867e0c8a010c61d004105de0b2856c80d307d41ba406780ca018c0d880670792415c410406782ee007c00e8e870fde0cf4031806900ca019c23d804d009e1fec17e8f54867b1fbc0bb83c910420cf41b883c91042013c02686c5118d0fb635b88c682ef0fb400f801d035e05dc026804f09061fba1f6c3c9213e20821e8cf5f09990f2640d851510250f1e30f9098877f1b1434342ed877e36da092c62724260e1c09283b705d90f0e28a83c685d30ffc1e14239852608e48de82e8844b1d8c09f41518c2e08940a843c38c2e05421ddc513161d08e633b82931eba08e43d485d507d90ed67e387650c990bb633b81dd05d90eb64a9851f12950e5e3038477080e4362160c4b10582108c4b942c188460cdc196893085631d0c3f4864e849f192c14884e6840f080c103864283c70d6456641658c2a13f47e5816503c615bc34980fd0b920de422c83c308a608a40a841b98af206e20b2c4fd226a45940b241e383c61adc3eb87d109fa05967e5864b093605920a0c1c11ff103d617f81730356474c041c0f5122626b40a0896b0696020c49e895520021cc439f88332011020e04186a08283)))) (q (q (ReplayFast.packedGroup 6 0xc4050806f0b6a0a5c54640a1868a076c8ae4091806e30a42f285f3011e09f43198db9052e1cda01bccab0196034c6fb814d014230a40a28149088a114486e820d006e09e404881eb20ba3b520a4c4870c2e03ba0a2c0311956032c0698df7029a05142db8da922d2028439b859d0c2a1a9430a8c29046a0d0419f81ed20ca014c55480d91bbd051665580cb0142032410581d481ab0b9c1708d4f0292371a018c14519b603346dc80d5185200c20a5c277011905160a280a117c6032406a81450142088c0438c29029602be0b080ae82970fcc2289072828b035461481450c2e052c0f690c8828b30a406a81450297088c108414589161114228814504320fcc39a842f04ea052a06acc291bee034c655821b01aa033c13e82db048a09241208271010e03240af8f46843737dc0698cab01aa086476142118432080e064829c819f37dc0678cda8403087400c41e983d2255a0ffc3590ff107a6570851715b50786726804083af0994670826119c9073610b8782838b067c46340d9868e0d4c06c41c1866a0ce455e41af8c960c12097c5170135015e34981651f96015c097418d831a39320a3c227028e09620bac17516a614f45a541758a8a14fc5c3405783760b2c300400d927600640e680191276003428a8944801b250c00c81a500ae24cc8b283270d2624d42398199126205d44a3893b0aae0ff4314834d0d5e1ab415887e5125e1dcc3d1873f0ce60a947ab843b205e0b5c1db920906f216ec49c8fa5001a25020ccd09f0331069600c81a51262427c0d741a5928605d44a3893b003207144a281670fca1cfc30a86a5064e144c349893303e60b5c7ab892e82eb24ec0d286c502e90696497809b034a24e40938695035605546a941af838225120d2c943038a25140d281af00ae1f5c49941cd8a2224da0e2c0190383145449d41afa1aa06963628199927605d64a28515003105a62b680c082c7389c717826319d9055e16c8dcc81c30ffc189408d81c202320a3c697085501861ed8060828307fc0e040918bf60242023c697008d04966df8d4505ca368208dc5030a0a018a086cb7d1eda42e2080c1630fe903ee09881350946040410040f582ae42d205dc25323fa2c3204ec49b0389023e0f689a2811b084411b8160810706ac6ec407da2ae40e483d4065a20e185c20c823703da07844d1405180ca46ea01fc2d31f2d00c60a583b103e6432200dc1ab1ae2006400d81ab0306328200dc1ab0082006c0cf803102fe0062018c64b1586120a00dc6970035009e7e98ef5028e444c7df401f807e3db200ec35115cd006e4188c08801f003c362801b10be077a00dc38d001f005400e8bb9173a006c02086950032126c0dd8139053e0a4c1aa8309163207c45728abd066a468c3a5870d034a2d7c2b3800f024a2eda00ec3cb0036010400c82930612148c00a801d1611006e00f869900360f2a00fc01b151201045dc86c51dc603d458b401b803e006c0138a8b071a01b2013c1ab003e006c0208027106205cc1cf8b18804f18dc0d586951dc608ac1b586c5173a005459e849b027218040478ae503e20f8c0e3814f0282013c0ba8688803f006c1378699008200642918015003b126c56c81f11de22aba00dc019003606ac17f804102e6007400f834500320ccc302869902b6148c56c82a51f42198c3328b9722be39a403e401f82b60d2c6b8401d85fe05cc34c81ab008200641a182848037010400d801d1515006e020801b003b1b1407a401b80320cac020834b11d6239c31b81ab02b60bfc34a84c702e62e741428d71068611a46bc8ae500361d1439e878f0e96007435b8741070635ec177820305e60a5c2ac829909f20f645af83d307ba35cc0f9801f1aea35dc1c78e990b2a1ed200ec69521aa3c3c3438b5f0a760b0c1f840198106271c05d80fb003a00643e98e0d246e270c332810c803302f400c81690d2a02ec04180fb0e7a046c0dd821b136d0076018826b01f50066018896b01f626b44898051064e255433c801d1386198c00c401d83320b5c05e80fb006225ac4aa8913069601440d589c7064e02ec3028401138a186c00e87b90e7e05a47ec401d9f7618dc34a884907221eb42dd81d70c22088c18d8643051e447401382571cd20074883896d013a0fb40464199817a03ec018896b12aa244c1a589c7000a02ec11c87e1138a10044e14051922602f4018896b01f605a40b9805104d60d2c1cd4051922626b44db8555006205cc0b480bb12aa014469c4169806220ca05ec03112d6271c07d89cb017a25541af826b0fb502f64aa89c71396020c05d803112d603ec85787e50da202f44e182c5021b0f848af40bd938e272c018896b215e1f9c33982a501f61a2c2bf86630f8a142c4db40bb8062020c8ee893d12d6271c07d804111a61f4c39e834b10624022047c49b02d100c64e380fb0062272c0478faf0179023e01889cb138e03ec05e80311396271c30e89550ce60d1476487e90f461e9407d86050ede270c3318375011e27142c692070f32190c2c9840d051e06fc744897e811f465c34b80830c6645b408380ba8063255434b89c7010603ec0cc834506d60b5c0d781ab24220a4c49e876f232e270c08383b5138a18bc01882fb011e349c05dc0f301d5023e01581e8806307c41b5916f0d2e465c083833b054e043405d8fc5039a) (q (ReplayFast.packedGroup 6 0xf6594800c804300b40d4804b0256006427680e7004200f423b805f013d00f643480188043415c19f8327004231f433d804b007a26147458056807b01240df802d0096415c19f80e7035201a401e8647093227044b480d105e2254a01ec04b005a415c19f80e700d2008463e867b035204ac276803d00ba3a2c4c489610c3a0d74032403d805a039c03481a902560064349803d00ce0c348eb82d6807b00640d4896912ea00f44a44049805a012c82b833f01ce31f419386930042140c282867b035204ac00c84ed0c2a166c0248223027a095c02a805700c60174034806712c207cc02c80ad236e069a034c1a90ce2211a02ec1a900ba2742033c2a30d2215fc33585630dbe1f9c3c0921909a226241db81f31f4a023a031c04b18fa415c193833f0cf618542cd8057004214142818049027a088c12b802d0d260acc14881a90256124c26186c900b2069a02bc02d01ce06a44ec89bd12e2273433880d909320b3a02ac04b003221a4010850318fa1414024813d0c2a088c12b840b11320acc33f86930522012c00c847711f5012682b833f18fa1a4c15982910cfe06a402582d70092015c02a829306de115202ac04b20ae0cfc16b8693005a06a40958245046a018c2b4806900ce015407082dc80cf0b5c00c840b00cd015e01681a90256015a034c2d7005a06a4095801903860154033c06710d5015602a898880cf0e5c289896880c7415c0d4804b067e0b5c0248c7d0d260acc148867f005a04ac1b7823a804331f4025861500c61a94016828f1652003433d81a90256006430a8327067e091411f80e70b3601f403b86710faa187402e8b2b0fd2180c3d18021176a11b4128894a80c7012c63e867f0d262ca4006802d1cee19ec0d4812b00b2074c0e88327067e039c03e81a721ca46dc0f9836e80ab01544b04059835200b42b6405793b201544b8404b965206a40168693104a0a442b680e4808b18d4174402da13e06a41b8802d013606a4594800d012a012c02280570356377c0b2885c80af05cc0b58080809701644b4402d805a427c0b9402d805a2ca432f80570096018c03381ab06e2021c0ab40678d4606ac11382af055a0c8411480670dde01ac0be406382da012e0258c7c80af1a4c12781650245012e3628b29016e015c029804a805b06a401684a30d2604fa016c69303762ca40908615035601a404b802d011a1a94044806300f205fc0e582450251018e0d581a5013602540318d7102d60162046c069012e0dc2044c1ab0ade01ac046402d80d2022404b8b2903561a4c1b88087012236c40f9802d0526014c16b408980d2025c59481ab02420dc40438d0703560dc40438d71022e1a4c04881f3011208c40298dc1008a069416b82b92429025e11381b081131a4c04481f3005902260d586150d2615bc077809101460da4524402d835600b419e8091017606944b8832906ad01a630a869302e605c404b833f1f6a02240348708812306ac2b7806b1bbd023e4cc89d5077226d2046c48701ca08046fb40878d9e24041a581e280fb27644b884091349018603089f306962a6a037c6f5018e093202ec32706820cfc037805d152e2c4c2a7809903d101761a0833f00de0c9c1b2805c80df010404d85171466017602e8ab080cb0d343a3900880c725944b4851912c101861a6835913d5016602c81ab05fe05cc1a583711ae2056c08b839512a5016617f86c500b10176585834b13720cbc78487ed02b605cc5cb81ab174607fc6bf86c5174d016e1ac80e280b32ca40ef403794e62a341fe83b90aa21e34858403183ae058a015c02b01e5004e266809a800700dc00180cf1852067a001c03700261794614805d0be6023c66d80cd1b72000c6d4820b0405004e02e80031b5200dc0188e0100b601640648c29011a36e40668cdb010e441c03780c304ba102c210841902a208f46f884311bd208cc6ea838b1b320e84009858f0eba1d8438c83bd0392168c15b91871b8d01760018da9006e30a4111805d19b603340a58db880bb0a0c0b0910680070174018803700ca336c0668db9048236640d98e010192000c6ef826700c60f941f58df100fa37a2001cc29006e019466d80cd1b72091411b82491c06000c0b086b50765000e0328cdb019a36e400182f880bb019466d80cd1b7200dc001805d04ce377c1228dd5185200c41208d99019241a46e382b7049208dc36585a322d207ec70181610d6a115a02ec06519b603346dc8037048200c47008d990d1a1c74389805d22ae37a202ecd990d1a1c843b4871d0e26019466d80cd1b7200dc12480c9006e10d421883eb083e36640328cdb019a36e4018805b185201747588df122d20ef41c4859b075d017616d90fb0b160172001c0031b8e028412f806519b603346dc803700b20324048863904f610d46ef8de905c207943908797006e00c470080610195000e0328cdb019a36e401b8c29011a019466d80cd1b72028412f80370062380406486390c6e09140578df1086a37a4001907b0366032e1208d9880071c843b481b7098e000c0c540af8c72032421b40a1806203248b48091089210da048c06519b603346dc803718520232031c2e101aa371c10b806280cb0194018814d22d10196048803718520192048c0370142377c5f18091006e021c0648c2904fe02ba050cdb904c2024401b808703b6) (ReplayFast.packedGroup 6 0x4632028c25f0012079c00f831101061a5c8038eb70462372c0e38d13057202a4006404784be00241498001060e020c72182450622462a022c6950089010e24f80f6807f196404e40398a460062004c009078600fa004ca35173600240438046801300fc000800915ba1f4c0d68fef175a1a5418d87df0daa2e1c2a4812723821de4177828f035600e2004cadd001200fc038849b00a228d400081f11566199c1788043245e1f7a028cb0d00a200fc19989bc80a32e6c02387d30e7a26f4586803f15ba183451a4043801201c401f8e0d0d362e8c3058042808f0024038803f1c1a14ac5d1804380862cd2004c009007d010e0218e67039e02144e940439cce3a2c10a80470086046c049404780da03b40368e8b1f5a419c734805101f203f40238695006a15a405d8c0e80a3399c0e783ab015611740284087800200fa037c6b3003d01b61d584fd1f39017683b910b00ba0052016c0010059017624d838709fa3aec25e4057a33e0ae48ce404982020b7c006401f803e4792017c05f00ba00bc034401f84b6015c043806d003e1af431a8089011600b4030809700de11cc05a901b19e60124075408b80ae021c04580410a2a280a044c089140d021e12d8087037a3e9a043c0870117015c00f825b0d7a18d4044c06f203605cc0c74087810e096c016826913c1021e12d8057001e14540568fa680ff01a4783807c803f1a5400f801480af1afc02b84dd0d7a17cc08b868680af015c03f86bf00ae06ac05b800f0d7a17cc09d83250cbe1a1c27480751d220b3203fc695062a024202bc6bd0c6a17cc786900d063a3b6432f805709fa005202bc68307d213a2026c19f01c600cc9368327033e49640454025804a02fa024d0d5026500fe04a80cf011100de109803e80630004041402d808204bc04340218d86008421f8a7d056a437403d80210d2a041c25c802c80431b0c31b90dd018e18642f98695020e41dc0ac8433004211b482f807b20ca01241d483ab0ba2013400280ef03de2b8c01880370221013677c868902e60c7419d82fc809343743618695020e00842f885e5085a41cc28184c4804317947ef40018672026c046832700ae3c1419c832d066e066442c8697044e465c7da811d03e201fc00a80190356032c0dd804d0042012430b80010231023602b8339065a0cdc0cc88590d2e024419c86a701fe02344d585150179023619c80c900ae0cb419b819910b20c9c353831f02b202340d18952811b1a9c19c832d066e015c0cc8859064e3ed41ba83590cde0c7c0ac869709320b240d1808d0759032602b8339065a0cdc0cc8859064e1a9c18f815901923ed41ba81770346254c4ac83ad0a3618cc4a780470055032602b8339065a0cdc0cc8859014b1a5c048c1bb002902360f9894c80af0ce401a40298052015a01ac0a5014600d404880190136150c046884f006a0244052809b035605ac0b984ae814b00d4046809b01923fd201ac019006a023405280cb065a145443f8015069a059c09187e4814b005434a8605011a0cb425380cb01360d2c28a8121101a204416b82230c6e061c0f9804907ee263430f847302461d343b6879b0f720e041c1843b0af602941038297076e0f4c0a185bb200616c408f41238da20cc4706800d1cd226e2090c32d044a1d348d1411d90fe0062059c173019235ba046c01901660232049c3ab0126021425e40d581aa026a01bc03714fd04460888a34822f3e3487b8f8a822b35ac6d88195199d04465c38a8516a600bc5d4410b899a0c440c641098676003207bc2ab021100be0ee8627005d015e57780570a2a2bc2078c825051103be405800501db05d45cd83d5171d03ae34381530d05039e21c81e081cb2654223817a81c7064c6ea400380060702026c0030099038600182c081b3000c23140d580060e92069c003083903460018410819f000c10f40cd80060622065c00301d5005600180148193000c8d340c380062d02057c00315d102b600189e68147000c36340a180062eca04fc003159502660018ade812f000c57d409580062ee2048c003137d023e001895c811b000c4b940898006275a043c003146d02060018b0e80fb000c572407780062af2034c003176d019e0018bba80cb000c52d406380062baa030c0031631017e0018b9080bb000c5af405b80062a2a02cc00315a5015e0018af480ab000c5d2405380060d0a025c2811c99012600c80ed008a045200bc003002d00f669a8183191d00b60bc811c8043000c59180f680270b5403c4003a13e05cc0d581a9005a15b484f802d0096039c0248345002600640d4803d104a00840018d7b1bfa343c07884ef09e613c408886fd0dd22ec465580530e9a1d2c39f81ad00aa3fec4ba4055803206a4016882506523cf414d88a51351014e0018053065237541c0824b05763662029c7ff12e230dc14a82f507090126025802107be016400c836703520362009c6150d4a06a4016856d007a0acc464804b00260cfc00c8021035218543498049053607641b9404b835200b401e8825066a15b46bd8dd5067e015441981171bbe145c02d403d835200b459488250ada00f419f805500c2377a01ec03d0096042c0d4802d165215b44128d7b0d2637540c08cab033e065c02989f080ab06a4870404b835200b42b6882501c901260d4802d02d2026a010c04b0042))) (q (q (ReplayFast.packedGroup 5 0xc051803a809303547a9819f081d011e35b80a28067020c7d383771b9500be00180a28057030406a402382e6014c0d580e1183606ac0708023005500b61f980b0805700ac0d580e1006a0354016846f119200cc0ab8d6f183606540cf8cd2805b06ac0708dd50d6e0dc2015c0e10105009609c8686804700d406a8193078223240cf80328043180400a401f835603c200cc0a31f4d005e0518082801b06e40c840038006005c1b58003001a3f9c00bc2d7019a2a0c291805a801b032c117815d0d2e15ac04882af00de03ca005c52b159d000e00f825f20ba401c00b86970012390c0069197046200840208019001e002c00181350d6e1ad426680e3048e07da010c25f003e00348cb82311c86417480380090042008c00580d88047008400f825f200e005c34b800d232e071c72180090d6e1ad4011810308d20914072402184be007c00691970462005c721822720ba401c004809b00161adc35a8023004a00841914025855a0abc07980ca80174074012846900161a22012d1d109060abc098402188d20a6a006c01f04be005c72190070012453400686b70d6a0c4418c87cd0046008402080191c9a042c00181cd1d85008e82e905f03f241d2010c29b014a0012006c01f002e00341238023002a008406540238d2e1acc18b810722f1003600f825f200e005c34b8faf038e45347218227063a1f3411882af001a1acc8bc82db041a277404d835500910036721800921ba017482f80050d12039c10c802d1d86015c05c800c803f002414980170d2e035400f80250d6e06ac01181b5020e4052012c1ab003e035412f91a1116a2f8c06390dd0622051a00fc6970356007c0d0831b05da003a00fc0170d6e03540d5825f0b22007c08a8eef0f9a442c007807b06f5007e00f910b018a01cc07d401f826a04dc0398024802f005c7d4877d003e00243558047008201f4007802e802f002412f802b00a20a4c18390071d6e03a402f90d51eda417c00b80d709ba0b3202fc0e900120014343405180120a4c015801f008e0144157807d00820d141139197064601dc007832705e2017c1be872f2001011e023801880a3007c020802b0d720d1412f800900fa014403b82f100d201b48038eb701d2036c0988f5280db007c1a280690d2e01b40aa84dd069d01a603e807705e20a84034807f0b7a16ec20980a080db007c02086b904be1a5c036804104be1a5c09f82ad061e06742d985cf014e2f8c10280df20d501b632f819b22de1734343807520d6081405f80f522cd01468cb802b803e1ae41a28697001201440f8810703361a1c34182ef0b76002414983850ea21dbc01587a30186) (ReplayFast.packedGroup 4 0xdd4019401f8356005434a80fd003e0094344864b01aa000c011800b06a2009c0148dcd024a011c02540298c6e008c34a832b055207d4014402786da083c02740258d2a04e40fe401f8d2a1a1c01281fc802b06ac00a8003014602a200ac1730205001e61780068027005401a80030026007a00ac0350026005434b810e802700bc01a400f804e023c00781ab00fa30bc2968012804f002c06a8031004e0d6401581ab1f4e30bc7db8006805700d41168108804f002c015400f8016003c013802ba4e6257a013c03101aa0d647d38fb70ade0012007c00b035630bc06a806300fa023c15f80d3021e15c2005c00b004e000c01a802b0ad614bc007402b82e60012013c09900fa145c047400b804e002c01c8ad88017009c00480030d2a1454563826914a607cc00540278006035404f802700ca02bc184808e804f01f434a80990a26004e0f98058800f06bc0e2918a800b0014003864b002a12fc7e586fa800f00140d081ab01aa04b434a800700d630a2003c013089630a434a865901aa044c41284e50012001c0c240138d2a1a5c002888b1066303c03583cd004e3012002c03b004606ac028869501aa032c266802b002a010c9098009006a0014026801305d612fa009c695033e12740b780450516004c104405186e200aa01dc0d50356)) (q (ReplayFast.packedGroup 3 0x1adc01180150906067c03c803d05a21a24024802d001a006c171800a802b1a54325802106350046051800781aa003c0d58006801f000400886a701463edc0074011802a00440688066802b14bc0008041002a00447db8018802b0074008c00302e5003e06a83591f4d00060d58015001e0004001814f0282041401f818a80030054007814f006e06ac01182c70002005c34a8011010619f42cf801f004a14bc6c88dcf1bae163c02a402580820374584401f8a2e010429180b3004900061958001003d009628b8060803f018428b8080801f005400f80a3021a06ac6a98dcb001e0c041718de306ea09cc12a400f801e) (ReplayFast.packedGroup 0 0x4c004800f0002035400280070356004434a800308d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24559 : (runProg 6 (evenMask 217) (s24559,get4 s24559 0) p24559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h79 h86 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3996 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z4967 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z7486 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),(R Z4362 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,Z5283,Z1172,Z1172⟩,⟨Z2053,(R Z6710 u64 64),Z2053,Z2053⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z427 65),Z4730,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1450,(R Z5547 u120 120),Z1450,Z1450⟩,⟨(R u124 Z2278 124),(R Z7070 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3420⟩,⟨⟨Z660,(R Z4843 u78 78),Z660,Z660⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5785 u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4044 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1043 53),(R Z5011 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,(R Z6322 u16 16),Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z7582,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z250,(R Z4482 u109 109),Z250,Z250⟩,⟨(R u57 Z1239 57),(R Z5366 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6784 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3206 u122 122)⟩,⟨⟨(R Z491 u78 78),(R (R Z4769 u78 78) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1497,Z5657,Z1497,Z1497⟩,⟨(R u46 Z2357 46),Z7119,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3506⟩,⟨⟨Z725,(R Z4862 u78 78),Z725,Z725⟩,⟨Z1735,(R Z5823 u109 109),Z1735,Z1735⟩,⟨(R Z2611 u122 122),(R Z7413 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4114 u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5040 u79 79) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2004,Z6406,Z2004,Z2004⟩,⟨(R Z2880 u64 64),(R Z7677 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4590 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1311,Z5410,Z1311,Z1311⟩,⟨(R Z2186 u122 122),(R Z6886 u16 16),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3261⟩,⟨⟨(R u4 Z561 4),(R Z4794 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1544 86),Z5696,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2404,(R Z7190 u16 16),Z2404,Z2404⟩,Z3593⟩,⟨⟨Z873,(R (R Z4882 u78 78) u109 109),Z873,Z873⟩,⟨Z1790,(R Z5970 u16 16),Z1790,Z1790⟩,⟨Z2672,(R Z7435 u16 16),Z2672,Z2672⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4290,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5231 u120 120),Z1134,Z1134⟩,⟨Z2024,Z6510,Z2024,Z2024⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u68 Z372 68),(R Z4654 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,(R (R Z5488 u91 91) u112 112),Z1346,Z1346⟩,⟨Z2226,Z6968,Z2226,Z2226⟩,Z3359⟩,⟨⟨Z606,(R Z4814 u78 78),Z606,Z606⟩,⟨Z1567,(R Z5737 u112 112),Z1567,Z1567⟩,⟨Z2420,(R Z7264 u64 64),Z2420,Z2420⟩,Z3644⟩,⟨⟨Z940,(R (R Z4929 u79 79) u109 109),Z940,Z940⟩,⟨(R u4 Z1838 4),Z6126,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z7459 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z4977 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),Z6260,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),Z7503,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4386,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z5294 u112 112) u120 120),Z1178,Z1178⟩,⟨(R Z2078 u112 112),Z6734,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z436,(R (R Z4737 u78 78) u79 79),Z436,Z436⟩,⟨Z1471,(R (R Z5559 u109 109) u112 112),Z1471,Z1471⟩,⟨(R u46 Z2299 46),(R Z7074 u16 16),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3430⟩,⟨⟨(R u46 Z670 46),(R Z4848 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1659,(R Z5794 u109 109),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4056 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5020 u79 79),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1973,(R Z6340 u16 16),Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z7634,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4510,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u121 Z1270 121),(R Z5378 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2141 46),(R Z6788 u16 16),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R Z3232 u64 64)⟩,⟨⟨Z514,(R (R Z4776 u78 78) u109 109),Z514,Z514⟩,⟨(R u32 Z1501 32),(R Z5665 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2361 46),Z7126,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3540⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4867 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1749,(R (R Z5828 u109 109) u120 120),Z1749,Z1749⟩,⟨Z2635,(R Z7420 u16 16),Z2635,Z2635⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4198,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z5053 u79 79) u120 120),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2009,Z6442,Z2009,Z2009⟩,⟨(R u57 Z2918 57),Z7699,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R (R Z4621 u109 109) u112 112),Z334,Z334⟩,⟨Z1319,(R (R Z5424 u91 91) u112 112),Z1319,Z1319⟩,⟨Z2194,(R Z6917 u16 16),Z2194,Z2194⟩,Z3317⟩,⟨⟨(R u68 Z580 68),(R (R Z4799 u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),Z5720,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2408,(R Z7194 u16 16),Z2408,Z2408⟩,Z3613⟩,⟨⟨(R Z890 u22 22),(R (R Z4887 u78 78) u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1814,Z5990,Z1814,Z1814⟩,⟨(R Z2691 u60 60),(R Z7442 u16 16),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4306,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z5251 u112 112),Z1151,Z1151⟩,⟨Z2028,Z6622,Z2028,Z2028⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z379 68),(R Z4666 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R (R Z5504 u91 91) u120 120),Z1363,Z1363⟩,⟨(R Z2239 u123 123),Z6986,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3376⟩,⟨⟨Z612,(R (R Z4818 u78 78) u109 109),Z612,Z612⟩,⟨Z1572,(R (R Z5761 u109 109) u112 112),Z1572,Z1572⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7282 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3651⟩,⟨⟨(R Z964 u91 91),(R (R Z4937 u79 79) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),Z6150,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z7465 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4019 u78 78) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R Z4994 u79 79) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1939 46),(R Z6294 u16 16),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7516,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4394 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1190 32),(R Z5317 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6758,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z462,(R (R (R Z4743 u78 78) u79 79) u109 109),Z462,Z462⟩,⟨Z1476,(R Z5565 u109 109),Z1476,Z1476⟩,⟨(R u46 Z2349 46),(R Z7080 u16 16),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3488⟩,⟨⟨Z717,(R Z4853 u78 78),Z717,Z717⟩,⟨(R u65 Z1692 65),(R Z5800 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R Z7401 u16 16),Z2581,Z2581⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4074 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5029 u79 79) u109 109) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7658,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4558 u109 109),Z281,Z281⟩,⟨(R Z1282 u91 91),(R Z5391 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2151,Z6798,Z2151,Z2151⟩,Z3237⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4785 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1507,(R (R Z5680 u109 109) u112 112),Z1507,Z1507⟩,⟨(R u46 Z2365 46),Z7150,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3574⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4872 u78 78) u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1762,(R Z5838 u112 112),Z1762,Z1762⟩,⟨(R Z2660 u123 123),(R Z7425 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1122 86),Z5203,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2013,Z6470,Z2013,Z2013⟩,⟨(R u57 Z2927 57),Z7745,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4626 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R Z5448 u91 91),Z1326,Z1326⟩,⟨Z2210,(R Z6935 u16 16),Z2210,Z2210⟩,Z3331⟩,⟨⟨(R u68 Z587 68),(R (R Z4804 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1559 32),(R (R Z5725 u109 109) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2412,(R Z7200 u16 16),Z2412,Z2412⟩,Z3617⟩,⟨⟨(R u86 Z901 86),(R Z4893 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2715 u120 120),(R Z7447 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4328 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨Z2033,Z6646,Z2033,Z2033⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z392 1),Z4676,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1395 32),(R Z5525 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2247,(R Z7021 u64 64),Z2247,Z2247⟩,Z3384⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4822 u78 78) u120 120),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5768 u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7298 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3684⟩,⟨⟨(R Z969 u91 91),(R (R Z4948 u79 79) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),Z6182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z7471 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4023 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z5002 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R Z6310 u16 16),Z1954,Z1954⟩,⟨Z2806,Z7536,Z2806,Z2806⟩⟩,⟨⟨Z225,(R Z4406 u120 120),Z225,Z225⟩,⟨(R u86 Z1209 86),Z5338,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2095 57),(R Z6780 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3158⟩,⟨⟨Z476,(R (R (R Z4747 u78 78) u79 79) u120 120),Z476,Z476⟩,⟨Z1485,(R Z5570 u112 112),Z1485,Z1485⟩,⟨(R u46 Z2353 46),Z7093,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3495⟩,⟨⟨Z721,(R Z4858 u78 78),Z721,Z721⟩,⟨(R u65 Z1703 65),(R (R Z5818 u109 109) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u122 122),(R Z7408 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4092 u79 79) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1107 86),(R (R Z5035 u79 79) u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1995,Z6374,Z1995,Z1995⟩,⟨(R u117 Z2848 117),(R Z7666 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z303,Z4566,Z303,Z303⟩,⟨Z1300,(R Z5398 u112 112),Z1300,Z1300⟩,⟨Z2171,Z6833,Z2171,Z2171⟩,Z3257⟩,⟨⟨(R u4 Z548 4),(R Z4790 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1516 32),(R Z5687 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 Z2370 46),Z7185,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3585⟩,⟨⟨(R u65 Z845 65),(R (R Z4877 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5848 u112 112) u120 120),Z1782,Z1782⟩,⟨(R Z2665 u123 123),(R Z7431 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4258,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1126 86),(R Z5217 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2020,Z6494,Z2020,Z2020⟩,⟨(R u121 Z2940 121),(R Z7807 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4644 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1337 u122 122),(R (R (R Z5481 u91 91) u109 109) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2219,(R Z6940 u16 16),Z2219,Z2219⟩,Z3352⟩,⟨⟨Z599,(R (R Z4808 u78 78) u91 91),Z599,Z599⟩,⟨(R u32 Z1563 32),(R Z5732 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2416,Z7221,Z2416,Z2416⟩,Z3633⟩,⟨⟨Z914,(R (R Z4900 u78 78) u120 120),Z914,Z914⟩,⟨(R u4 Z1833 4),Z6078,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R (R Z7452 u16 16) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4342 u91 91) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,(R Z5270 u112 112),Z1163,Z1163⟩,⟨Z2046,(R Z6670 u64 64),Z2046,Z2046⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u60 60),(R Z5538 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2267 u60 60),Z7047,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3413⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4839 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1611 32),(R Z5773 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u46 Z2465 46),(R Z7302 u16 16),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3691⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4959 u79 79) u91 91) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R Z7477 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R (R Z4971 u79 79) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6234 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R (R Z7487 u16 16) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4374,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1174,(R (R Z5285 u109 109) u112 112),Z1174,Z1174⟩,⟨Z2056,(R Z6716 u16 16),Z2056,Z2056⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z4734 u78 78) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1455,Z5550,Z1455,Z1455⟩,⟨(R u124 Z2282 124),(R Z7071 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3424⟩,⟨⟨(R u46 Z661 46),(R Z4844 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5788,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7353,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4046 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5013 u79 79) u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1969,(R Z6326 u16 16),Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z7586,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4486 u112 112),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u57 Z1242 57),Z5371,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z6785 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z492 u78 78),(R Z4770 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1498,Z5661,Z1498,Z1498⟩,⟨(R u46 Z2358 46),Z7120,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3536⟩,⟨⟨(R Z728 u16 16),(R Z4863 u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1738,(R (R Z5824 u109 109) u120 120),Z1738,Z1738⟩,⟨Z2613,(R Z7414 u16 16),Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R Z4116 u79 79),Z88,Z88⟩,⟨(R u86 Z1115 86),(R (R Z5041 u79 79) u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2005,Z6414,Z2005,Z2005⟩,⟨(R Z2881 u64 64),(R Z7686 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,(R Z4594 u112 112),Z330,Z330⟩,⟨Z1315,(R Z5414 u120 120),Z1315,Z1315⟩,⟨(R (R Z2187 u110 110) u122 122),Z6895,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u4 Z566 4),(R (R Z4795 u78 78) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5710 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2405,(R Z7191 u16 16),Z2405,Z2405⟩,Z3594⟩,⟨⟨(R Z885 u22 22),(R (R Z4883 u78 78) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1802,Z5974,Z1802,Z1802⟩,⟨Z2678,(R Z7436 u16 16),Z2678,Z2678⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4292,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,Z5233,Z1135,Z1135⟩,⟨Z2025,Z6526,Z2025,Z2025⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z373 68),(R Z4656 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1347,Z1347⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,Z3372⟩,⟨⟨Z607,(R Z4815 u78 78),Z607,Z607⟩,⟨Z1568,(R Z5753 u109 109),Z1568,Z1568⟩,⟨Z2421,Z7266,Z2421,Z2421⟩,Z3645⟩,⟨⟨Z941,(R (R Z4930 u79 79) u112 112),Z941,Z941⟩,⟨(R u68 Z1848 68),Z6130,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z7460 u16 16) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4010 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z4978 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6266,Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z7511 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4390 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R Z5296 u112 112),Z1179,Z1179⟩,⟨(R Z2079 u120 120),Z6740,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z440,(R (R Z4739 u78 78) u79 79),Z440,Z440⟩,⟨Z1472,(R Z5560 u109 109),Z1472,Z1472⟩,⟨(R u46 Z2302 46),(R Z7076 u16 16),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3441⟩,⟨⟨(R u46 Z671 46),(R Z4849 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u1 Z1663 1),(R Z5795 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7387 u64 64),Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z5021 u79 79) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),(R Z6342 u16 16),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2821 53),Z7641,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4520,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1271 121),Z5380,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2143 46),(R Z6790 u16 16),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R Z3233 u64 64)⟩,⟨⟨Z515,(R (R Z4777 u78 78) u112 112),Z515,Z515⟩,⟨(R u32 Z1503 32),Z5670,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u46 Z2362 46),Z7128,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3563⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4868 u78 78) u109 109),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1755,(R (R Z5833 u109 109) u120 120),Z1755,Z1755⟩,⟨Z2639,(R (R Z7422 u16 16) u64 64),Z2639,Z2639⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4222 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),Z5197,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2010,Z6450,Z2010,Z2010⟩,⟨(R u57 Z2920 57),Z7702,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4622 u109 109) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1320,(R Z5429 u91 91),Z1320,Z1320⟩,⟨Z2196,(R Z6931 u64 64),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u68 Z581 68),(R (R Z4801 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1556 32),(R Z5721 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2409,(R Z7196 u16 16),Z2409,Z2409⟩,Z3614⟩,⟨⟨(R u86 Z891 86),(R (R Z4888 u78 78) u112 112),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1815,Z6002,Z1815,Z1815⟩,⟨(R u124 Z2694 124),(R (R Z7443 u16 16) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4310,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,Z5259,Z1153,Z1153⟩,⟨Z2029,Z6630,Z2029,Z2029⟩,(R u57 Z2955 57)⟩,⟨⟨Z384,(R Z4667 u112 112),Z384,Z384⟩,⟨Z1364,(R Z5508 u91 91),Z1364,Z1364⟩,⟨(R Z2241 u123 123),Z6993,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3378⟩,⟨⟨Z615,(R (R Z4819 u78 78) u112 112),Z615,Z615⟩,⟨Z1594,(R (R Z5764 u109 109) u120 120),Z1594,Z1594⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z7295 u16 16),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3675⟩,⟨⟨Z966,(R Z4938 u79 79),Z966,Z966⟩,⟨(R u68 Z1857 68),Z6162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z7466 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4020 u78 78) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R (R Z4995 u79 79) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1942 46),(R Z6298 u16 16),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2787 117),Z7520,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4395 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R (R Z5320 u91 91) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R Z6763 u64 64),Z2083,Z2083⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z464,(R (R (R Z4744 u78 78) u79 79) u112 112),Z464,Z464⟩,⟨Z1478,(R Z5566 u112 112),Z1478,Z1478⟩,⟨(R u46 Z2350 46),(R (R Z7081 u16 16) u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3489⟩,⟨⟨Z718,(R Z4854 u78 78),Z718,Z718⟩,⟨(R u65 Z1694 65),(R Z5801 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R Z7402 u16 16),Z2582,Z2582⟩,Z3743⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4080 u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5030 u79 79) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1982,Z6354,Z1982,Z1982⟩,⟨(R u117 Z2845 117),(R Z7659 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z291,(R Z4560 u109 109),Z291,Z291⟩,⟨Z1288,(R (R Z5393 u109 109) u120 120),Z1288,Z1288⟩,⟨(R u46 Z2154 46),Z6821,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3245⟩,⟨⟨(R Z543 u91 91),(R Z4787 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1510,(R Z5682 u109 109),Z1510,Z1510⟩,⟨(R u46 Z2366 46),Z7160,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R Z4874 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5841 u112 112),Z1763,Z1763⟩,⟨(R Z2661 u123 123),(R Z7426 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4246,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z5214 u91 91) u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2014,Z6474,Z2014,Z2014⟩,⟨(R u57 Z2928 57),Z7797,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4628 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R Z5452 u91 91),Z1328,Z1328⟩,⟨Z2215,(R Z6936 u16 16),Z2215,Z2215⟩,Z3337⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1560 32),(R (R Z5728 u109 109) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2413,(R (R Z7201 u16 16) u64 64),Z2413,Z2413⟩,Z3619⟩,⟨⟨(R u86 Z903 86),(R (R Z4894 u78 78) u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1827 4),(R Z6042 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R Z7448 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4330 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R Z5264 u120 120),Z1160,Z1160⟩,⟨Z2038,Z6654,Z2038,Z2038⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z398 1),(R Z4678 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1400 32),(R Z5528 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2249,(R Z7026 u64 64),Z2249,Z2249⟩,Z3385⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4824 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5769 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u46 Z2455 46),(R Z7299 u16 16),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3686⟩,⟨⟨Z970,(R Z4951 u79 79),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6186,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7472 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z5004 u79 79) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,(R Z6312 u16 16),Z1957,Z1957⟩,⟨(R u53 Z2807 53),Z7567,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,Z4414,Z228,Z228⟩,⟨(R u86 Z1211 86),Z5339,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2112 121),(R Z6781 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3180 u64 64)⟩,⟨⟨Z482,(R (R Z4749 u78 78) u79 79),Z482,Z482⟩,⟨Z1487,(R Z5571 u112 112),Z1487,Z1487⟩,⟨(R u46 Z2354 46),Z7109,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3498⟩,⟨⟨Z722,(R Z4859 u78 78),Z722,Z722⟩,⟨Z1706,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1706,Z1706⟩,⟨(R Z2608 u122 122),(R Z7409 u16 16),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4094 u79 79) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z5036 u79 79) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1998,Z6378,Z1998,Z1998⟩,⟨(R Z2857 u120 120),Z7667,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z304,(R Z4574 u120 120),Z304,Z304⟩,⟨Z1302,(R (R Z5399 u112 112) u120 120),Z1302,Z1302⟩,⟨Z2177,(R Z6862 u64 64),Z2177,Z2177⟩,(R Z3258 u123 123)⟩,⟨⟨(R u4 Z554 4),(R (R Z4791 u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u86 Z1531 86),(R Z5688 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2401,(R Z7187 u64 64),Z2401,Z2401⟩,Z3586⟩,⟨⟨(R u65 Z851 65),(R (R Z4878 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5852 u112 112),Z1787,Z1787⟩,⟨Z2666,(R Z7432 u16 16),Z2666,Z2666⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4274,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1127 86),(R Z5220 u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2021,Z6498,Z2021,Z2021⟩,⟨(R u121 Z2942 121),(R Z7822 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4646 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1338 u122 122),(R (R Z5482 u91 91) u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2220,(R Z6943 u16 16),Z2220,Z2220⟩,Z3353⟩,⟨⟨Z602,(R (R (R Z4809 u78 78) u91 91) u120 120),Z602,Z602⟩,⟨Z1564,(R Z5733 u112 112),Z1564,Z1564⟩,⟨Z2417,Z7232,Z2417,Z2417⟩,Z3635⟩,⟨⟨Z917,(R Z4903 u78 78),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z6110 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R Z7455 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4344 u91 91) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,Z5276,Z1164,Z1164⟩,⟨Z2047,(R Z6672 u64 64),Z2047,Z2047⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1435 124),Z5540,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2268 u60 60),(R Z7053 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3415⟩,⟨⟨Z657,(R Z4840 u78 78),Z657,Z657⟩,⟨(R u32 Z1617 32),Z5777,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7304 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3696⟩,⟨⟨(R u4 Z980 4),(R (R Z4960 u79 79) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6210,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R (R Z7478 u16 16) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4005 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R Z4972 u79 79) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z6236 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R (R Z7488 u16 16) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4382,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,(R (R Z5288 u109 109) u120 120),Z1175,Z1175⟩,⟨Z2060,Z6732,Z2060,Z2060⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z4735 u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z5551 u109 109),Z1469,Z1469⟩,⟨(R u124 Z2284 124),(R Z7072 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3427⟩,⟨⟨(R u46 Z662 46),(R (R Z4845 u78 78) u120 120),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5789 u109 109) u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7354,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4048 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5014 u79 79) u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1971 u110 110),(R Z6330 u16 16),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),Z7599,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z253 u22 22),Z4490,(R Z253 u22 22),(R Z253 u22 22)⟩,⟨(R u57 Z1248 57),(R Z5375 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u109 109),(R Z6786 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z493,(R Z4772 u78 78),Z493,Z493⟩,⟨Z1499,Z5662,Z1499,Z1499⟩,⟨(R u46 Z2359 46),Z7122,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3538⟩,⟨⟨(R Z729 u16 16),(R (R Z4864 u78 78) u120 120),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1743,(R Z5826 u109 109),Z1743,Z1743⟩,⟨Z2623,(R Z7415 u16 16),Z2623,Z2623⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4190,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),(R Z5045 u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2007,Z6418,Z2007,Z2007⟩,⟨(R Z2883 u64 64),Z7688,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),Z4602,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1316,(R Z5419 u91 91),Z1316,Z1316⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6902 u16 16),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z574 68),(R Z4797 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R Z5717 u109 109),Z1553,Z1553⟩,⟨Z2406,(R Z7192 u16 16),Z2406,Z2406⟩,Z3595⟩,⟨⟨(R Z887 u22 22),(R (R Z4884 u78 78) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,Z5982,Z1808,Z1808⟩,⟨Z2679,(R Z7438 u16 16),Z2679,Z2679⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4296,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5234,Z1137,Z1137⟩,⟨Z2026,Z6542,Z2026,Z2026⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4658 u112 112) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,(R (R Z5492 u91 91) u112 112),Z1349,Z1349⟩,⟨(R Z2236 u123 123),Z6979,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3373⟩,⟨⟨Z608,(R Z4816 u78 78),Z608,Z608⟩,⟨Z1569,(R Z5754 u112 112),Z1569,Z1569⟩,⟨Z2425,(R Z7271 u64 64),Z2425,Z2425⟩,Z3647⟩,⟨⟨Z942,(R (R Z4933 u79 79) u120 120),Z942,Z942⟩,⟨(R u68 Z1851 68),Z6142,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z7461 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4017 u78 78) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z4991 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1935 46),Z6270,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2784 117),Z7512,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4392 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1181,(R Z5303 u120 120),Z1181,Z1181⟩,⟨(R (R Z2080 u112 112) u120 120),Z6742,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z459,(R (R Z4740 u78 78) u79 79),Z459,Z459⟩,⟨Z1473,(R (R Z5562 u109 109) u120 120),Z1473,Z1473⟩,⟨(R u46 Z2304 46),(R Z7077 u16 16),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3460⟩,⟨⟨(R u46 Z672 46),(R (R Z4851 u78 78) u109 109),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u1 Z1668 1),(R Z5797 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2575,(R Z7399 u16 16),Z2575,Z2575⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R Z5022 u79 79) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1975 u110 110),(R (R Z6346 u16 16) u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2822 53),Z7643,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4524 u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),(R Z6791 u16 16),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z3234 u64 64)⟩,⟨⟨Z517,(R Z4782 u78 78),Z517,Z517⟩,⟨(R u32 Z1504 32),(R Z5672 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2363 46),Z7131,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3566⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z4869 u78 78) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1760,(R (R Z5834 u109 109) u120 120),Z1760,Z1760⟩,⟨Z2649,(R Z7423 u16 16),Z2649,Z2649⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4226 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1120 86),Z5199,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2011,Z6462,Z2011,Z2011⟩,⟨(R u57 Z2921 57),Z7707,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4623 u109 109) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,(R Z5430 u91 91),Z1322,Z1322⟩,⟨Z2198,(R Z6932 u16 16),Z2198,Z2198⟩,Z3325⟩,⟨⟨(R u68 Z583 68),(R (R Z4802 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),Z5723,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2410,(R Z7197 u16 16),Z2410,Z2410⟩,Z3615⟩,⟨⟨(R u86 Z895 86),(R (R Z4890 u78 78) u120 120),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1816,Z6006,Z1816,Z1816⟩,⟨(R u124 Z2700 124),(R Z7444 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4314 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1155,(R Z5260 u109 109),Z1155,Z1155⟩,⟨Z2030,Z6634,Z2030,Z2030⟩,(R u57 Z2956 57)⟩,⟨⟨Z387,(R Z4670 u112 112),Z387,Z387⟩,⟨Z1367,Z5521,Z1367,Z1367⟩,⟨Z2242,Z7006,Z2242,Z2242⟩,Z3380⟩,⟨⟨Z621,(R Z4820 u78 78),Z621,Z621⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5766 u109 109),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z7296 u16 16),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3682⟩,⟨⟨(R Z967 u91 91),(R (R Z4944 u79 79) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R Z6174 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z7467 u16 16) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4021 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4996 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1947,(R Z6302 u16 16),Z1947,Z1947⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7522,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4396 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),(R Z5333 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2086 57),(R Z6764 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z466,(R (R Z4745 u78 78) u79 79),Z466,Z466⟩,⟨Z1479,(R Z5567 u112 112),Z1479,Z1479⟩,⟨(R u46 Z2351 46),Z7086,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3491⟩,⟨⟨Z719,(R (R Z4855 u78 78) u120 120),Z719,Z719⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,(R Z7403 u16 16),Z2598,Z2598⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4084 u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1104 86),(R (R (R Z5032 u79 79) u109 109) u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1984,Z6358,Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z7661,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z301,(R Z4562 u112 112),Z301,Z301⟩,⟨Z1290,(R Z5395 u109 109),Z1290,Z1290⟩,⟨Z2164,Z6823,Z2164,Z2164⟩,Z3246⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4788 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1512 32),(R (R Z5683 u109 109) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2367 46),(R Z7173 u16 16),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3577⟩,⟨⟨(R u65 Z840 65),(R Z4875 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R (R Z5843 u112 112) u120 120),Z1764,Z1764⟩,⟨Z2662,(R Z7428 u16 16),Z2662,Z2662⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4250,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1124 86),(R (R Z5215 u91 91) u112 112),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2016,Z6486,Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z7801,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4634 u109 109) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R (R Z5466 u91 91) u112 112),Z1331,Z1331⟩,⟨Z2216,(R Z6937 u16 16),Z2216,Z2216⟩,Z3339⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1561 32),(R Z5730 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2414,Z7205,Z2414,Z2414⟩,Z3620⟩,⟨⟨Z905,(R Z4897 u78 78),Z905,Z905⟩,⟨(R u4 Z1828 4),(R Z6044 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z7450 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4334 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z2040,Z6662,Z2040,Z2040⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z405 1),Z4686,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1405 32),Z5530,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2264,(R Z7035 u64 64),Z2264,Z2264⟩,Z3386⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4825 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5770 u112 112) u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u46 Z2456 46),(R Z7300 u16 16),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3689⟩,⟨⟨(R u4 Z973 4),(R (R Z4952 u79 79) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R Z7474 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4030 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z5005 u79 79) u112 112),Z1018,Z1018⟩,⟨Z1962,(R Z6314 u16 16),Z1962,Z1962⟩,⟨(R u53 Z2808 53),Z7575,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z243,Z4418,Z243,Z243⟩,⟨(R (R Z1233 u96 96) u120 120),Z5352,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),(R Z6782 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3199⟩,⟨⟨(R Z487 u78 78),(R (R Z4750 u78 78) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1495,(R Z5655 u109 109),Z1495,Z1495⟩,⟨(R u46 Z2355 46),Z7112,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3500⟩,⟨⟨Z723,(R (R Z4860 u78 78) u109 109),Z723,Z723⟩,⟨Z1712,(R (R Z5821 u109 109) u112 112),Z1712,Z1712⟩,⟨Z2609,(R Z7411 u16 16),Z2609,Z2609⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4100 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z5037 u79 79) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2001,Z6394,Z2001,Z2001⟩,⟨Z2865,Z7675,Z2865,Z2865⟩⟩,⟨⟨Z317,Z4582,Z317,Z317⟩,⟨Z1305,(R Z5401 u112 112),Z1305,Z1305⟩,⟨(R (R Z2183 u110 110) u122 122),Z6871,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u4 Z555 4),(R (R Z4792 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R Z5691 u112 112),Z1533,Z1533⟩,⟨Z2402,(R Z7188 u16 16),Z2402,Z2402⟩,Z3589⟩,⟨⟨Z859,(R (R (R Z4879 u78 78) u109 109) u120 120),Z859,Z859⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨Z2667,(R (R Z7433 u16 16) u64 64),Z2667,Z2667⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4282 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1128 86),(R Z5227 u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2022,Z6502,Z2022,Z2022⟩,⟨(R u121 Z2943 121),(R Z7831 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4648 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u122 122),(R (R (R Z5484 u91 91) u109 109) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2222,(R Z6944 u16 16),Z2222,Z2222⟩,Z3355⟩,⟨⟨Z603,(R (R Z4811 u78 78) u91 91),Z603,Z603⟩,⟨Z1565,(R (R Z5734 u112 112) u120 120),Z1565,Z1565⟩,⟨Z2418,Z7242,Z2418,Z2418⟩,Z3639⟩,⟨⟨Z935,(R (R Z4922 u79 79) u91 91),Z935,Z935⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R Z7456 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4346 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R Z5277 u109 109),Z1165,Z1165⟩,⟨Z2050,Z6678,Z2050,Z2050⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z422 65),(R Z4714 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5543 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2271 124),Z7062,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3417⟩,⟨⟨Z658,(R (R Z4841 u78 78) u109 109),Z658,Z658⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5778,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2507,(R Z7305 u16 16),Z2507,Z2507⟩,Z3719⟩,⟨⟨(R u4 Z982 4),(R (R Z4961 u79 79) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z6214,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z7480 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R (R Z4975 u79 79) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6246,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),Z7491,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4384,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R Z5290 u109 109),Z1177,Z1177⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6733 u16 16),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R Z5552 u112 112),Z1470,Z1470⟩,⟨(R Z2290 u112 112),(R Z7073 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3428⟩,⟨⟨Z669,(R Z4847 u78 78),Z669,Z669⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5792 u109 109) u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4054 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5019 u79 79),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1972 u110 110),(R Z6338 u16 16),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),Z7602,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4498 u120 120),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u121 Z1268 121),Z5376,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z6787 u16 16),Z2136,Z2136⟩,Z3211⟩,⟨⟨Z512,(R Z4773 u78 78),Z512,Z512⟩,⟨Z1500,(R Z5664 u109 109),Z1500,Z1500⟩,⟨(R u46 Z2360 46),Z7123,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3539⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4866 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1746,(R Z5827 u109 109),Z1746,Z1746⟩,⟨Z2634,(R Z7417 u16 16),Z2634,Z2634⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1117 86),(R (R Z5052 u79 79) u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2008,Z6426,Z2008,Z2008⟩,⟨(R u57 Z2917 57),Z7691,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4606 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1317,(R (R Z5423 u91 91) u109 109),Z1317,Z1317⟩,⟨Z2189,(R Z6916 u64 64),Z2189,Z2189⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z577 68),(R Z4798 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1554 32),(R Z5718 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2407,(R Z7193 u16 16),Z2407,Z2407⟩,Z3596⟩,⟨⟨Z888,(R (R (R Z4885 u78 78) u112 112) u120 120),Z888,Z888⟩,⟨Z1813,Z5986,Z1813,Z1813⟩,⟨(R Z2690 u60 60),(R Z7441 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4298 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨Z2027,Z6562,Z2027,Z2027⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z378 68),(R Z4665 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,(R (R Z5493 u91 91) u112 112),Z1358,Z1358⟩,⟨(R Z2238 u123 123),Z6980,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3375⟩,⟨⟨Z609,(R Z4817 u78 78),Z609,Z609⟩,⟨Z1570,Z5759,Z1570,Z1570⟩,⟨Z2444,Z7272,Z2444,Z2444⟩,Z3649⟩,⟨⟨Z956,(R Z4935 u79 79),Z956,Z956⟩,⟨(R u68 Z1853 68),Z6146,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z7462 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4018 u78 78) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4992 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6284,Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z7513,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4393 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6749 u16 16),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z461,(R (R Z4741 u78 78) u79 79),Z461,Z461⟩,⟨Z1474,(R Z5564 u109 109),Z1474,Z1474⟩,⟨Z2321,(R Z7079 u16 16),Z2321,Z2321⟩,Z3465⟩,⟨⟨Z716,(R (R Z4852 u78 78) u112 112),Z716,Z716⟩,⟨(R u65 Z1689 65),(R (R Z5798 u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z7400 u16 16),Z2576,Z2576⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4064 u79 79) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5028 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u110 110),(R (R Z6348 u16 16) u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2843 117),Z7657,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4528 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5390 u109 109) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),(R (R Z6792 u16 16) u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z3235 u64 64)⟩,⟨⟨Z523,(R (R Z4784 u78 78) u91 91),Z523,Z523⟩,⟨Z1506,(R Z5673 u112 112),Z1506,Z1506⟩,⟨(R u46 Z2364 46),Z7142,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3572⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4871 u78 78),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1761,(R Z5837 u109 109),Z1761,Z1761⟩,⟨Z2658,(R Z7424 u16 16),Z2658,Z2658⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4230,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5200 u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2012,Z6466,Z2012,Z2012⟩,⟨(R u57 Z2922 57),Z7710,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4624 u109 109) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,(R (R Z5446 u91 91) u109 109),Z1325,Z1325⟩,⟨Z2207,(R Z6934 u16 16),Z2207,Z2207⟩,Z3327⟩,⟨⟨(R u68 Z586 68),(R (R Z4803 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1558 32),Z5724,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2411,(R Z7199 u16 16),Z2411,Z2411⟩,Z3616⟩,⟨⟨(R u86 Z897 86),(R Z4892 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),Z6010,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),(R Z7445 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4322 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,(R Z5261 u112 112),Z1157,Z1157⟩,⟨Z2032,Z6642,Z2032,Z2032⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z389 1),(R Z4672 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5524 u109 109),Z1394,Z1394⟩,⟨Z2243,(R Z7008 u64 64),Z2243,Z2243⟩,Z3382⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4821 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5767 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z7297 u16 16),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3683⟩,⟨⟨(R Z968 u91 91),(R (R Z4945 u79 79) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z6178,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R Z7468 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z5000 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,(R Z6306 u16 16),Z1951,Z1951⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7525,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4398,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),Z5334,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2089 57),(R Z6779 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z470,(R (R Z4746 u78 78) u79 79),Z470,Z470⟩,⟨Z1481,(R (R Z5568 u112 112) u120 120),Z1481,Z1481⟩,⟨(R u46 Z2352 46),Z7089,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3493⟩,⟨⟨Z720,(R Z4857 u78 78),Z720,Z720⟩,⟨(R u65 Z1700 65),(R (R Z5817 u109 109) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z7405 u16 16),Z2602,Z2602⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4090 u79 79) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z5034 u79 79) u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1986,Z6362,Z1986,Z1986⟩,⟨(R u117 Z2847 117),Z7665,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z302,(R Z4564 u112 112),Z302,Z302⟩,⟨Z1299,(R Z5397 u112 112),Z1299,Z1299⟩,⟨Z2166,(R Z6828 u64 64),Z2166,Z2166⟩,Z3247⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4789 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1513 32),(R Z5685 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2368 46),Z7182,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3579⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5845 u112 112),Z1765,Z1765⟩,⟨(R Z2663 u123 123),(R Z7429 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4256 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1125 86),(R Z5216 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2018,(R Z6490 u64 64),Z2018,Z2018⟩,⟨(R u121 Z2939 121),Z7805,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4642 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u122 122),(R Z5471 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2217,(R Z6938 u16 16),Z2217,Z2217⟩,Z3351⟩,⟨⟨(R u68 Z592 68),(R (R Z4807 u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),(R Z5731 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2415,Z7220,Z2415,Z2415⟩,Z3632⟩,⟨⟨(R u86 Z908 86),(R (R Z4899 u78 78) u120 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1831 4),Z6054,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z7451 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4338 u91 91) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R Z5269 u109 109),Z1162,Z1162⟩,⟨Z2044,Z6666,Z2044,Z2044⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z415 65),Z4690,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1406 32),(R Z5535 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2266 u60 60),(R Z7038 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3412⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4838 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1607 32),(R Z5772 u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2459,(R Z7301 u16 16),Z2459,Z2459⟩,Z3690⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4958 u79 79) u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7476 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z5008 u79 79) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z6318 u16 16),Z1963,Z1963⟩,⟨(R u53 Z2809 53),Z7576,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z249 u22 22),Z4472,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1235,(R Z5356 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z6783 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z488 u78 78),(R Z4768 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1496,(R Z5656 u112 112),Z1496,Z1496⟩,⟨(R u46 Z2356 46),(R Z7117 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3505⟩,⟨⟨Z724,(R (R Z4861 u78 78) u112 112),Z724,Z724⟩,⟨Z1734,(R (R Z5822 u109 109) u112 112),Z1734,Z1734⟩,⟨(R Z2610 u122 122),(R Z7412 u16 16),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4106 u79 79) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1113 86),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2003,Z6402,Z2003,Z2003⟩,⟨Z2878,Z7676,Z2878,Z2878⟩⟩,⟨⟨(R Z328 u79 79),Z4584,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,(R Z5404 u120 120),Z1310,Z1310⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6873 u64 64),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u4 Z560 4),(R Z4793 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u86 Z1535 86),(R Z5692 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2403,(R Z7189 u16 16),Z2403,Z2403⟩,Z3591⟩,⟨⟨Z864,(R (R Z4881 u78 78) u109 109),Z864,Z864⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨Z2670,(R Z7434 u16 16),Z2670,Z2670⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4286 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R Z5228 u112 112),Z1129,Z1129⟩,⟨Z2023,Z6506,Z2023,Z2023⟩,⟨(R u121 Z2944 121),(R Z7841 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4650 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1340 u122 122),(R (R Z5486 u91 91) u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2224,(R (R Z6945 u16 16) u64 64),Z2224,Z2224⟩,Z3357⟩,⟨⟨Z605,(R (R Z4812 u78 78) u91 91),Z605,Z605⟩,⟨Z1566,(R Z5736 u112 112),Z1566,Z1566⟩,⟨Z2419,Z7259,Z2419,Z2419⟩,Z3641⟩,⟨⟨Z938,(R Z4925 u79 79),Z938,Z938⟩,⟨(R u4 Z1837 4),Z6122,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z7458 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4354 u91 91) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R Z5281 u120 120),Z1169,Z1169⟩,⟨Z2052,(R Z6708 u64 64),Z2052,Z2052⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z424 65),(R Z4718 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5544 u112 112),Z1447,Z1447⟩,⟨(R u124 Z2276 124),(R Z7068 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3418⟩,⟨⟨(R u46 Z659 46),(R (R Z4842 u78 78) u112 112),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5782,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7306 u16 16) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3721⟩,⟨⟨(R u4 Z984 4),(R (R Z4965 u79 79) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z6222,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),(R (R Z7482 u16 16) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z3995 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24559 ok24559)
