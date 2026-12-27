import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 846773497975144484) (lf 90117)) (node (lf 1026919682362613892) (lf 139652339056647) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047094345) (lf 9372080992216517935150) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 124809335013408) (lf 1941675) (lf 1941675))) (node (node (lf 1384601) (lf 95666437472284) (lf 12751454270) (lf 1384601)) (node (lf 34637770743823) (lf 1144009971319816220) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232104534031) (lf 117660227338298) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007267) (lf 639588119208902668) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 138546786959365) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1035953265466703900) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054346960968) (lf 8412724217184495861838) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204511707326) (lf 7231979438893234110478) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 50031738707987) (lf 117661435469900) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 138552827412524) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 1144037459111051360) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 6789122477532624715798) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138823) (lf 3506533) (lf 855787295105073200) (lf 1138823)) (node (lf 1384489) (lf 1144037459580928096) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1008905279020630068) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 1022424879364341808) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 9060384796) (lf 13288325190) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 1026922976333217820) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 9371981919621785370682) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 846764700271378444) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801122323) (lf 1135002772535476270) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819259543) (lf 981880382318559276) (lf 12819259543) (lf 12819259543)) (node (lf 12765696389844703002698) (lf 1035947767908483156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 117661569236997) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 139646433361964) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 792710506875322380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 846764701210902554) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3482023) (lf 14765391920) (lf 1220741)) (node (lf 12416524453) (lf 1144040757645852679) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 9371972909123995729972) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 124809066807384) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 7516422149) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583703057) (lf 1008919572671741980) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 981902380201885772) (lf 123709085556881) (lf 123709085556881)) (node (lf 15571026104) (lf 882808890453426188) (lf 15571026104) (lf 15571026104))) (node (node (lf 152833727062022) (lf 1035926877187244037) (lf 152833727062022) (lf 152833727062022)) (node (lf 12416622745) (lf 1008908577555300396) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520908) (lf 1144034166481862746) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 87971266216078) (lf 119852807913479) (lf 87971266216078) (lf 87971266216078)) (node (lf 125907840344261) (lf 8265060175009817395246) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999238) (lf 15234875406) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3162439) (lf 127553684439066) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335889) (lf 3473789) (lf 107764756758596) (lf 335889)) (node (lf 12550758539) (lf 125351036813340) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 8043708259921224646714) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225344864161882050265136) (lf 15235416144) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3288473613) (lf 112159246352428) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 125358687682588) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 1144026463994773580) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664395965) (lf 127552744914956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3825475609) (lf 117660227526714) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 1008919572671741996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 1008926170815397978) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473693) (lf 936852086518841364) (lf 3473693) (lf 3473693))) (node (node (lf 87650737709102135901454371) (lf 119861129814106) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023044291) (lf 1035945573717164078) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 1022425977131155478) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244369) (lf 120958896832544) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 90119) (lf 3539291) (lf 104464611000356) (lf 90119)) (node (lf 10847144904496058220550) (lf 1026940570734198874) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 837768494254080052) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1022408385884373028) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 98965106622492) (lf 108864805060676) (lf 1138699)) (node (lf 91277957880799342247591950) (lf 98961684070428) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858300559) (lf 8486484160886587736122) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 846758103201513484) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 810743599364210734) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 126451354222620) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054346862616) (lf 9371972923417646891086) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3187075) (lf 990899679691046926) (lf 3187075) (lf 3187075))) (node (node (lf 10404369013426299748362) (lf 1026932871938015237) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1564847) (lf 119854284357676) (lf 1564847) (lf 1564847)) (node (lf 1892579) (lf 9372081021903331885156) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 96767089967126) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3457383) (lf 7969876242132420296752) (lf 1335435)) (node (lf 7046766631) (lf 125351842578437) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 981902378591273012) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 1022435874480783408) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 119852807454725) (lf 13959413840) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 1144016568389681180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 963883583645794380) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549861) (lf 6493992581253686394892) (lf 16980549861) (lf 16980549861))) (node (node (lf 83417800140907063963435012) (lf 918833285130780677) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465954128022) (lf 95665028186156) (lf 104465954128022) (lf 104465954128022)) (node (lf 104576584825607806998102042) (lf 123152819290196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 82473304375316) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 981897977390645326) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 8486313017503677579310) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1022425976460066828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 7010555466210603302938) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3391859) (lf 12617973816) (lf 188423)) (node (lf 15637881001) (lf 139646903238768) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 9372080995515052818484) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 1859772) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745239183) (lf 138547525812252) (lf 11745239183) (lf 11745239183)) (node (lf 97318457376912) (lf 1135020364117164060) (lf 97318457376912) (lf 97318457376912)) (node (lf 1008921229322190992) (lf 1135024767532761164) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 103363489021964) (lf 1007675) (lf 1007675))) (node (node (lf 14429659287) (lf 98963563118599) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 1144016568389681196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297944780) (lf 1135030265761988704) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162391) (lf 846766899831537684) (lf 3162391) (lf 3162391))) (node (node (lf 104463940632718) (lf 125353251864660) (lf 104463940632718) (lf 104463940632718)) (node (lf 1026932878448541828) (lf 8265069182209072152622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1022407285298987028) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 91270202834976) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 13960183888) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 810743593928343580) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 927843785336537146) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 15235481688) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 14362386476) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 139652339056668) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 1008919572671791182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1139548161054572732) (lf 84671925010446) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805780631) (lf 1035930177802911802) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 14361985068) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401054597152) (lf 9371972930014716657754) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 12617678868) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 123159664713824) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 981880383795314734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 1022405086678351898) (lf 892971) (lf 892971)) (node (lf 3391829) (lf 104464342564896) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 11006623780) (lf 548875)) (node (lf 11745435815) (lf 119855693824090) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 963882482523537460) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 1022425978070679588) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 112155286536199) (lf 14765555780) (lf 1812062219)) (node (lf 97318524510351) (lf 98963563118620) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 8486511182484352008250) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 81373255860236) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 95663149137925) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 139646433361948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 1144027563506401358) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 108861181181966) (lf 3260675) (lf 3260675))) (node (node (lf 14698111115) (lf 112159112429644) (lf 14698111115) (lf 14698111115)) (node (lf 4228259873) (lf 1144037459110920236) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 1144052852273938544) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522863) (lf 104463671476246) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597603) (lf 3457387) (lf 107763951239216) (lf 1597603)) (node (lf 3825606697) (lf 1144039658604183652) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1135024765922148404) (lf 13893198019) (lf 13893198019)) (node (lf 138554371768524) (lf 11811971120) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 81000834017446539126980612) (lf 123154362794012) (lf 1802334) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 981896874993221660) (lf 3288719405) (lf 3288719405)) (node (lf 101553310987325458780586000) (lf 9371873843126332932172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 205617131085926) (lf 7010555458514021908492) (lf 205617131085926) (lf 205617131085926))) (node (node (lf 810731505810817156) (lf 98961684070407) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1026919677798285356) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 1144040757645852756) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260685) (lf 990876590349172756) (lf 3260685) (lf 3260685))) (node (node (lf 10805764239) (lf 113258758275150) (lf 10805764239) (lf 10805764239)) (node (lf 8338874188302428700867) (lf 8043618181331607306286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1044959917515800588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 120958896783386) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3309943) (lf 114361557975096) (lf 1237127)) (node (lf 3959791659) (lf 98959536521244) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849541) (lf 8043699252721969889338) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718383) (lf 15235317828) (lf 17114718383) (lf 17114718383))) (node (node (lf 13892968591) (lf 139647037456412) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 123151745450012) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 981896876469731404) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 990899679556829196) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 918836583665713157) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 981896874993221676) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701903) (lf 1135032464785244260) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 846773496901402644) (lf 3293463) (lf 3293463))) (node (node (lf 6509830173) (lf 8926396500) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 117659421802542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 124809334915092) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440973) (lf 7674638256163890004000) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646727) (lf 3506559) (lf 14765490270) (lf 1646727)) (node (lf 11068532859376786292748) (lf 95663149137948) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 1008908577555513402) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 1859678) (lf 1007735) (lf 1007735))) (node (node (lf 14026940559) (lf 123154228576300) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 119854284357660) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1008923978100375630) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975227999) (lf 91268994875406) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416393365) (lf 102263641997370) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 126450682986540) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 1135026961187209306) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359011) (lf 108861583835156) (lf 3359011) (lf 3359011))) (node (node (lf 55528894308389) (lf 126458199597158) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 8486529190285791756334) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 15234973722) (lf 811083) (lf 811083)) (node (lf 3539285) (lf 8560181050895361425440) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 12617826342) (lf 1138821)) (node (lf 127005338427555) (lf 1026943869403299936) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 927840486801653812) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1022424878693253158) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 113258757996572) (lf 114362497499206) (lf 13624254603)) (node (lf 105015240155279) (lf 102260219002908) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656526) (lf 9298185936127558189114) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566549) (lf 7674539165976971395084) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 117659422220334) (lf 14161240211) (lf 14161240211)) (node (lf 12819308711) (lf 918829986595848236) (lf 12819308711) (lf 12819308711)) (node (lf 15101272217) (lf 126458199326804) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 120955809284110) (lf 3514795) (lf 3514795))) (node (node (lf 981886983751221386) (lf 1144026464464650316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021586976) (lf 1144039658134208556) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 1022401787203895308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 14765178902) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3375473) (lf 114361021104176) (lf 172037)) (node (lf 11879653543) (lf 126451354222599) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 9371927873127721943092) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 15235219512) (lf 7584211023) (lf 7584211023))) (node (node (lf 112159649513604) (lf 126450682527749) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288703017) (lf 1144026463994478620) (lf 3288703017) (lf 3288703017)) (node (lf 114912858316945) (lf 1035940071327039564) (lf 114912858316945) (lf 114912858316945)) (node (lf 16376463576) (lf 990888684440387596) (lf 16376463576) (lf 16376463576))) (node (node (lf 98966248267908) (lf 981883683739484212) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515701) (lf 918836583665713196) (lf 1515701) (lf 1515701)) (node (lf 123709890977997) (lf 1026940576170016858) (lf 123709890977997) (lf 123709890977997)) (node (lf 3244303) (lf 6789122476433113088020) (lf 3244303) (lf 3244303))) (node (node (lf 12819062935) (lf 14361985029) (lf 12819062935) (lf 12819062935)) (node (lf 55531042086981) (lf 9371783754641110941742) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 1022413881966198798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490115) (lf 114359544709146) (lf 3490115) (lf 3490115)))) (node (node (node (lf 204805) (lf 3375485) (lf 882809993186279486) (lf 204805)) (node (lf 11745452195) (lf 5637505052) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 918836586081779770) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856716849) (lf 15235334214) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731791) (lf 102258474057733) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 138546787287068) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 208915598884980) (lf 118756651761676) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5972893719) (lf 102263641767994) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1144026463994478636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1144040763551629414) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 96766955749396) (lf 3277083) (lf 3277083))) (node (node (lf 15100813457) (lf 139646903238740) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 95665028497454) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 16845537300) (lf 15638257865) (lf 15638257865)) (node (lf 3359055) (lf 855787294031331360) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646725) (lf 2953019397) (lf 882809986878046270) (lf 1646725)) (node (lf 34637904994347) (lf 1026916379263352860) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523106831) (lf 981902378993926202) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 5903597691702104670220) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 126450682658821) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741415444) (lf 1035951066443415580) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 972895731106496662) (lf 1135024767666978894) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902398014) (lf 96766553096206) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14564139161) (lf 112155823800325) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 123159664394284) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823778976) (lf 9371972933313251541088) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227943) (lf 9932881940) (lf 3227943) (lf 3227943))) (node (node (lf 810740302977712260) (lf 138552827486332) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 9298194936729743179822) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 124807187529760) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 120957017243680) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 96768029491236) (lf 155653)) (node (lf 1368103) (lf 139652339130494) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 963872586918740020) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 124805307940896) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 95660598853639) (lf 7674737355146901635140) (lf 1646745)) (node (lf 34637770711055) (lf 837768490630152220) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1135024766324801594) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 78074720927756) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 138547391594540) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 125351842578460) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210304249880) (lf 8486511193479468286030) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114808510) (lf 7674701296663068655630) (lf 17114808510) (lf 17114808510))) (node (node (lf 50031738707979) (lf 117661435486284) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325103) (lf 139652339056684) (lf 12819325103) (lf 12819325103)) (node (lf 811075) (lf 9372081019704308629600) (lf 811075) (lf 811075)) (node (lf 3440941) (lf 7969714098252183502870) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3539301) (lf 12617908272) (lf 1204359)) (node (lf 2751782949) (lf 1035953265466703877) (lf 2751782949) (lf 2751782949)) (node (lf 5302214667) (lf 1026919677798547508) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 1022425978875985968) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 14361526277) (lf 127556637229126) (lf 1155085)) (node (lf 7010555477762724118670) (lf 1035930175722176540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1135009369001164858) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072821) (lf 7674566187574735667212) (lf 2072821) (lf 2072821))) (node (node (lf 46731190542357) (lf 1144009971790233646) (lf 46731190542357) (lf 46731190542357)) (node (lf 12013854871) (lf 1008901980485435436) (lf 12013854871) (lf 12013854871)) (node (lf 12765696389844703002650) (lf 119854284357716) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227913) (lf 6789077440436839301140) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 117661569687630) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97322144410151951708749891) (lf 963869287981154350) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229092) (lf 1022413881831981068) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 7674566195271317061658) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3506545) (lf 11811930160) (lf 1351813)) (node (lf 15637749925) (lf 1144040758250029158) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 1035926877858742324) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 15235514556) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 8926396444) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91882494582086001678942224) (lf 1026933971449659420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322191048) (lf 1008923977966157900) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1024123) (lf 936852085981970444) (lf 1024123) (lf 1024123))) (node (node (lf 152833659912198) (lf 1035926879268028468) (lf 152833659912198) (lf 152833659912198)) (node (lf 1531963) (lf 1026922976333217836) (lf 1531963) (lf 1531963)) (node (lf 123160135155916) (lf 1026943874704900192) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195157) (lf 990879888884105236) (lf 3195157) (lf 3195157))) (node (node (lf 104464343318678) (lf 123154228576340) (lf 104464343318678) (lf 104464343318678)) (node (lf 918844288368394372) (lf 918829989012013102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 16845488142) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 90170691190816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 3506557) (lf 13154877508) (lf 598033)) (node (lf 837765199679471754) (lf 126450682658844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629901) (lf 8265069188806141919290) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 13959651408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 5637505029) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 126458199326748) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 9372081008709192351820) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139104127525053) (lf 81373390077966) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972959257) (lf 981886979388424197) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 1026933971449659436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 9371954915616207143002) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 972880883537870868) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 119861129461767) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 117659422031918) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 124809334931478) (lf 909421) (lf 909421)) (node (lf 3260753) (lf 103364831199264) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 990899681167441956) (lf 155655)) (node (lf 10847144907794660253702) (lf 1026940570868416602) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 9371783757939645825076) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1022413883442593828) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 102258473926661) (lf 936856480941473860) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 117659824193564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 981886980865081402) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 837765197128482862) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1135033558256893980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210304249880) (lf 1035941171509903438) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 882783598598979598) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 1026932874152804428) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 1144034160575987756) (lf 2089151) (lf 2089151)) (node (lf 1859779) (lf 1135033558256975974) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 101165136543766) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3309929) (lf 990899681972748336) (lf 1597579)) (node (lf 3288670245) (lf 125353251962980) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1008923976355545140) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 120958091026480) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217805837) (lf 119855827861532) (lf 127557308317776) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 927853678659469340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 8043708269816829296716) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549813) (lf 90169349013516) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980732527781374738436) (lf 918833288956182580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167016493206) (lf 1135002771930857516) (lf 101167016493206) (lf 101167016493206)) (node (lf 121510733439131) (lf 1144037459110920276) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 6493947549655459119124) (lf 3178765) (lf 3178765))) (node (node (lf 10805797015) (lf 1008919575154917454) (lf 10805797015) (lf 10805797015)) (node (lf 13624729795) (lf 810743597954924590) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1022431474018287628) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 990888685379911706) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3424627) (lf 104465953177656) (lf 319495)) (node (lf 1400875) (lf 1144052852273938437) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 7600977394952135344186) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911055) (lf 2056380) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 139646432673797) (lf 13892722831) (lf 13892722831)) (node (lf 11879694480) (lf 1144027563506122780) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322158224) (lf 1144031966787518540) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2072827) (lf 12617613324) (lf 2072827) (lf 2072827))) (node (node (lf 1237139) (lf 1135006070465789957) (lf 1237139) (lf 1237139)) (node (lf 11585104749883086422042) (lf 927853678659469356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553499295948) (lf 1144037465016746080) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211543) (lf 90169885884436) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 126450682986501) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 927837188266770478) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1022413882368851988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 846773497706709024) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 3408255) (lf 120960776110168) (lf 1187975)) (node (lf 11068262641749675245580) (lf 837765192095219740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 9371873833230728282170) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 15235514462) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 14362402860) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1008926169741606940) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 113257214541902) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1139548160517701820) (lf 6493974567954688507918) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416393367) (lf 1035930177937129530) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198964) (lf 119852807913516) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890961617) (lf 1035947768579670106) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 104463537258516) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 125358687952996) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 9371927869829187059758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 1022413882771505178) (lf 909411) (lf 909411)) (node (lf 3424597) (lf 7305793446681575456800) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 127554355527716) (lf 286739)) (node (lf 127005338443943) (lf 1135026961187028997) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 8043699249423435006004) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 124809335046180) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 112159246352412) (lf 13154107460) (lf 9597722763)) (node (lf 105015240155303) (lf 1144013269854748700) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656582) (lf 1008908578629353530) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1126034062429536434) (lf 82472767504396) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013723795) (lf 95666437783598) (lf 12013723795) (lf 12013723795)) (node (lf 12819308723) (lf 1144052852273938460) (lf 12819308723) (lf 12819308723)) (node (lf 14564384969) (lf 119861129461844) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 990906276760911886) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 1135019264605519877) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 1035953265466703916) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 990899680227917846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 990900781484392496) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 1144031965176905780) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 15235153968) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098436) (lf 125351036682245) (lf 15571058792) (lf 81000834017453136398098436)) (node (lf 62125695688749) (lf 1008918473160097820) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 117661435068492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443580633) (lf 7231916387398939181068) (lf 16443580633) (lf 16443580633))) (node (node (lf 83572884127876) (lf 117659824857140) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825639465) (lf 1035926877187244076) (lf 3825639465) (lf 3825639465)) (node (lf 1126020867820175514) (lf 139646433362004) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293453) (lf 84672327663636) (lf 3293453) (lf 3293453))) (node (node (lf 12819112087) (lf 1144027563976278094) (lf 12819112087) (lf 12819112087)) (node (lf 1613893) (lf 8264979110216524578862) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 15234859020) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 12617728026) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 3449251) (lf 14765457464) (lf 1368199)) (node (lf 3020251147) (lf 102258474057756) (lf 3020251147) (lf 3020251147)) (node (lf 121509793849485) (lf 8265060181606887161914) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 1022435875957178438) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 95666437472300) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 125351037141020) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 9371927886321861476428) (lf 14698602707) (lf 14698602707)) (node (lf 2072701) (lf 107761535320076) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 918836587491065914) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 1008918473160097836) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451407) (lf 1144039664040001636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7010555462912068419604) (lf 3326231) (lf 3326231))) (node (node (lf 6509830169) (lf 138546787287045) (lf 6509830169) (lf 6509830169)) (node (lf 12027736542807803314182) (lf 981880382318870574) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 124804502634516) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457357) (lf 990888685782564896) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 3539327) (lf 1802428) (lf 1187973)) (node (lf 11068532857727317475340) (lf 117659421491228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784587) (lf 1035930175722389562) (lf 52232238784587) (lf 52232238784587)) (node (lf 974947) (lf 2056286) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 125351036813317) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 1135026961187029020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 1026938376609890382) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975096895) (lf 7231916388498450808846) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563877013) (lf 1135009369000722437) (lf 14563877013) (lf 14563877013)) (node (lf 4228341807) (lf 7516880940) (lf 4228341807) (lf 4228341807)) (node (lf 123709823844560) (lf 1144034160576168026) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424547) (lf 114359142055956) (lf 3424547) (lf 3424547))) (node (node (lf 55528894341157) (lf 14362386544) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 1026916380069101614) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1022407286104293408) (lf 811051) (lf 811051)) (node (lf 3178841) (lf 108862389141536) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 891803991993270310) (lf 1204357)) (node (lf 15503515811) (lf 1035951066443415557) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 124809335062566) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 5637373957) (lf 120959567380550) (lf 10403045515)) (node (lf 131404458762415) (lf 117660226895900) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416623758) (lf 9371972912422530613306) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566517) (lf 990876589812301836) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1026916381478387758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308695) (lf 927837185984806956) (lf 12819308695) (lf 12819308695)) (node (lf 1008925627905540248) (lf 14362214484) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 14765113358) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 1144026463994478599) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441185969377509408) (lf 126451354222636) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 130307766132901) (lf 1022405085738827788) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 10067099670) (lf 3522869) (lf 3522869)))) (node (node (node (lf 303109) (lf 3408241) (lf 990910677089189936) (lf 303109)) (node (lf 12416524455) (lf 126452897808486) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 124807321976894) (lf 7584210991) (lf 7584210991))) (node (node (lf 112159850864772) (lf 126452763508764) (lf 112159850864772) (lf 112159850864772)) (node (lf 62125695672361) (lf 113255335444508) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 112157702914124) (lf 123709085573321) (lf 123709085573321)) (node (lf 16376463544) (lf 96766418878476) (lf 16376463544) (lf 16376463544))) (node (node (lf 1237015) (lf 1008905281503756340) (lf 1237015) (lf 1237015)) (node (lf 1515689) (lf 927843783054671916) (lf 1515689) (lf 1515689)) (node (lf 139103322218715) (lf 1035947775424774234) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260687) (lf 846764700808249364) (lf 3260687) (lf 3260687))) (node (node (lf 12819062927) (lf 14362386516) (lf 12819062927) (lf 12819062927)) (node (lf 97926090784102505085681668) (lf 7600977388355065577518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 936826794463068174) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 120956614590490) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335877) (lf 3391869) (lf 1044939579771912254) (lf 335877)) (node (lf 12550791339) (lf 14361657372) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 9371864826031473524794) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 16845946950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 102263507337260) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 139646433132572) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 9371972922318135263308) (lf 14698569875) (lf 14698569875)) (node (lf 208915598884972) (lf 120955675066380) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2214797333) (lf 117660226895877) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 113255335444524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018385) (lf 138552827412592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 101165002326036) (lf 3375389) (lf 3375389))) (node (node (lf 123156108083344) (lf 139646433132551) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023060679) (lf 1144009971320127534) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 1022405086409916438) (lf 15638257833) (lf 15638257833)) (node (lf 3457359) (lf 882808891795603488) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253521) (lf 8925839388) (lf 107764890763326) (lf 1253521)) (node (lf 34637904994343) (lf 1035923578652311580) (lf 34637904994343) (lf 34637904994343)) (node (lf 61029271347279) (lf 1008923976758198330) (lf 61029271347279) (lf 61029271347279)) (node (lf 811059) (lf 6493893502061884063756) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 126452763508780) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 123152819290140) (lf 103916265447603) (lf 103916265447603)) (node (lf 118761685827734) (lf 1144031966921736270) (lf 118761685827734) (lf 118761685827734)) (node (lf 14093884496544365527102) (lf 101164599672846) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7969822190145161576596) (lf 112159112200268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1432213954964701230) (lf 125358687682604) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123709555343520) (lf 1035951067114553440) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260711) (lf 127553281785876) (lf 3260711) (lf 3260711))) (node (node (lf 1026913085091496068) (lf 138552827502716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 9371981913024715604014) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 1022425977802244128) (lf 1941731) (lf 1941731)) (node (lf 3293529) (lf 14765260832) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 855787294299766820) (lf 286725)) (node (lf 10846892702916925472774) (lf 1008926172224684122) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 8264979113515059462196) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 1044959918857977888) (lf 2056431) (lf 2056431))) (node (node (lf 1646761) (lf 95666571690012) (lf 990900782826569796) (lf 1646761)) (node (lf 91276186993368266130636814) (lf 918833285130780700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 1144031965579558970) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 5903624713299868942348) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 139646903238700) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1135032458745249820) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054346960920) (lf 9371954909019137376334) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 140204511707326) (lf 7305793436785970806798) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10404224881745549475850) (lf 981896874993221637) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 140200551866543) (lf 1008926169741606956) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 9371981942711529554020) (lf 811043) (lf 811043)) (node (lf 3457325) (lf 87970996813846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3408231) (lf 104465416306736) (lf 1597575)) (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 98963563380788) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 936845486160740400) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957888523) (lf 14361526279) (lf 120960238469200) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 102262098051100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 1144016568390123578) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 990879888347234316) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 1144009971319816199) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 1026916379263352876) (lf 12819161239) (lf 12819161239)) (node (lf 12765696389844702937114) (lf 1135026961187029076) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260681) (lf 846759203250028564) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 117661569236999) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 8043591159733843034158) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 124807187365900) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473723) (lf 990879889286758426) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3539313) (lf 127555160834096) (lf 1613957)) (node (lf 12416589993) (lf 138546787516421) (lf 12416589993) (lf 12416589993)) (node (lf 12248998395249496195084) (lf 9371981916323250487348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 16846127292) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 9060614172) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318457376912) (lf 1035941170838618140) (lf 97318457376912) (lf 97318457376912)) (node (lf 8265082710607389065360) (lf 1035945575730430028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040507) (lf 972880883000999948) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 98963563118597) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751532957909034) (lf 1035930175722176556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138553499295962) (lf 1035951073959657568) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227925) (lf 87970862596116) (lf 3227925) (lf 3227925))) (node (node (lf 104464343318670) (lf 123154362794068) (lf 104464343318670) (lf 104464343318670)) (node (lf 8412634141899923931268) (lf 9371864819434403758126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 1022401787740766228) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227975) (lf 6789149504627947126816) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598041) (lf 3539325) (lf 13289095238) (lf 598041)) (node (lf 26941055131661) (lf 7516553244) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 8412643141396086767674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488242360368) (lf 124809335472216) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288604689) (lf 8926167084) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 14362214428) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486623764) (lf 117661569286222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1139548161054703836) (lf 846759202847375374) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5973155865) (lf 1026922976333217797) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 113257214492716) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315872) (lf 1026940569324912730) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522845) (lf 120958896734228) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 119861129830490) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1135024765519495214) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 1044959918186889238) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 12617777184) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 114360215797796) (lf 155659)) (node (lf 11342766243) (lf 1035947767908483077) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 7600977391653600460852) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 124807187562532) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 102263641554972) (lf 114362363281476) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 981883680853491740) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 9371927876426256826426) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 918829990421299246) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1144040757645852700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 9371981930616901648462) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 107761669537806) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 1035940071326973957) (lf 14698111123) (lf 14698111123)) (node (lf 4228325425) (lf 1026943867054456876) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 1144040757645934694) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 120958896750614) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3359083) (lf 882802290296651824) (lf 1335443)) (node (lf 3825541157) (lf 1135032458745249797) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 1035945574119817268) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 124809335144496) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 123151744991237) (lf 14765719640) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 112155823800348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 8412643151291691417676) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443547829) (lf 846767998806310924) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 927840488210939956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465954029718) (lf 1144009971319816236) (lf 104465954029718) (lf 104465954029718)) (node (lf 121510733373595) (lf 1144039658134208596) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 846761402273316884) (lf 3195149) (lf 3195149))) (node (node (lf 10805797007) (lf 1026933973664432206) (lf 10805797007) (lf 10805797007)) (node (lf 14161600707) (lf 9371756733043346669614) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 124809334849548) (lf 65427989127207) (lf 65427989127207)) (node (lf 3350935) (lf 96767358402586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3539315) (lf 107764488110136) (lf 581639)) (node (lf 3154485291) (lf 1144052852743716988) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 918836584202731578) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 15235268670) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 139646903238684) (lf 11745222795) (lf 11745222795)) (node (lf 97318457376912) (lf 14361985052) (lf 97318457376912) (lf 97318457376912)) (node (lf 1008921229187940496) (lf 8265123241897275113548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089211) (lf 855760901323079692) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 1135006071070359604) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 112155823800364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034767) (lf 1035953272982913124) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 846767999343181844) (lf 3227927) (lf 3227927))) (node (node (lf 2214830105) (lf 126452763508820) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 9298086850338686091310) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 124807187431444) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375437) (lf 7231916398394055458848) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 3441023) (lf 118759873036376) (lf 1253511)) (node (lf 11068532859376786292772) (lf 918829986595848220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 117660227108922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 1859804) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 119852807585797) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1026940568519524380) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1144027563506171982) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 87970459942926) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877015) (lf 102262098051077) (lf 14563877015) (lf 14563877015)) (node (lf 16912982202) (lf 123151745450028) (lf 16912982202) (lf 16912982202)) (node (lf 123709890961569) (lf 9298194960918998990938) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 990899680093700116) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 126458199326725) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1008901981559586862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 124807187480602) (lf 909387) (lf 909387)) (node (lf 3473749) (lf 8560172043696106668064) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 96768163708966) (lf 548883)) (node (lf 15503532199) (lf 1144034161046044762) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 963883582035181620) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1044959919126413348) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 113254932381701) (lf 127556503011396) (lf 10403029131)) (node (lf 97318524477583) (lf 918836583665713180) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 9371954898024021098554) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 6493947545257412608012) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 117659422203950) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 810743593928343596) (lf 12416606375) (lf 12416606375)) (node (lf 14564384921) (lf 123159664394324) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 114358739402766) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 1135019265209892940) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926021652528) (lf 125351842578476) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280612) (lf 1022398488668962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 108861718052886) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3539307) (lf 8560181059691454447664) (lf 1089541)) (node (lf 7046897705) (lf 126451354222597) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 8265123228703135580212) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 11812167728) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174300680324) (lf 125353251864604) (lf 15570108510) (lf 79174300680324)) (node (lf 62125695688745) (lf 1026932871938015260) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298454544) (lf 981896874993287244) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443449529) (lf 7305703363693911605260) (lf 16443449529) (lf 16443449529))) (node (node (lf 810731505810817156) (lf 117659824873524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 98963563118636) (lf 3825639449) (lf 3825639449)) (node (lf 9224362949183415074970) (lf 1144052852273938516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 6051252713483388846100) (lf 3162383) (lf 3162383))) (node (node (lf 12819112079) (lf 1144027563506122759) (lf 12819112079) (lf 12819112079)) (node (lf 55531042021443) (lf 8486340039101441851438) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 1022399588314824718) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 104463939911706) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3187075) (lf 12348801080) (lf 1630343)) (node (lf 3959808043) (lf 112155286667292) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 8412634134196832010298) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712428351662) (lf 124809335324742) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187857) (lf 98959536521221) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 126450682986524) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 108861046964236) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 927843786745823290) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 1026932871938015276) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576312652513886286) (lf 126458199408742) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3162395) (lf 990888684977258516) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164750401552) (lf 138547391594580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027736546106405347334) (lf 1008901980485746734) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282160193960214593576) (lf 1044959918052671508) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3490125) (lf 96767761055776) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253509) (lf 95666437472263) (lf 1540190) (lf 1253509)) (node (lf 11068532859376786243596) (lf 981880382318559260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523139599) (lf 102262098264122) (lf 44535523139599) (lf 44535523139599)) (node (lf 974931) (lf 15571116136) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 125353251864620) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 1144034160575987740) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118761685926086) (lf 1035945575864647758) (lf 118761685926086) (lf 118761685926086)) (node (lf 14093884496544902529118) (lf 7674638246268285353998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458905) (lf 1135009369605242938) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 139646433132588) (lf 8523341883) (lf 8523341883)) (node (lf 1013430876934635680) (lf 9372081016405773746266) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 120956211937300) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436579) (lf 14362402928) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 9371972905825460846638) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1022408385615937568) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 114359947362336) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 114360350015526) (lf 1335429)) (node (lf 15503581351) (lf 123152819290117) (lf 15503581351) (lf 15503581351)) (node (lf 6107537483) (lf 117659824455732) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 1044959919260631078) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 8926167068) (lf 1044956073117417542) (lf 11476885643)) (node (lf 131403519221903) (lf 981886979388424220) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 1035930176393625658) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564565) (lf 84671790792716) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1035923578652311557) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 95663149137964) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 138552827412564) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 9530228750) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1144026464598868044) (lf 18143888236557) (lf 18143888236557)) (node (lf 175925618933792) (lf 1144040757645852716) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 1022407284762116108) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309881) (lf 127553416003606) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3441009) (lf 118759067680816) (lf 565253)) (node (lf 15637749927) (lf 1135033558256893957) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 9371954894725486215220) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 124807724630084) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 126450682527751) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 117661569237020) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573265) (lf 1135019264605585484) (lf 123709085573265) (lf 123709085573265)) (node (lf 16376332472) (lf 101164465455116) (lf 16376332472) (lf 16376332472))) (node (node (lf 1252013892092182534) (lf 1026919680013271092) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515673) (lf 102260219002924) (lf 1515673) (lf 1515673)) (node (lf 139103053766861) (lf 119861129642074) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293455) (lf 7010483405318030360596) (lf 3293455) (lf 3293455))) (node (node (lf 12819030159) (lf 119852807913477) (lf 12819030159) (lf 12819030159)) (node (lf 97926681079912863791333380) (lf 918829987132964910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1022431474152505358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 14765211674) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598021) (lf 3416479) (lf 12752224318) (lf 598021)) (node (lf 11745452171) (lf 119852807585820) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 927843783457488954) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 1022435876628267088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 112155286667269) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 119861129461788) (lf 1482931) (lf 1482931)) (node (lf 981902380672499858) (lf 1035940071998275660) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1711436586065756268) (lf 14765096972) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 117660227510330) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 117661569237036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 139652339056752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 855787293226024980) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 139647037456468) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 981902378188619822) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 1022408384944848918) (lf 15638241481) (lf 15638241481)) (node (lf 3178833) (lf 936852087324147744) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384593) (lf 9060057116) (lf 114361960628286) (lf 1384593)) (node (lf 26941189316623) (lf 95665028186140) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1026938375267713082) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 7010402336126691033100) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 7516553221) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 1135030259721961500) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211594469526) (lf 981897975981359182) (lf 118211594469526) (lf 118211594469526)) (node (lf 115457101795695841518534718) (lf 120958896685070) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 112155823800327) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 126458199326764) (lf 12819325103) (lf 12819325103)) (node (lf 1013430876934635680) (lf 9371981940512506298464) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863))) (node (node (lf 8412526037914533249156) (lf 139652339056645) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1135002771931398190) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1022431475360464928) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 10738188320) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 12617809956) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1026940568519524357) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 8486340042399976734772) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 15235022880) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 891820484667686980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 927840484519739420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 8265123232001670463546) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056419) (lf 6493920523659648335884) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 139647037456428) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 1144039658134208540) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205720621080) (lf 1026933972255146062) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3162371) (lf 7674728318260832927758) (lf 3162371) (lf 3162371))) (node (node (lf 10404368996933625331722) (lf 1008918475777507404) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325179) (lf 1026940568519524396) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 1144039658134306916) (lf 1876195) (lf 1876195)) (node (lf 3506477) (lf 990888685111476246) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3424615) (lf 7305793455477668479024) (lf 1204363)) (node (lf 3825541159) (lf 1035953267681312868) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 1144013269855010868) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 1022431476434206768) (lf 8389500973) (lf 8389500973))) (node (node (lf 24740957921293) (lf 14362402844) (lf 14765654096) (lf 24740957921293)) (node (lf 8781442908838841073806) (lf 1135009369000722460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 927853679062138956) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 87970325725196) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 837768495663366196) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954128038) (lf 1035923578652311596) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696388194831515674) (lf 1144034160575987796) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 7969669061156398088212) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 117661569704014) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 8264952088618760306734) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022421578413490188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506491) (lf 87971265249306) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3359091) (lf 120958897029176) (lf 122887)) (node (lf 15637815465) (lf 138547391594608) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 1144013269855240244) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 1540195) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105863934074886) (lf 138546786828293) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879694504) (lf 113257214492700) (lf 11879694504) (lf 11879694504)) (node (lf 941365585509941392) (lf 117661435297868) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 120958896668684) (lf 1007707) (lf 1007707))) (node (node (lf 1253527) (lf 98964972896308) (lf 1253527) (lf 1253527)) (node (lf 11585104751532957909018) (lf 102262098051116) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135030266232520908) (lf 123159664525408) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077))) (node (node (lf 104464343285902) (lf 125351037140997) (lf 104464343285902) (lf 104464343285902)) (node (lf 1026930679425286276) (lf 963883581632528430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 1022405086275698708) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 846768000148488224) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598057) (lf 3359103) (lf 120960239239248) (lf 598057)) (node (lf 24741897609229) (lf 139646432804892) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8486430117691059191866) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 124809066037336) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436088337) (lf 14361657349) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 138552827412508) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 981897974504915022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1139548161054703804) (lf 82472901722126) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 1026922978548154426) (lf 10268893333) (lf 10268893333)) (node (lf 12685099188) (lf 1144027563506122796) (lf 12685099188) (lf 12685099188)) (node (lf 1585320401457250336) (lf 9298185953719744233562) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 103364025892884) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 123159664697440) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1144031964774252590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 15234940950) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 855771896439357472) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 14765293604) (lf 286731)) (node (lf 127004935774371) (lf 119854284357637) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270277) (lf 918833285667848244) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1022424878559035428) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 112155286536197) (lf 120959433162820) (lf 5033271307)) (node (lf 105015240155307) (lf 1008905279020367900) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 8412724206189379584058) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859763) (lf 990873291277369356) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 927837189676056622) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 138546787516444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 1135020364117442638) (lf 15101272279) (lf 15101272279)) (node (lf 3252619) (lf 990900779202691086) (lf 3252619) (lf 3252619))) (node (node (lf 12550627467) (lf 112157702848517) (lf 12550627467) (lf 12550627467)) (node (lf 4228325409) (lf 123152819290156) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 9372081023002843512934) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 12617695254) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3391851) (lf 8560172052492199690288) (lf 1597587)) (node (lf 7046766629) (lf 1135032459349426276) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 117659824685108) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 124806381682736) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 14496284760) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 117661435002908) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 927853680941187148) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 846773496364531724) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 98964972666932) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465551376534) (lf 117659824193580) (lf 104465551376534) (lf 104465551376534)) (node (lf 1126020867820241098) (lf 126451354222676) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244301) (lf 7674539170375017906196) (lf 3244301) (lf 3244301))) (node (node (lf 12819112091) (lf 113258624057422) (lf 12819112091) (lf 12819112091)) (node (lf 14161633475) (lf 963872586516086830) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 124803965763596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 101165404979226) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171591) (lf 3252619) (lf 108863999754296) (lf 1171591)) (node (lf 3020251171) (lf 95660598984732) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082829) (lf 963882482926190650) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 1022425980218163268) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 139646432673799) (lf 13892706443) (lf 13892706443)) (node (lf 11879645328) (lf 119852807913500) (lf 11879645328) (lf 11879645328)) (node (lf 1728595) (lf 8412697194487219961932) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 104463000387596) (lf 2056411) (lf 2056411))) (node (node (lf 1761431) (lf 1144013270325116980) (lf 1761431) (lf 1761431)) (node (lf 105016045559987) (lf 117661435002924) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701915) (lf 125358687780964) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 91269397528596) (lf 3277079) (lf 3277079))) (node (node (lf 2214830097) (lf 7516880901) (lf 2214830097) (lf 2214830097)) (node (lf 12027628456416746422278) (lf 9371873826633658515502) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243881) (lf 1022424877485293588) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391821) (lf 7305703374689027883040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1384583) (lf 3473791) (lf 14497054808) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 927837185984806940) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 981886979388637242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 2056412) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 119855693643820) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1035947767908483100) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 981902380336103502) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 102263507779642) (lf 10805780629) (lf 10805780629)) (node (lf 16912982196) (lf 125351037141036) (lf 16912982196) (lf 16912982196)) (node (lf 123709890896033) (lf 9371981937213971415130) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326241) (lf 107762072190996) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 126458199580774) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 124809334964250) (lf 909355) (lf 909355)) (node (lf 3490133) (lf 107762877497376) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 101166210285606) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1026943869269082208) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 8043708256622689763380) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 15235055652) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 113254932381703) (lf 990906280519008326) (lf 11476770955)) (node (lf 131403519221927) (lf 927843783054671900) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 1026922977138868282) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 846761401736445964) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 117659421491207) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 837765192095219756) (lf 12416606359) (lf 12416606359)) (node (lf 15101272265) (lf 125358687682644) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 118756785979406) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868939) (lf 1144026463994478597) (lf 120409073868939) (lf 120409073868939)) (node (lf 175926021652512) (lf 1135032458745249836) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598382910851810972958756) (lf 1022399588180606988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424565) (lf 114359276273686) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3285391) (lf 108863462883376) (lf 106501)) (node (lf 11342766245) (lf 126452763590758) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 981883682330198068) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 16845766704) (lf 8523751535) (lf 8523751535))) (node (node (lf 918813498284261508) (lf 125353386082332) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703087) (lf 112157702848540) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573325) (lf 1026932871938080844) (lf 123709085573325) (lf 123709085573325)) (node (lf 15638143161) (lf 7674638245168773726220) (lf 15638143161) (lf 15638143161))) (node (node (lf 98966046916740) (lf 981883680853491717) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405154423310975000) (lf 1144013269854748716) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020317460381850) (lf 1008926177660502106) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 6493974571253223391252) (lf 3211535) (lf 3211535))) (node (node (lf 10403111055) (lf 1144027564110495822) (lf 10403111055) (lf 10403111055)) (node (lf 46734412161093) (lf 837765195719196718) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 1022405085873045518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 3219847) (lf 127555697705016) (lf 139271)) (node (lf 3154468875) (lf 113254932512796) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 8486421110491804434490) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 1044959921408114758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973581) (lf 98964972404780) (lf 1140973581) (lf 1140973581)) (node (lf 3557187603) (lf 7516880924) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1008918474234003532) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 114358605185036) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 102263507550266) (lf 3825410071) (lf 3825410071)) (node (lf 103916399583387) (lf 112157702848556) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576329145255452750) (lf 1135033564296872038) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3244315) (lf 792714904586289172) (lf 3244315) (lf 3244315))) (node (node (lf 15100813465) (lf 139646433132549) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 1035923578652622894) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257893) (lf 15234924564) (lf 15638257893) (lf 15638257893)) (node (lf 3539277) (lf 101165807632416) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1384581) (lf 126452897726469) (lf 15570796648) (lf 1384581)) (node (lf 1433647) (lf 1008901980485435420) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 1144016568389894202) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 16846225512) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 125353386082348) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 1026943867054456860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118761685926038) (lf 117661569515598) (lf 118761685926038) (lf 118761685926038)) (node (lf 14093884496544902529086) (lf 990888684574605326) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563942553) (lf 1144016568994218042) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 119861129461804) (lf 8523341871) (lf 8523341871)) (node (lf 123709823844512) (lf 1026943867859796064) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211559) (lf 14765162516) (lf 3211559) (lf 3211559))) (node (node (lf 125906229469349) (lf 138552827412485) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 1035923579323858990) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 1022413883174158368) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227993) (lf 118757993938976) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 101166881374256) (lf 1597573)) (node (lf 8486285992611741450374) (lf 123154228707424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214723) (lf 981883680853753908) (lf 5302214723) (lf 5302214723)) (node (lf 8389501029) (lf 15235072038) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 5637373959) (lf 14765572166) (lf 13624369291)) (node (lf 105015105872015) (lf 1008908577555300380) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 9298194943326812946490) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 6493974566855176880140) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465171) (lf 95666438012974) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259559) (lf 117659421491244) (lf 12819259559) (lf 12819259559)) (node (lf 52232909840411) (lf 139652339056724) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 127552879132686) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 113258623828046) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 138546787516460) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1022408384273760268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 6493974574551758274586) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3457393) (lf 120958090985520) (lf 1155205)) (node (lf 11879653541) (lf 1135033558861054054) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1026919678603984948) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 124808529936464) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863553039) (lf 126452897726492) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703081) (lf 981897974504865820) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 1144026463994544204) (lf 123709085556937) (lf 123709085556937)) (node (lf 134155989614776) (lf 855787292689154060) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1252013892092182534) (lf 1026919677798285319) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416622761) (lf 117660226895916) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218701) (lf 1135026967227105370) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 855771900466610318) (lf 119855693643860) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125907840311491) (lf 963882482120884270) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 124809334865934) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342661) (lf 10335535130) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 3441021) (lf 120959433932868) (lf 204817)) (node (lf 12550758563) (lf 123151745122332) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 963883582437834810) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510992432) (lf 124809335406672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 112159112134700) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 123159664394268) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 9371981929517390020684) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915598835820) (lf 9396011020) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893717) (lf 117660226895879) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 981897974504865836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689952801) (lf 1144052858179534972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 882808890990297108) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 119861129461765) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1008923975952891950) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 1022413882503069718) (lf 15638241449) (lf 15638241449)) (node (lf 3211601) (lf 972880884343177248) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646737) (lf 95660598853637) (lf 14765506622) (lf 1646737)) (node (lf 34637904994319) (lf 1135002771930857500) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104534087) (lf 1035945574522470458) (lf 52232104534087) (lf 52232104534087)) (node (lf 111830139851395718072385586) (lf 7305550241306580729868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 8926396460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 1144037459110920220) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 9371927887421373104206) (lf 1777753) (lf 1777753)) (node (lf 17114808558) (lf 12617629710) (lf 17114808558) (lf 17114808558))) (node (node (lf 50031738724379) (lf 117661435002885) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 14362214444) (lf 1564859) (lf 1564859)) (node (lf 827491) (lf 1135030259722092640) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 6125039690877872898070) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682161262724) (lf 139652339114110) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 1144009971320356910) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1022435873407041568) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 127554087092256) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p32934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fe31286d4a2fb053c27d517b886a10c401946d58d8a1b5489b91798d8a1abc31e86f68b6f16042db51778b12192c1f185c6a2eb189436fc6990dbd0e161c28700a2e708f411b85a2a2e316242c6821e905b1c7441685f6a2df1f5440b8786900f1c64403515d85ca05f4368915ca2db18948b5c5530d8a45a436a88590e3a1ffc4339108a2d3154c21086430d8a19a433686f5099214828b3c85d1001459621b8032a25f1b44172912ea2c710bc2158032899313244005161813e0ebc08c8032a2bf0af432f515d87060d8a8adc82710d945662c5858d0065455e36882e506c5455643087d390821f4a8a9c53f0c5e1baa8a8c61d0946106c0558446a29f197c8a6c85b10ba20ea384c7090e6a030a8a5d0cd1071452630e91350cbe451e3c588691071451631b91438d8a1bda8a0c2bd0cc544fe2c386a90c56168a89ecfe91ed60684767513b81a2096c1c182a8a273053c1945137a242219a3c8c69109f91c6e38d8790904f214c4135135849a0acc143482f905e17da899c5f7100a44c64208830a25f0dfc1ad512d8d8e148433686d8a257134c0a784fc8deb1b1437a51298ffe21a43e651278ada071a892c255056e0a1a891c7ff224321a442c478f90821e3a392c8370e49447e021823703c607f288ec0f903b5446e42b8768a233134c298410d821e0434349510f85be0d6a883c2dd065143e602086a702713fc60f181fa9fdb1a9c1864feb9fd63fc41f88fec9fd70fdc1fe8feaa1eb192c879c4290c2543a6029823b010d04c60858130a1cf042c0b88130a1c301542058086a1bb3ffc32d8ff4816b00fc05a47c190aa1f0236ec71d10b21b7286bc5e70db943261a5867d0a4d431e0f987169ad71b2c31586a90dcd342e20a80868bcb179436e88590e3a1e7c42383450be619fa2f2c5e50bd219fc1a2884b10a61e8a66ec109026d20ce36790f88e2f0ee434e80ab0afe166440e87170f271e0c3e887930bea11223d0c07b0a351c3e3ea85f70e3220ca161c2c31ad6363438787a09477194c24e470f86e20dfc1c48c9d17ee3554269814f09fa13dc20484d3029e13f412a8a3b146e42f40be870f0aa2342c1ee8cdd218706340c8803299bb16341738cdca17b134c36790d70a6e10dc1f34cdd8d9e1b1451d84d3029e1a4c27e83e721ae05f41a48cdd217721a43cf4fe790d2203a264c71510d5130e261807f099139360a781c899bb1b1442c90f30d46362a51cd0bb0a6d1e861618d6b1b1a1e843d7871d0f3e219c66e90c9218e28e464e4cdd8d8a05f40c98c9d06ea441c1a385ef188719dc37b47a1961207441618d6b0d9e363451d8a37188632741ba90c9031a06443d085511a1635542698cdd1c9a41747f4836b03561a9c34984fd05c20f740194cdd858635ac36787a11b1a15446858433217a2c246218c9d219205f41ba81d10d8a14f466e90dd0f3e1c743ad81a501562e6a3d0cd8d16120b0c6b58c43193a43240be81d106ea0e6415786c50e1e2fdc86190dd0f421c5443586fb1fce18cc0d682a8a19336341ba82c3219235aa86fc4a10acd431e36790c6a1931b3c84090c78aa2342c86b8d54a1872c246c682c31ad6310c64e8375218643161b6905ca1871a8c5cd825d0c021b3c5848a370dca14f466e80b901563b3a621c6cf0326310a161cb091b1a431438e87af058605f40bf8c9d0da2430c621c2e506c6096c5fb83771885430e1b8838317ee310e5cd82b1218d28e61bf86c505ca1b441b1825b21862fda161cd8d1612431438e880f0f5e1d6c62182c319391e4e31490e88e1f1b141bc90de8587153c3628a35147207441ba85670aca068c0d28399072e0ffc0af80e3046201a4391870f0f261f8486482c321bf191412a86fb21de0d22864c0e30a9e1b1488780ab0a4a10842594c439b1a2c24862871d10b2310c87a8d8a9887363458490c50e3a1d6c0e882e521920d940d190e71885432e2bf869f0c464382864c54f0d8a432486f886b0e2a20048655117824e1392862c54f10ce1ffc3628a3b1a5e134429085230bda05f40bf86fb193a0dc436882e51aaa0d8c0a7832f04be096c8625115829e13da889c2df062144460e182990381443e12888070e321e9c400871510d60dd4883510d8b0e1682885c74d109e1ce2884c6c50c86108437a86750a41441e3628345069219dc0be86f90a9e15446b58d0b21ee3552882c87307321ed638d87b4a207103c35c510185ca1a4a87fd0cd101d437e36290c321bd43f636d85e9068943ee36784d321f310cc29750f78d9e435a87ac6c521e71b6434c8d2ea1e31a6c31386d6a1d71b1487850d98d8a43ac38e885921b21e8438a886b21e31be437d86690bc61b5a86cc3470cde4362877c86b21db21743d050eb8d8a1e7c43383470cee1be2874c0ab04e5439e0938d2ea1cb0b4c1a250e385ca096c1ad50e183e6166286fc37d17ed43761a482511735436e2508562a1b30d242f486d6a1931b44864835aa1af10cc86ac4d30a6d20be42e882ea1a71b1c2688520a1a30e9420286a5078d433e3d790cd90d2219a864c6d106ba05f436390c92197148c2688d2ea193096c5fb86090da2200438a886b21861c146c650c783a20e62862c3290476087a861c64506ee1bea860c0ab1d4142fe05581a4a17b14bc2698d54a177136426d8032a1731624326821d0b8d42de03d8081059d) (ReplayFast.packedGroup 6 0x1b6a37ec6c50df9149636385248a531b1c29445218d8e1482291c6c70a45149e36385268b2b15fc2ca45978afe165a2ccc57f0b31431e31490c6a4a3162c92851cb80aa472a940c0f5016945ce2c39172a277194c89d51538d96454a86ac6cf21a944663679118a21f1b448874ff1846e3fc2873c04121cd04c602081308e07025405a421f80a6087a1f4c05507d10fb602a83ec87cf01541f343e580aa0f921f5c05507d51b3636687028dff1b3437f47058d9a1c120fdc04303f514ce36785328a631b3c29843638da20d8a29bc6cf0a6d14be367852e8a6b1b3c29a46e98d961ba205cc03f017107b62c681ec8763162c1d84137808204da099c0410265034e02780d28b8f16242e34cdd8082337205bc03f016d02ee01f80ba826b010409a4139808204e22d1c5870b45169e2c385a68b8b16242e245c38b12170a2e0c5890b8107e602181f88403010c10041fd808607f20ffc04303fd0f1602283c4878701141e143c9808a0f221e3c045078d0f2e02283ca86b71b441ad435d8da20d721afc6d106bd0d863688360a1e31b0c87845a58b0e16922d4c5870b511bb636586ec8dd71b2c37546e78d961b9a372c6cb0dc945c60299170a1a3011486847078e0e005a5cfc0e907e64772595cb9f056e0af45954b9f97fa0ac45cf527f87d2162c1d68692a4f31a4c08d9278a4fb1834130825f0d2649ee26a84d7006549e6306860b0142456293bcfe524eb41241c99022a4e718f42d952718d021ae21acc3590c2549be31181f304d949b6172837f2301495e92b926b80aa13ea934c41b0942121a82ad05507263ff2933c6af1aad49960da857aa4930cf492452639a92154467c45a18d4a440c2d05261a4ba0e4c92fcfad033a3aea92ecf5b03363eba92dc4f724b31a0c35e4bf98c8a18f45fc525789f613dc1d683e6a4ab10d406780a0a4a705dc0ed52518812103c1d851fd8a2e47f274dc19b03423a6a927c16d02d61af2926c5190af5492e28a84faa4930cec04352479eea068476d5245867a051c19446dd8d861b728dbc25520b30de482c485ba36e216a82cc6450f3f1b0c82c471d8e3a1e7a921c68309de1af2920c6970c3e1b5e36186d6a47f1e643c2c8410f0948f68038f6905e2412291dc42121a548e60cf8de8a46f072c1cb51af8082010c35391128f1746bc3c552359f3e3cdc0cf8e9ea19f433c1cb46d98d861b62872c25521c948ce7a2819f1d4d44867a28ea7033e3e9a82dc1f32005416636b8867a242219a750cea120b51f6e42087da9f430ddc1ba890a9d43164482c4e979d2e3a840cf8fa09d2f066c0d08e968dbb1b743cf523190ca48be3da8394a45b13b4349522b84060a92912c1f3244948a62b6911ca44f0bcc40fc81f10821e62912c69f0afe188c158824d0b2a09b4911c81d10a61e0a90ec6a7243948461589210a4431b2412a834505161e3c3d2521d8082010c16e921ca43f21a43c5521d86720c3a90dc1f31c1948662c88e749c3b088c70e51fba3f601a290bc06923f602ca90ac25b06fa0ab27a4c0410086049c1b78f48a42742ec3d75211849a0a1a907c1d11ff948368948442a417143c35c520986720dba903c841103d1c260238708a40b18f42d84723909e1c8c034476f8fca07543d6876ea3bb12d48ee8068a4072074429885e85270a4c10f520189e2071a8ffc7f30e9321543a451fd8a32021a8f3c17523cd212642e88490cfd47c60ea91f10e991d0e42b87428a170fec28551fba3da1c8209fc103027d47e68fc854d0a9e33ea8fccd4b0aa633c288dc55119dd1cb688d872c98030dd41b98c00a3ef0144029832ea3eb1a7c425c853109619fa3fbc84f0fed47ce3b3873590aa1cd28f8c84f0ed547468e88d3ea3df1f7c8f6c8570e5947ae0a7832aa3d305dc8f3c0f9010d479620986b8a3c703ec04351e18e5a215c3a54d398a9e34e28efc6cf0a89282e5058a09010d4776391884f0fc1476e02782ac946728c45198086a3b303c404351d7a19e0e528eac179010d474e344850f09ed47462a98cf8a39f09441a450d7a1a61a6486b51cd86923f9c29451cb89a60eb41f251c98c4e1b6a8e3c2ed05d6458a1c2c6cd0ca20e127f3c7a90f6e2022380c6cd0c921c023ffcfe70ffd310e1ba8c43068d1bee363854f0df54326364817f219147163db87a89053210441451318bee44c43d246fb86ea1bea433c8670f3e1bde36286f70cee0d128e1d0bb10b1470632f82af054946fe2fe85f907161c128dec0fd099a46ee04282cea37318748a051b790ba20423ecc8690fb146d6357863d0de946ce2e5865ea36302ac1dc8448a35f21a43d751ad85620e628d5c42908c946a620880868eab21543aa47258e4a01a23cec80b0f391c7638e877ea34f200437a51a58c6e1bd2418c8310bed468e29d86e90d0614ba8b2c6d10d220bac17691650a6d1c5638a885aa343128c331512d85ca44e2400c6c710ce21ac38e871510b2200489685e70db5457612d915ca33f096c309519d81a212628cdc8690ffd466636286faa32f20442b3519587c642e28c9c6430df54646361862705621b6c8c7c399102b216c42e87b08e331c6440a50e38da2438a8c6c261031e455e1bf9156a3171b44172837f06b946263049184a30f053c0e142cba2421e2a163c2cb00fa0b1a8c2c6d107021c128c1c6d1032643528c0c14f065d)) (q (ReplayFast.packedGroup 6 0x146a9d5c10b02654ea618b8692a74f167c1e353a588aa0f0a9d1c095016d4e863a4813ea73f0e947a485d7078d4e7604580c3015e4e6e8f68736a73304a49ae813ca72f0ba40195395874a13f29c9c107030e04f43a687568def433485d86f6a7231ec43d790ed219a1bda9c7c68f06554e36364938b10161e9443786f6a71719cc33d9389a28643be8778344a70f10cc29b514fa29e1b5a9c2c24103f54e0e0aa9379020e4e069bb8738a35301148d4537f89a613da9bec4dd0d254dee33b8344a6f30244061502987fe0fe481453778e9a04f23c5c78b07294dd693d84f6a58b1a6c96253738d2213da7a4c4051e9134e66a98d391a854dc688683c11e914dbe022803f08d143fe8cc90ff0acd4db63689100a6d705cc09c5369a26e1b6a9b3c2e526914d9689b86d8a6c703cc05d53618c964d7e10d85c6a6bb1d0c3a5535b8c96184a9acc0eb01754d5e355836505be1b9c3008360a6ab049c17a53538942331a9a8c22f0e494d3e34c929ca6271884989534d8e621d1a9a5c07b05994d261be825b06c54d1e20e8448a68b049c274533d8e4a4cf29a1c64517d94d068cd875aa67f18cc309533d8ff2141a99dc6a30d714ce693e835aa66f087419751efa3de02c299ac6750bda1482993c339264d43ae438886321d54cce63484a118b14b3e27f92cea65b1a9c98d4c258d424cb461253318c960f8c2e0532f83e61a7c2ca532d8d3a30fa995c6770df94ca63229198a64f0b747f65325a32631a2991c6990db14c8635586e6a63f1a8c35e531d85ce087a98dc3390d794c6616e833906154c5e0f982f2a62b1344291531387721662988cfe906a63e9a987d27d06c14c3625b930b88524b7632592dca6130dc43665307812600ca5fbc64517ed4c1634d86d6a60719145e553018c4e09b297fc2df06b942f632390bca5fb17242e1445f88be184a97dc69b0db14be63918738a5ef134468d52f581e611a2979c07b09994bc631683c6a5df179c36b52ed85a60d2a975c6530c254ba687f8564a5cf0b7c34952e58b0e1a4a971c175010d473621691cca5c312dc29c8578a5bf218c3b181a4a5bb0f8c24952db8c961a0c1f185c10d6613d296cc3a90785192632486fea5af1b5c89b86f4a5ab1a8442552d38f6e1f82968d0cd0a4217b437a52cf8b921ae2966c8070a454b2e89b86d6a59319342e052c783ce07e2962c12709d24b0e36b87ef10c54b0607882a8a57f0e941f252bda3860d1a95dc3b909c2110c95cc7d30fd94ade29f9290a56b145c2ec86b8a567137c7bc47bf87761efc03452b18c561aa437252af8812102c35c45a18bba16821e0c62d07824432424c84910d54a4e3159292a55b0ee488452ab8d46468c20b86bca55312f42bd52a784921782952c2290e454a8e9028524a5430b4c1a350e58c424392884d10918854a7e435916718854a7631386d6a5370ee48484851a2ce1c5442852998e161cda94bc13d252b1d2438952938d524432948c62f0dc94a3e2ff86e48ca3194437f47ff8ffe1592946c59325171384944c7ef10414a1e2a186e4a50b189436b52738c5e14f43725217a2461b62902d1230dad479e31786e6a39f107429051cd8a7214ba8e4c23f0401468e35186baa293091c2f0513588421482884c4e10fd6200a87ec4d30a5d43961dc8592a1af09541a650c98c9e1bfa85ec24d1015125630384949e930e941f44c43883a434a5cfc04d173d28e601b921690d30bbc7a4485d8d92310a42bc6c92399179636185e490ab1b0c87e4853883a4322428c6c321ad213e1599148909b1b3c51c45a18b0e1682423c6cf2345210602a90bc8e2f18a438b483f8aa6442241bc58124e520d636490e4827f012409f48318b024812149c053052520ae12291e6903b1b248e7481b8d86472240bc63b2269203607a82ce8b6b16042da43498d920d222c9c57f0b2504a601c81288b6316042d843bd807a0ef21ddc03d077502c601b80b0815b00dc05640af806e02ba059c0370165050e0248142828301240a0413d809204f2096c0390259030602380c0818b011c06240c3808e030a063c047018d081e02582068413012c104420580960812105c04b041504ae01c812a87a301341e843d3809a0f4a1e7c04d079d0f5602683d48df31b1437c45b38b0216ca3c0c85d0f011d7642e875c8f9f21743e747e990ba1fa23f1c85d10351ca643487288e4f21a43934711906e1c423bdc8370ef51cc641b87308e7720dc39d47c7906e1f8a3e2c8370f8d1c36427870c8f7b213c3de4779909e1de23a6c84f0e991d1642787448f6f213c3e2479b8f6e1e6a3c4c7b70f111d963db87648747205c1d147ef902e1fba3eac8170fa91d8e40b87629017210441847fd908220fa0f0c85303c11e5e42987968fd7214c3f547e590a620723d6c7ad10191efe3d687be8f971eb43fe47bb8f5a1f923dcc7ad0f951ac640586b08f57202c415477d90161eaa3bac80b0ef91c2e42b870a8ee7215c3dd470790aa1c1a3b8c8550ee91ac642886b08cff213433f4729908e19fa2fbc8350bed0e8e3dc83a283c31dcc0f047278ee20782034c72900d11c8639380688e3f1c8403447138e3e01a200bc713002d1c4638880168e1b1c3400b470b8e16005a3d4c7a90f6e4a0e43986fca3271b148c943458d920d121a6c6c906990d1e364834686971b241a546db8d86) (ReplayFast.packedGroup 6 0x4c82a30c6a30dcd517e9918a70a8bb448c293545ba2ce44d2a2cc6d7224644d2327c64f2309513e94e914d22bd17c62f88a81289b0e04366516589fe13d2884c6a324e529e629b843922c917c631b85f114ee164c53f8619289e29e453a843328b251343489108a8b31abc53d8a7307c6515e287945189a613d2a26c4330b2629fca0b86d710b243348a183712212220444292e589b2136c0c9836304be098401952cba596450a884c1930a6d29e62f88a770b2629fca0b86190dae44242f88a770b26220444286d110c22164414919b219a29cc97284cf0d2249f4a288a7b0d5e45e41b8933906c651340be85c90b96149c53c841d0a1e1afc536862d0b460c041b754518c6e17c453b859314fe29cc97288851102135ca2788610ffa18641f193310b92197424f92dd26c245ea972d10928a229c42688a7310c220a442f91090d8a505c36885810d5e212c168944d0b964b9453c544f8be229dc2c98a7f0c3229bca27945722d629d2a2bc4d314e5513e2f88a770b2629fc30c910914de513ca0b92cb236a5146a288a7aa8ab106c24254538b921972a28c58926d9513e44088850da2154c5398a7509a6460c0c9860b08724594349544d906e080c93652b3a306064c3088362a2131a0c2f88a7714e6420628791148be317c43578a7b14e6156484045f18c6e4acc37a886f0ffa17c453684ab0c36198c15e8a4e8be318dc95986f510de1e143fe886b22ce1c54a058a7f0d46442443686c5282e220444286d10c5e1bb4538853d14ea134429085230be205f442582d1261e29ca884c365149e29a415e861d22be198c2e4849f094e12ac5378a6d0c5e10a4884826d04ea17d4051846b0a7a29d48698a70a5674acc53954478d464db29adc4a708421212959c54f0aa229d453784d3288d42062c48a7705ca1b4444088850c922a04840936d24fa133c26984d709aa29d42a790b10a8a150c31792b3100e21c487a8a6f23260dc41b1818f24da086c01950f58b1243d2959c589226a1484537841926b542063248a8105ca4b6c5378551289a4202849d093256642ba840c37f2101513634183712272053c35a84f6a89747144399142a89310b486a544783264e1aa22c3312345510e4309240a883172c31a915ea87f164c53f543d8326462a2c9c6a30b2550ee8a185ef068950de15e826ca86b046426e515f8c3a457a884c1ef03e6168c53c510383ae14442bd500b905a1dfa2c9d2b714da29c4805853b14ea134420e91030b260ecc1dc8a79286e44342d4852114fa17242eb81ef100a29ec3c287fd0c6a186c52782bd04ea11043304593a56e29b42c9861b14f9164e53e92b714da402c29d8a75083a29c42689417286a164c53c94370a424424402880709fe1f4c4388443094629bc35c85d714f646d48648a80a86f22044428a730a1e1af435c85dd286e2a042a98a6f24924aa60ec92a8a8734b641e183a509e950de35c85d70bba1af486486cd0636495a2c9d4170b26172435c850f14e550d620e84d10ab2505c441887f10322084411919b0faa1fbc3da85270886112427484e1020a127c25184a9095a02340af84ff0af629bc0e590c9150214243f987f50ff21d548f68725030a02b415d8375073150ce9038804a20729c495b8a6d0c5629e41dc900b0dc6440c83154318b26110ca17c7d51041440e1e584112205402e95b86e50c56293c53e900b058e0af45388a6d14f20ee419c92ab079640c2805ca7114da29e41dc8a7d149e29a40f9900b0a2e0f2c16382bd206150b61218200a0171ae4805942b88220f2a805c6b90d7a0924100900aa85318dc1ba938ca84f175c35f5425a26a201c43186daa8470cc427f86bca82f505ca0fd3cb150150769098394a8331f544215417a82e29e434e8a70a82f5064a0b8a68a833506453f862b283e507452754218c6e186c255865ca83f506453f86690d2a1b9c1b28a6b06ea450c31b8a7ca83b21ac876941914fe19bc34a86e706ca29ac1ba941b84a20d12a0cc69914e1505e3508a70a35712dc8d5541585be444c185817102651f8e3f1883aa82743348a154118f122112a07c62d08ca11b488680f70bbe1774043540d8b96164aa05c6190db5502619c9106a80f452c37a5405a29619726bdc2c31af5500e26184cd01e21272a00c6b30d2505160168027028a4dd29ffc10d27ed4ff63dc873e854b193415253fb820604b29fcc5f90c0e11a2237c5c70bc1119e23785ff08cd114e23184530c251dbe073876f09614fde0b78132a1e70f1c1e1862d21e54fd601b80e30e254fce300861108d54fc60d080b2a7df105426653ed834204aa9f5c105033604aa9f4c6ad0b514f9e3dc87528937137c1d083ba892b125424d53e5a06e120c77c53e381fa13329f0c45b09994f7e04280810a354d2e040934aa7bb04f40098204a7b70b3412282470d814f660ba81daa7af01fc0ed53d58bf2181c23550b58cb642d29e9c5cb07794f460488708a79f042409953cd81f20b3404081daa7970e2c36653c981e6494a9e3d36b02661a9c086514f8c32453a9e2c3f70e454f0e30c9304a7830b741934791829e1e448c053bf8c9a08742e153bd873a197c9ddc7fd0f654ee6116803b0092055c39253b782be04fa4cfc99f0aa626fa08bc117012a0d540cc53b5822e1a4a9d9c10302554ec616e8692a75f079c0fe53ad8ad6))) (q (q (ReplayFast.packedGroup 6 0x1412adcc0f701750c1e1838304ab6f021403f82ccab6b1a942d155b388f20374397872b0f6e1cd41e78011018956c62de83e6ab5f11f406355ad8bfe1262ad5c50f09f556a63298496ab4f156c23e84b0ab4b059439155a381ea1c0aad0c6090c221272acfc0fb03b5567607b845b2745006e0b9801b0265566e07d9252ab3303c40694d0b848e342aacbc09f013a184aacac43b2a6d564e07d84ccab2316e424583e6ab1f0b8401953a5874a4e92ac6c0f10989065642681950065478e0b491e2a5cf1b44973558b85c20b8c8bd55898836110aac3c2bd253a56168a68662ab070adc32f55818d464adaabfc40707cd0aae39a87490186003409e42a385561824151557d8c760a2a338c6730ce217daabdc5810c6a20b2abcc5d7277d50364399198a5e34bc423545358c2e5032087c16f02664eac0878534aaef1a14194557581e61c0a972c69125c955ce9318d82aae302d4233500183e6400209fc103027d55be0d78532aadb0fe41d08477079d4ece0a993b28fbf546c23b87deaad70f0ca9b83a7092555a61f2951107d1559e04595669e2f020478b556781ae02baa98c3a12a61559623b9530aac70ff4392556183be0812aafc03d07f21c9200dc023003605cc2098086aabb1024043550981225422aadc03701ce0554aaa55598d6a0432396c72d015d555e39287f90a1155560249296a9bb03dca6e5553833607528fdc19f011a038c8fd9532a76b04649da55518116068403191ed0e8602bc1db93ecaa9f4f9c1e9554d833647c2aa5c3d30f721d4c09e554982ee540aaa3c2e90d25551601380b4aa87067ca91554188220f1aa9fc40b07d154f623080b6aa7703cc05b553981e602d2a9bc3a5080a0f0aa9ac40f0a3554ce0718441015d548e04680ae8fbf1f843ef87b723da548ca98c3f3079d53d61248086827f054ca7a813eaa5f035c220952d88fa4e72a95c08b01ae030aa94c40907c9549e1898692aa4b0fe42585523802202baa90c10b29ed4f1602693c4aa3f006c0118086aa3b00640108086860b043409942fd860a0bf4349551b87e611dc2585519882603ec2625517801a02ba87cc13521f20432a8ac46107851efe02683a10f7d07f617e81fcaa2712f48fe55118c96170a9f5c15b27d5543e18190e6812f025c04c8612a6ef040c9bb550d8b3e0f12a85c47d01854e9e20893a6a8fb08dca3e550988f2030a3a3c0390e8d541e1d085af07a1541607580b4aa0700fc0798086a3df0fe406e8441011647bc25955018912123c30954ff87e20e841e783bb0ee61f0aa7ec373106953ee1ba82510ded0a761d483c885230a4414e861284eb09a4058426b84d617a413a459d8b3a447aa7cc775041147c60aa810723e204f2a7bc17302651e8603f87a0a9eb4d740954d0b81fa342aa79c03d07f61c929d2c40d274953c604880c0860f0c1ca4f53f181be4fc2a77c339293d53b604d9158a70703649c154eb809e01ac15682cca9d303646de54e786725232a6dc153027d387634781b503620cba70ad4db1c3a38523a3c7250e8e04aaa72cded033a36929d0d3a10e25538e06f808d01595386099830ca7af020c9eb53cf81d2036c6de416782ce4f3aa6fc14b22b1537622d80b6a9b708bc1148e089c1f00f401d8e0ea9b305c49d54dab81be039c6d554d7804e04caa6acda503423732a69c09301a553461c482aca99f1c943b681d4a99b1d3c09e54cb8ade1b92a64c1af03560ca2a63c16f027153161a381a30ec61e9aa61c13d23fe140aa60c6810d7552fe08581368e5b1cb40ea548d8b0e1634a4654bda1761e52a5dc155027952e634684f6a96f032c24c54b5869617d4293528d8c420ee494654b39ca2137c73454b18b0e162c1e354af8b0e162495391491c7152b63d58720a9570cc41ca4889910e222404348819102221404354a99cd239842b08e06a94f172c73a54a583b602040b494a38d1e16242c6832906560e2410f54a180e601d40ed549f82e204e2a4ec2d30689526e43590ed068d52666d681a11ba1525e2c3858b292b103c1e353e181ee4f82a49c0f709894796340841523c94abe34092aea92306440c69158a91f1a34028805509fa27a2a46c24103f9522e09c8dd6a9131bbc8fc8d369c73381c71c83931c652e7e23c8b9ea903161c2c480830102178278bc07d03b53c3640491c5068d3bee21085249de305fc9504eef81fa132a49fc54f18f50c8e02483231dcd24c62fc86010551141e1fa83a109be0f4c28387c50ff10c8e19186a700963bc418e8efb064601347888cdd1dc624c478b90d10d4a1acc786911f127e3c7a498ccdd1dc6012c778831d1df60c8c49884df29023c32498c04b1de224c41788eef0d4a447aa40c323009a43447884dc3874a0f1a49fceef05e2164449f432380963bc40268f111b865204278840900a20c8c18e86bb0b7a49faa43c4330931520602594811de152162798692a9073be41c98efaa9030c7435e547f8b7a1ae2a3ec1e303f10d6e175825f06b551ee2d4824322192eee25584a7177504c60b98130a8f303d407e8468a5eb03ec97a547780a2013c0e45473832629e4a395475885a14e42995473832651c41b14a798d2229e2a38c61104be0984426546f81f2494aa36c3b9286151ae2a48578a8d310b4297546785ca4aca2f8c5f114f951961208200a8c71cec3ac532186ca) (ReplayFast.packedGroup 6 0x4a74158824d04e221823cdc79b10c95a6eb4d9630ad930b941bf9157031e47dc0c59158ad8f09341589622ad8b182c34956c386fe51cab60c19328e95afe1b7918a88e711cc33151c187124702b12d625069558f629c963cad7b13fcb5656bb97d608746b745c18c961702b5cc2e30d255ade2f9867b06895ad62e496ac8e670cdc39980aead671c1c395537f8a1e4dfab58c16728115abe90e836ead5b1a9c19c86be86bf0d8c1af82df06dd582e27f960aad5716441de56a98d4a51eab53c6830d7d3a960cf8ea4ad4b0ee4ac456a3824e253ab50c25b2d395a7e3298498ad3b064c8ab569b82fa455a399c79d0e65555e1fd9556ac1b12dcb0656999732172c5ce53d181ba12c49e887dcad2f012c023828cad2b1a1435f56938836202ab48c647101559d69bc81612ce95a3e0bf9630abbf094415e881d2bbe57a2b27d0bb233613440bf964ead1b17249df568b82fa4a82b44c05300aa171a3bdc2050ef61d3ab43c1ef03d95a1642f86d897d32eac1588b3497132e241588be8ad0710742235681877213a2b3fc6ad25cd59f60f1821ea3e747cc0ea472d811a037c0ce872cacf704140945679807200f427456778c5a1692b3ac40125f159ce1d493a6ace30e3c0d1566f821a04daaf0c2e72bc159b62519588acd710cc8ce5289a5121662b08c69d0c3658448725669842e4f0232bc3b90d3a15fc20e861b240e1f4c40590e50cae110a98cc6a72631599e0bf9660accb0e2499b5663871244e2b30c37304aa0d22b2fc2512c4602ac40e8391034950bea179346acbb0dcc12a965b82fe590cb2ccfe70691595e2698692acab18fc41643bf80620efca3d5653a8fa0b9c8c05651a2ce43b4b27c5270bea0d22b26c3712301592e10e8326ac930e241965647a77e2c327edcfdb03423d7aa5ad19b217652d2b22c7e12a35590e0bf9616a82350443315641a76a0662138c78504e158fe7aa96091d1d58f6a3a95d9218558eeb0b9341034d58e63f1865ca08f411ca4f8f648f0f09c40d287630f0d58de31d878f0ffa205c97e915eac6b1e94a0ec78f0ffa0a1c32f92fd84064bf27d4c255056e50741a2434d89a218ec12a86c90c36585c7d486730cf61b244018809109647142f9834cac67103c1e1563189a210842934fa9883a3ea2b0dc4292c3558ae15e8398a7d310f433145a3a7d258ac2d1562f8f6243b41a4562d875258ae20883c2ac5310a423556278c76457ab12c67b1015588e055862904e1588620d84489f5344ccb0b4eb19ea63ea40cf8eb0ac3f3d9476381a11fc15876314880a858b091416251a18c724682b0dc4b7093151c6a388a7906c1586624f87fd0cc5583e34e83b92c1e585e2689615883a149ab09c097016d58463f1865eac1f50cc2cc560d88524672b05c3310d7d582607a80ba874f0e9c1e451ab8c5e46aab03c63b0cbd581612d838306bd580e0fa8032ac030dfc81050e386fa438aaf2c3832bc957e603487bb09613f4e0558eb89f573f4c7aa819b1f5557b6afc95ed174157fe02a83e1006557f611d821eabf7185c2e594410fc64cba152c21d054957e615e82b117fd57de326821903da50b42e155f589a2149aaf9c051009e071aaf8c0fd059d0ebe1d784dcabdf00c48b955ed856e2cb2af5d47b010a1044af55173a2e6087aaf5c1f90b4557a630e8270a8f716a4a3d81f8a33b194c8ce45f7883a17dc40591c5100a214aa70c8070a49505604a80b8a70b457c889c82d10710c3616f94150216444c9c2830ca82b0b7ca0a81fb01020904a7055e78b92197aaf2c25b221d578e0658494abc3096410b81ecabbf06741cc55538c76554aaeec5310a66136c21c8032abb7086c0f655d989b210dc29755d78c2e574c38e941aabab0ac4126926eaba707cc1289436a38319349df821d0b924702a25c8590bde512aae8c50f2b9f134c88a55cda1724efcae5c40b07c946ce15b91b2ab9319042e59552ab8f134c8e655c58c8a0adc8829198a547107495155a78bf21c12423c6eb0bfe211a805c2b3049a402c1385587849a0acc878926f0f1221928e1d305238620d2a0dc2d328354dde0a99376a81f1a94a07530f8da24c3a99cc6d1267155460ad95508fbf038c3ef47bf87e21efaa75c06f29d550962a69424a4fb1b4493e527f80aa49faac1c3ff2b4d54b606f952caab71864ac355538c32560aaa3d1712a8d542e083955aa7170554aa9493f927e31e2283c15f0a0d051603a8144a6e318b49b845eb8bd64e2a956c69d2559213e31d884ea3c701448f1550981ba542213ac0e104e9541e06e950aa7db0ff4a83539f82b204f29cec15b27d91c9e06b939c89370fd424d458588224e7a0f0c58503c1160e2c287268747160c1d1430781ea0c1aad8c40b2b615646205959083fb09040fe550d88225432a8ac40f2a2954662b89518a9c70674a7153c186724f02ae1c23f03f520de357883690631abc418429384720a4a406c245101929ae2f88a6aaa0b024ca8255c182de4eaa191c0470645370e2028dc2a9a703aca6952bf880a4afa7f8c0431fe156ee32980d10559563e15b95baa4630adc91893c285c70b8cac755bf9a5218745b655bd8f4e201c29355bb86e65074a7e544ba1760d129b2c17f0a4947569b291428bc70dd40bf944b069114162f185e92711140612291d4860f08fc167417182e20c1a032c50100ca)) (q (ReplayFast.packedGroup 6 0x53c01680290332070a1ebc14f065225ac4b483d722fa071c0659248a2fb053c1948175010e03b40e481990d9e134cae786b50d2502760a7865301a20e2472681c72e8a5f2c10b82112f9e4dd48be84f7013a0f5c34882a910560ca2be7c177010e1024be6c41309295f2e1c48791230256ec1ee825d272d5d16068865301f603e4ba257c9856e0934af457c783de44fab5ad1372e093fdeae7854882e3186cb5a86cb2796328464e97c512d225ac351850f2b025f1c63986b90d7a315c29d8249154632240b8857b220607648d490e12b5606c40b384952126154c6334171883a134412485c9093e15bc20a865d2872178441d858722ce1f3c0b88527088e06747fb57c78d46143c95885730d725c4e35e8415254d5ad6be38bb52e260dc464e8c9f2d6a301c34d86d710c21ff4b0392310a1e172419896a722295ad6be38bb5193a327cbe486d710c21ff4b03850f2d695f2664f869918e55f1e1c49713993e5f1c5da850f279632840a795cf18e6322434c916b0dae319c42c80d12c1a466c0e4971318ad5f1e64f93cb19420ddc64e82b72f8a143c6398699222a1a0c8a785c90d7e053ca0483312462301abe2cc9d0c6e18ec650865117695f0e014802d0331125e0688496a7bb1d343bc93dcaf83022c06057bf8d264ed42958198af7b1a8c37257bb881e011402780ef0a015ee635a84ef0d255ede81e8f5909be40c27fbcfef1fee137c7a2504b8722412abdac0b901765054b049363004e01ec09a8faaaf6743941dc942e8f2702ac3148792af6302e4a0a826106c14bae12d92eaaf5f1e943d387d3100e1d8c0bf841d2d0614942af81a49df7153477d57ad8ffa1e92bd5c41d10155ea689f947d0b855c6e365971aad570ff4b5543bf8c5a0efaad9c3f32b65560e06e9582ab5f0374ad7414580da0512bb7c6cf2edd59fe2c3967ea6271a7498957358d5e5cd2b64c60d2d91439634e90e4abb70b9caed532f8c464cba0fec1e703f95e668708087009e1252913c623265e07cc91352478c425e62425d2471ff117ce4018809109647142f9834aaf4f127c23546ab8d564a42bd2c6ab256d5e8e95c8448af4313446a0579f8c565b32bccc3b92f315e7603d84c4af37034451d470f88361c3abccc4a12b115e5e31c84a70cb95e5631a865caf270ecc2e49292af2309541a251a18c36468295ed2bd0db10f161d283c4af1f032c07f578d8a965c9abc5c4a70cc55e26255861b0cc55e1e31b865ca1bf154486f545589425152a61c15929855a4e3129692af0b15fc31086c90c8a095440557838d561ba2bc0c6c904a21874405545b894e12ac656528fa51e154ca2d48478a76211abbfc54f239d5df60bf9614ac3b58743d250db8aa2436abbdc3e309f95de62a884a70ac54a3e32185530df914ce29885330d064a3a5e6c64517995dde32685c2979b190c5e65775849a0accb1156038d5a580abb9c50525955dc612a976aaedf1624b2b576da17620d2bb1d7630dc95dae36e8344adff5bfc37a57698c321b5abb3c3dd07615d96028804f037d5d8e341852eaec3134469b42f5824e1ca417a575f89a614dc88c842d0a955d7612a973eaeb70d94887860126410bd63ca82f4aeb310b429e90fcac3b106cb0e5757832629e495956538d5216a4b29947aab2f565c0cc575587c613eab12c2510c3a5892ba9c53d21f55d467b494bf1f655d3e7f8832aae9b488c937553b812a54eaba5c1f3265e207c17b46ed8c5e1bb2a5ec2d304a207cc1a594bd05ed4e261bc864504aa4e22ba4c4d326d913262648522ae8f03443299745a33a18441545743a1762062ba0c25d055944ce8999630ae7f191c20d882cae7b17242d9569188425a42b9dc691272e10dc29b573990be1fac272573786de438ab2ac5812ca95cd631e85b6a0b309443139058a5df459c38a92ef2be95cce871835b043d07de35681f7061d5cc630b880aabd757acb668086a72f0b9c9cb572f8712417286cc37521b15cb60c99118ae5753ec3bf5729a216030ab93c4330a655c96314971cac075b34b0142ff85fe1a4ab91c40d09255c8687696b7105d433e8679178ae3f19f4274571d8c86106c9c6571b8d564ec2b8cd0bb28355c5e2a59072ae0b0ddcb825715817250541309156ae2705f4b0b41f783ee07d410f4e4d87123932b88c0d105454a1e3559286ae1f201c621570d96462e3c1588becae1703cc9ec570983264d2291dc55324751bb629e86ec8cff1b1433f570783265afab82c64522855be632296f8ae0718dc30c92caae030e24883543b83e63d2a33fc5eb0cfe212c8e2886d287517ae2f985eaadff132498a56fd824e3ddab74d6e9192a0ddc5d9545ba8b621aab7dc1c70386026c06956f98c862f228eac64506ee4752b7bc55318c55bd6837906309be3da2b79c08b01ae02c2b78c40b09f55bbe34184fcaddb3fec829839320815baea6981c0add30dd41b98beeadcf049c7b456e5824e5b8e829949f1eed5b867fd8f7703423b72b6fc6ab24e55b762148468adb710341e54b23857a0adc59153998206054c9cc4311861605c41885641ab2e5902b6cc38b22711ffe3ff9314adaf1e244045607856e581ab6ac40f07951c3e3879588ada71ff440956d18d5218ac2d456cf856e18ec33156cd808a010c2d45603ac06168ab65c54d24754ab626892ac85f3049c17c42718c4e) (q (ReplayFast.packedGroup 6 0x3164552981b0d4e14443548c092756325c63a83a707726022c0dc97112de14ec88c90c321fa182c26986cf30330b9c34957ffa796329464985511902134c63490f7032225bc4b894910d9e1a8c34997ff225529e6a388a790dc25b12c0bc47d0e4d60567f2981387224172aaec0552ab941ae9b3825b0c9a087499b81b70559417e82f8f6509be41aac08c86b21da1c761ba941a8a5353f438e95d4851b19d42944285851a17bc142580f8c8a1e7ac06c2b120490bd636384d10d420bd2c05c6a126a960260938f6cb00f0c9c0dc832aaedf068475f46fd8bde1bf2b4fc4292d3d504630d863b05665044b11573b90825dbc86a84392e75601620383e8b00719bc36b56b98d4e1b3c30584392d715b1636796c50a6d600635786fcafff0f749cb52d589a24b52be3c435019e1272976c17f25d95cc62bf9730a70b20b49c2877f0b925f1ca1b57fd8c3a4e1236ec6dd0695112e33c866b0ce619ec2f244458896179c22257fba9fa5eb4b0357f984a243be1ba879f8f3e5fe433790eeaff3450c334879ea2fb5e6c8be95baafef201c4388809238a5f62bfac5c70b860eacae557f3848607eaa09c645235a20543d7866928254d0620e9340a5bf4b7c87853418a4a4d0485f57f1843a56eabb9c6a1024e0bdab2bc6252609512e04a8032a1af1b3cb2b47a98cfa19d41bc87a921ad141633e86750cda0dd4282977328961b5abf7c1c30136071abf6c6a70086010418754b7897252dabf5d1f91a810c463538310a7774eec1cc52fd84a2596a40bc63b0c321b5c430878f0566205c97e914eafd319f42944815a53a20548d657e788160f9a85ec57f21795d76364975cafcb092c8ab5133884244cabf1c2c72bda5f868188591200514463418511029213dabbdcd7d03a22c327edc64b07c65dec0db849c9d833f6c7604841ab9e44ac204884098c3154463052d184e603841364c5da3364b424acc95712b2317404e8c6ca17b188c85e4c5998b2571c640578588365e12befc6370c8a2f62beed3bf17c95f6e42c90bb219a5f62994c37726515f661ba937aafaf44dc8cc57d58c3e1b7abe9c3792331327e2fa8c9ea1d703d49d150d3a1a6201c87557d181563b429bdd1990df217bc9bd44918c221244156473381be074c399568189a25a02750cea120094cae2a991928ba71b14321841b10161e94437932b068913a620e84d10c420ee4362857f1922310c95688051006481c3e9880b0fd6439422484430c7a13a4117840101c6057c2e9542f877250bc98952d3aa624b4ca8d51558c2e0ee48aa9174a41b185c1dc841d188612ac90654438afe5e04a2157cf86ee205abe5c63723315f162689458980f301c942566d81fa131a8aad1552cd95e562e59794ae8b134430f9458ad4f053cbbd564b885a14da891d617224645d2a7ac6852c95219e322825506f2219c99154ad809a012cb9a5405807200f427552e987ba13f294fc375241f450c89b9322a2fb0f341019734a29b190c2a986f4a22f18e431d8bce994321843fe9552993f099c22445d3a95a174a64ec4c31fe932466219433262532262498c7f88120fa2639c2b72341319e31b94052349315e07c82ce980f4534b674bb5882a53d25a2c4332f352a8e15e91a092d70ddcae2456583a215920b8c17118fd0f5e25386190ac6216c36b439b81a2467451d84bb07d105c64b58c8918e60e6c9e58ca12476201c43181712646327a0b8c3d7192256040b8496b87ae574464849698b924cba1ebc3d7193e0e6cbe293cb194215444b484ff12d63224bac8c570836128486d88130fb612141e6912a92d725a427f8c7307364f2c65085512d9613448b48803100e1fac43884e523260dc40a79409180e049c551496998e60e6c9e58ca10aa25f144b4869109a63224b6591691006201c3cb887123261bd41b88677029e502489c8c0706624d545514969ab9e3224639839b279632842a897c508425b2c40287db029e13e41e68485094e32721ebc39b2f8a4f2c650855107ae217c42c87eb233643348c986f5107e0dc433a86691912053cae79409154613fc603911718e50f5e6398699253a2d121cdcc672f8a432465083d706e245f4648839b18ae31cc4b48c890a9e4a7c8cc496992d625a48be8c730d9e134c87d90f7225652440be819107ba2a8c2a5971b272e301c34981270dc25d421cdcc67219232848be8c91073631cc5da8c9f2eb23224551854f241d2ed61eb917d19220dc44b58969013a2ed434c8aa303a21b644328c9d0f6a0adc1cc517d873605c425b87fe83d307a419547ff8a1e15ea1cdc3d706e225ac4b4809d176a4324650814f2f8a072c0d790f719121ffc27b839b192245f40b8cc9d02e2315a8becc9d056e0e643d887af0e2a43348a186692b021b6464f439b899e153c8cc886f10d621cc3fe91670f6a14842f38c9d056e581c1cd85c906625a9a3ffc3d7035e43dc64481cb06e2432465097c509fe143c648854f25d246621ebd0c91942053c4b4896b07ae1e448c083dd0d220ba4173803309ee033c0e481c702fa430c0e58c890ffe143c64847ff89fe1ffa1ebd0c91942053c4b4896b07ae08ec10691390d220ba427b84fd09fe0f7401980cf0392071c0be90c3039632242878c910fff153c3ff8c7287af25ac4b4809d029e45c410f8029005a0b9c1eb912b09f65d14289917cae8b) (ReplayFast.packedGroup 6 0x2dc40e890ce86f72f5c5e9863d0d5e153c26486f4823f2db43c58bd4814f49b4172837f23ee0294b6488bb0d464db426a927d22ae063c26b80330436085c0ee817d099e5134896814f2812491411d833104064acc133837b1a4e34ac61389db13ae2f6c6988adb16ea0744158824d0c820e743d987b10f1e459c3ae82890a4e06940d18421084e1094053811f12e10dee936837f225a08ec05282e5248a099c8fb96c911761a8c9b684d524fa455c0c784d70066085c0a794090da243e4a2682c706f630f45ff8afe86f70dfc0a79409289a22ec36880a52d920b9492290f924da47dc351936d09aa49f48ab818f09ae00cc10b82c7256657b47ac837b1872049c57a437b86fe22eca26926d05ca47dc05296c90d464db426a927d22ae063c26b8033042e053ca04912d0da2491487c82c71892576caf6823b04ce086c0be84cf267251f419892b306864104371854308a60dec214933e86f710ec363861d029e57b48018e31204a3e247ac804902a6536c3a8874b0e9e1df48f6837b049a1e1c54981f3160e594c89f938508c246a42138ebb01aa02ba3c3c03b0c3a049c0e88787188a4ef4053822f0b9a1c92624c2c7188e2c445ffd5ed024e3d62229c6c7058e195430984530832114422685270b5220143fe8c491b9e34445ff90bd1b0d373e30e84a71a122f3cbf19606989340e480682691dad22ee45d944d014a0dfc896814f28120b94922926d04760cc495982671a6a31242a296e516252cde59b907e9b930dbc1ae4c5da8ce410459bc3911ff528ce0c5818f014a49b41bf912d04760d5c12f95ff2e6523be2a0904091771b4c052837f225a053ca0482e523ee23bc35a88ba94130adc82049398196578c07d81c691df1b4c052837f029e502417291f709ee1a0c45dc36f26710bd62fc95ac84cf053cad5850f222a1a0c26a86b921c24aa4ad840a5858a0294b5790e2814b053c1bf82e5058a4cdc871865100ea01cc020804300f249b4896823b23ee4acc1b286a305ea099c45d80a5129e24144ec8297146522ee020804311de28244df8939052f07cc0938f4a84cf01d4039807910f622ec44488b52bf6230a052c2e506fe47dc936912d04760b1487183650d460bd40208045029e4cdc12d8dcf02fa00fc02186d1014a24bc46b8943127a1abc133862300e600fc02182972c1e3aac49581a12b024f647e1429789a200fc0228331052e3b4c26f85911db21adc770429784d202ac0d0892b073a56043d7893b0a9e3172133c6230c7a1604362833104063d2c6eb96e31d223dbc371826904ce16447ac8837052e20943098419105d0296172837f23ee49b4896823b058a438c1b286a305ea053c99b8dcf02fa02946e488e50a1e049c2688b3685eb01d4039801d0c5657aa052c073008200fc02180a5139207cc7a58eab034202ac7e1897b2b024f62052c277008200fc0218331024e3d2c0f98a250b021abc17a82d71d223ca405280a704d2050c7ac874f052a1cec0608ee2a0670ff494a478b8c8a0ddc158878b24210b16162903306fe053ca04801d24da44b411d821f00e60b94959836f0a8a1524897930d0c021844b7d856f26dd40ce936837f225a08ec039801d043e053c819918906fe053c00e926d225a08ec10f86b70b7a13ea819c6a327b2143ca3f95aa8a0f445434186b8858b0dfc8968073058a053ca04801d24da08ec10f85ab1b9e40cc81d836f0d46462435b85bd1b9240ac2835189a6625bea81dc37f302a4102819c37f225a01cc0a7801d24da08ec10f93d92b56143c88a868328fd373e039801d24da0dfc896823b05ca053c9a48363043e070c3088dcf27b140ae15882bd123d141e0208045207640cc7aa85072055373e0e180730032072406983e325ba15c427d4dc9a43a235c472804106fe21ec0938dc9225e438c7ae918911a60ddc4824dc99b924db4472921d11ae21ec09382e506fe4acc477817d099e49b4101814f06de2cdcac086cd2b561ae446f890528fe1724b0a88fb100a20a441b4b37a43a0dbc43d82e506fe4acc47788f103a2068c3ad919b0d9a2cdc2a785229b930dfc896926d029e161cb648ff111ea0114020921d11ae21ec47281271b9e37242c88dd50d6e52e2aedc2e506fe4acc0a7855928122cdc1b7854520e52cde936837f029e5024a3e8b37120a5b24172912d0662080c8fb86a326da49f453384cf22ae07445ba817d031e1a84093927b0346576caf087610ebe2e7459688290fd61e5c32084e526aa13fc33b973d0d7142969cb8692a1373fec0d0819d1eee4eac7de4f19a14a3c6423c909ab03f12dc24a581d9e2a120c84c50a1a152428423c8f1ca8d3134ca34581b89a63f6ac04d1b502e15ffe038806d0a354a463519290afa310242098492ac9b4674c02979aabbb576486195dca7770adc9dd96ceab8b0744ae254678a8e41fa94ccd470a9e34f28bfc1930a653f6e028805509f931664e8869918b126c64d889af006531664c8917f146d302634c91d48f371a6c9aa879b0db10e9e1d38193181251dca39946713e530261bf83a692e34a6406143a7a79632944b78971074e328c6048c930aa2320463484d3086643dc0c88fdb02e231644308859105243348bc912b079a0f74b9a93970406593262cd32318e93026ae88c80874f0e9c640451187725f421d3d7ff0a765764ae3911921fa))))) (q (q (q (ReplayFast.packedGroup 6 0x36a42d7804f17e6161c2c48ba51b3a16447e18a2529bd3f0e6f180df1b4603646c982951b3e36740ef8bf31b5638b46d88d95020a384c6d485af0742015c031803d0112005c3dc83d29bc7368c6f1903b28c5382e02f80631c15378e06c8de31b813956280849a9c2712347094de39bc644146d18e118d1e0a54938450b97e60ecc70885af0a15384e2c4858b2afd378e0498e131bc606f472a4de3a9ba378a72ac093009e00fc8ac81cb0296070a716c415267d384e6d18093009e00fc8ac858d0b0e570c08094dd1c25382e705813c9c370e841e74e139b460a5402f806101aa384c70d81df1c5a034c13b877b8ef604f2716c05f00c62fcc238848d1caa04f41d08e0b8e9e1f141e74da381ca039c7e18da31c4e024ca6e8e2c845f0884119822f1c152cde8f68743166e02ba9a6c0df27d64d34960548d87e61c92a45c3f70e49382e2c3858d03f6382aa44c19d23e151fe38f91ed25830674a914747820a1d1a8d4c249235143a6301860d0b12163411d821f21d20c6407e92c0a8cf37bc0cd8dd0a45301449144da381ca037c6d1546381ce53a2a25c6810d7d4ef614a8e1ca737041ca61538f86ea05c2938c1bb065d39462c6858b009e024c9384bf39ca2525c5f9527180661a3434781b1035a046a5f9ce5117e649c29c2c4710aa2522239ec7750e794dbe2c385890d0215c495386bca67f161c2c49148a6770fd4ad24ba79cea2e9c730530780da076a97cc37903e14b762b8959aa237446ca44510580a2044488252b3a73602b294ad463030d28ce2048a32a4fb0ffc28444f98d1a014402a84f8a4db013c9835239844e0cda914c10922b1486e2fd86811c7a1b9a8edc45b2b714766a6b80b4a31305bcacf515b81024eaa6f2c04f1bc944ce2c4858b300944b65bc80ab198544162c6858b007e512a14ac239052a45c2867c621286140ee0499280a01f089c102500da20a45e27e1c0d901ca36e25cdc6370c7a2e6a771c04f00a60ab2593c5870b121a0459386ba9c7f38fc02986030c1a0e0c8ed8e3e9db34be4a784e3f8d1e38fa6f2c0410b1a162c04d810b006537860bb92289bbb37746f285af1bc1393e7278dfa9cd305d488e4e4f9bea16bc7024e1f9c3e39d2708ce4f0b22384270fce1f0b5e396271fce21269138f6181949e9c5339d472885911c2d38860c5818f22b134c66988e289c33161c2c492a69c1f4cbcba1941a97532ea46e2c1a1033a3712704d3d92949373e6d28e3d088238fa6e3d4b31bad35f611e821e975348e46e34b338d021af2519c5890b1613c41f4450b9c12164470c449b8d1e16242c6832905264e3a208c6350c7234320f8cb330b0e16245198ba90ab235f4a4092a70d6e0ce4a7383ef082a102c2088e0f1b9e385c7348e611cb2394402681391bae057c26f850b184e1fd43fc81f10ee61c94256849a9b9f35f451985870b124a9c20883390d6e52042c38d2d1cd2394426f948a9afb28cc5d486811afa1ae46e78e749afb161c938850f1aa535e616982f29a63372c26f8e20975328cc2c3858917524a9c35b8bff082a34c451985890b0e0ce45998d791afa30f4afd8b9097532ccc2c38589175235e4a538d7c975328cc5998e7506762ea415e8e33101a0b3c0778db301fa03e46e08e611c0e12ac25381d10e4d373ea738e170b22525c7284d31a7b252a2519c68f0d0228ca624ce171c6609a46d94c258d1a1a3c3438681036606bc93c4bff8b0e162445dc07f11752fce2c3858b2a812f5e10285b2975716242c597e69753161c2c49698974f196c7194ba58b0e1634ae14b3394922cccb648ca496671a3c3408b331467530451986bd064e0cac20b81b3295d2dc6169869f04a207cc937923f05e52cde006939c96672ccc1a1833906cd2cce19c85871b0e5234623921b17412c9e35e841722912c8e08894ec9467161c2c48681047a1af44b8c4170bc122ee03e85e090db104c2654825ad4623323f4c50f26751d762c0863f2265190620991d8899318648b5437ba36a456cb9a42679f863a9c1348fd4823f1e043c640a789920dfc89682e5256647dc936820304760294b6480a7029e502492282670da243e4351936d24fa455c26a818f09ae00cc10b821b02fa0cc41a182c706f618dc08f86410d5e1e2c535875d024e3d6459182bd1642153c7bc478b86ee1e1e15b90248ebb2e945d3854f2dfd1906320875d024e2ccc3c58ba88ebb29ac3c58a628c833dac7ac8377057a2c9a1bdc0a724da0dfc896823b014a0b9492284c904ce51348fb96c90d464db426a927d22ae063c26b8033043635ec35786d1029e4acc101940906f651f487c84cf02fa085c32086e30686047c3ae9735106e0f342e4913f0d72309427f8513249224e432a861308321e1c435970514d62ca45d5829717e51e1e8b387e90a4e13945788127186d1d7641288270eba21b4b828a6b17da2eac09381d10345190695897bd0c5e0b1ca0a829d0c8206b49ec807f01f6178485390b32082403c8488edd1e3642c423e865b04d247ba3becffb214e157c8584641858e114a264c37b06fe053ca04836e88a72cdc820437b814a0b941bf91f7225a053c8c5912f267228cc34186b509f1047e05380a52d920dfc172924524da44b411d8331040647dc95986a324fa4db48ab84cf09aa135c0be818f0066085c10d8267023e0dec1bb878b14b2) (ReplayFast.packedGroup 6 0x288612d97f0942b0d8c8da93bf144928162bf91f493f3189495149d98ca227e24cccf0d0a45241634c86192f8923367a18ea51f49209648289d9104a23343bb8a31129e01d40398041008607cc86389992b0228840ed81d11e6927fe0bf94bc93f3233490e89d9129e049c03a8073008201dc03c83631ef126ce1b291ae93573a2479d819d1e5926a606895a12b75126e4b3877712e911fe04580d725665f021b1c47f0936021c1b189ba933f0344329838905520a8c308821d2c990d8e4cf80d10712126c043951d2a3e053c72681c717e20d8c0ed499f88fe126c04389a9133e126c043801f071226ac0a789e7225627e41f349ab88fe126c4dd8086935311fc24d80870ca2276223fc3890936021c00f865108fe053c4ff89e71b2627e41f3912b135226cc510854d142926a64d58a050aa226a26c9c50f13cd353634e928c97e302940cc49ff8936021c23f80a507125474a8f80d11c9a27fc1b1819893ff11fc24d808701a20e240a794a1038d27e69df821d0d6e0cb24d5c54f0aa626aa4f3c14f09ee495c348966488ff126c0438bf11a9a0e2400f8651130227ac23f93bf043a57342e495bb01a2487412582a3126623a415789a3ae9a4cba23fc9f313d627fc00f83e913de18f42f085cb08fe10a4b26447f93e627fc01f80451b2e268c4f08551085a279c29c96c108da257431789f911d2510c23f909c9a9b2fc424d8087130234c63168d9297e30e2424d8087003e35346ce8bf101a210ccb26821d1a612fc632889ff134627cc3bb89f90c4a190c0218045094645d45f888609b3b19446cf8d9c9b2f365c4ff4d9faaf2007cb2685ff1b271a94b664d4d8936021c00f8d4d07d2364c068979b0832125424f89eb13de0ee4310869d2862172c4f94d939b26194424d80871b3b27fc4f08d978aa6268a6c9c6510936021c6a689ff0d8a007c1f48b45134627ac4f7841b077218844748d932caa2064865921d1265364e12582512d3a25726a6c389003e0874ae680d11a630b3c1514bf18d4a1ff4a2985a696471a9c16e90d6934f0ee486547c98c321b523bbc6a92f3d126e02a86510936014c1c487911405140e02980510d220cba24dc0552172014c02780510936140c1c482a3038e51dc15789a70396154c4f889e5032625841ba900c8a070154029805109fa1a441c4832e89370154029804f0ca65684a684405874201a43dc83ce87db08f420585bd0bc10f1620283c485db062c176934887af0374aaf4363a1f6053cae780d1224d0a4e54d8293152e0d8c96d817086c71a9c5418a990d4a2a843518aa7154a5f5443092070b964cbc529429395360a4c54f83631552154434a83ed0d462a9c1eb8aa487db13fc1498a9f06c62aa42a886950d461a945538a9915425d14ae78a9c86c72a941498a9f0d2a1a8c55390c9152e129c31c955b14a50a4e54d8683210102fe310946c80c3152cb25854480af015c8458479210d015e241847d2105005e6f3801700ae367406a8e09002d017e2b793d880af005c281806100ae00fc7284057802e140c14980bf00be018c06a86030c161a342c4858b27b215642b6911509320fb402b814085272fcc1d9860b0bf611949ac8e5f01ba36fa05fc49b00c2005c281803f1ca202fa030c01700c24fda05fd3cf1b72037471340578e9e1d4c3e287cb0a122fcc72980571cb9018606a95450a05015eab68e66802f140c1b18b2306c634c46f4810717e20d8c6f48503007e03542c3858d0f9236dc06d80911bee570c7168df300ae005c02a9133080e3954a5c40578b1a1f242c48293037d005e5f983631bf60e84702805700c200f46fa8e4f03be005c38587b90eee4fb405f82069a630d8c2818d4d1a6237f26a6c36301ba03a46db8e111bed34c6ace8e0097e30d8c281802729ba3802591cdfd01ba54146db47c9807e16342c5926c8a0736cc070850317e2365ca5c91330f92388c6ef80e117e60e8406b8db906c637dc301868d0d1e1a046988de51bd6041c0da8e0b164638ba698c0e101ae36e41b18df717e60ecc6e58d31159a067c0d68dea8f93126c2818db301ae0d8c06a87c9052a4f646db47c99b2e38b45f894b9226636cc06b836300be018c0308bf31a9a364c6fa8e4f1bf60e841e9954b0f92004ca7c4d939c3a37026a6cdb301ae0d8c3478ddb1b6a06d41974bf18a06035492983631c0d140e6d983630a062fc42b8856b1c01140e34684f71b660d8c6c98d971a9a140c6ff856f1cc935365f983b30c1617ec236856f1c0d140e2ac80e101ae0d8c02f806317e6161c2c48d9d1b6e37dc6fd8e2d052a0e8472783d3198a35343e083b90fe6140a6cec56f1cd9365e6d98bf181c2035c071836317e1364e6d980e101ae038c1b1913317e337f46de93bd1c4d2c8e38296c5270a07c21b1c06317e6037c06c8da31bc636ac6c98e2d052a36c46cf8e131b520e842d783631b2e2c8c6cc810707a64f9ca5d4b2397e6384c6d483a11bca3654aa794da86c7037c6f18da31b5638b46d880d91b260a546cf8e131b5216bc5f8804f16460d8a5f8cbf30b0e16240218a250b2236721b1cfc3008248a46f180df1b4603646c982951b3e36ac7168db11c2636a42d78bf3174a36742c881bd0c06183434785870b12369c1b18171019a1c1497c8bf09f87037c6f18d991b4603646c982951b3e36ac7168db11c26)) (q (ReplayFast.packedGroup 6 0xb2634f931684a7487401a8824814b491c89496ca80af015c7838f0b08ee3c1203ac6c70bed01062e489d8806b094c02080a5056e18c40398077059a00d40218045243a01d44d688d70c2e5f84bfd407584a6010412a8343014a0adc16487770c8a1874a7d94290efe20e420c95e92d9e10f424f807509ce262a03ac03f008a18bc2344041a43a010412980a5056e0ddc318807300ee0b341648035008a26b446d80752b02239449e88de80eb01d4b004041814a094c15b863100e601dc166902304a6029415b863100e601dc16682c90eee00d4020803f10d2169424d87a3116921a612980a5056e18c40398077059a010401f8927110e1e8e7ac8ebb0f16067c1a98fac8b4b029412982b70c6201cc03b82cd00860114bf09224814b18c40398077059a0b243bb82530086011451580a512de26cc4a388ff244a11b681597e0814b0b243bb8a2b0d46094c322921d128e1a7ca7e82d30f4a1e8c8e285a5240e1fac3cb88730cea230c4e8893b26aa0bdc19880a521ca2644236958114221bec50f48178c2e0ddc32291b3229645e2164c2c90c6201cc0218077102e0b348014817806a291c15b8252859300d45238253056e00d490e894d0592240a21fc19f1f590b2601a8a4704a61914362863100e600fc0228077049a18740f982c9145e40c475d8e310d4a205c44e883b132a10fc417481780860114b6685a70c2a579a2d2c2d32711139e129824d0c8a24ac4a9926f06f21bdc3bf42c58a5a066203ac87b00ea01cc020803f11e2076c0e892332621094e90e8631121200d4490807500e601dc03c88d31102244c318877711f6246a052c5c90b221afc27f84e6806b18c44f58637014a205c1628913243a242431888d321e221843fe8785240e21d40398077059218643698041007e00d402182bd289e556c48a85c904a6093c485891b03e6432c4348ea91e8e0ed4a9981212d650b162d282e513d6029440b82c52fda0cc4bb4886506ee0adc91742c58b4a029440b89eb0c6e0b14159914f0b9223a4ac38d931217010c022967691d324cc2d242c58b4a18c416288e88b4b029440b89eb0c32169448591b711b524beac29768921718c446985a593d6186431b86310b4a242c1288fa10f3d24563188043008a197c93785c92cee246a2d2c0a5102e27ac30c86370086011482c82b3243a249c36b958710c2259c3fe862d2bce169240bc6950d321a5c44e89c8814b24541bb89550c6202941628980814b4874052886b0e2a45d4b2b892e814b24544aa89eb0c3218dc362914522f219a433980a5137627bc40b895713c1205eb4e8609102e23a24abd17510c21074891880b02fa5f92052c0a512a92456318891512ab18c44aa890d121648744848fa10c62244c8ba88592176282a4aac9eb0c32289451b837713d6255c8ba88610ffa1a6430c86d502e2257415b9553234217249988954946f27ac30c8953144b0de451b49eb944a27ac4724a3784aa603a512c62713d618c44898645049a0ddc3cf8957014a26ea50bc6990aa65f12505d41b11a5245616289149267029449949f38d5e5c124f5c631123e4c8c42c90bb13e648744a389eb058a25ba4f5c3791069276635285a693ab28ac6988990938713c428d49ad92061ddc47a4631a43a18c244ec043008a18b42d4463180ee01d4039807906c618c446b889d008221ec4bdc1271ef1250e8eb91989277251c09388c2911318dc32f46318c6201d4039807700f222240f983630086404247dc04100860a5a444c63100ea01cc01f804300ee01e447d894d059e251c15e89431256560449d888903b607441334943913a011449ec3b9206123ee3188947113a1a7494e88610ffa276431b9441289e5a344a14631913a276402180450c6224f43bb86a50b4e25344a385c911ae1a6431b944e8c6318c447a889d0d42276403a80730086011403b80790eee1a942d385a90bae185447d890317361abc4e1463193b2010c022863113aa20e486689ad0eee1a942d385d7147e1abc4bd49ad93b2275441d90ed0e3a365c8b38631113a28bc4d68a37131526b631789ac93ab18c403a807300ee01e44ea8a2f18b2262c23695811416285c4f58d9312cd26b603a807900ee01cc2368a0b113a560450b89d90a9e1344365803f00865b2c29089ad0832194c30982cf189127ae4ec854f113a1344350837505a65fdc33f96cb13d61abc4d691951449316631889d5113a28de45a8041007e049c0558e90942b40c42208eba93ab276402180450eee1a942d38a470b922732318c043008a43c443088290ffa275435285a90c5a18c24ead0f110b2433443087fd13b201d4039807700f228ac4e685c9142918c630085f90da627640398043008a01dc16786310d4a169c2eb85c9139a316451b8371245620da4e6c63722bd270e1b192d6937f18a48d844e98d3a13a24bdc07700ea01cc03c836313b21bd431b8a4692d34efc10e86b707120c9a44ec89d243a01dc03a807300f20d8c4ec892f13aa2394878886110b2481c86691b5139a55e49df8969139122764728d9d243a24bc0f989bf12f600fc021889d01563aaa4dfc9d911ca26fc31b89d0937f11b44dd80a712ae56044e189bf243a24bc4ec98110df536763bb89c89b2f0074022860104b65aa44b3446d8c5e00fc022842d0a7a11b26c9c0a513d52fc605581271d1d) (ReplayFast.packedGroup 6 0x34c600c958a85c70064171419580320652685c0192a25328600c92e4993f00646854c638032524262cc019281d310e00c930e980f00649ba4bb580324ce25cdc01924f52cde00c9278949b00648b04a4980324922523c01923f928fe00c91e8905700644154a378032471a518c01922f528be00c9162945700648ac484d80322132510c01921c100ce00c8032810f00640434a1f87e2101250acecb04d2401a508c35306d5027600c809c9417485c29149ff875e13741d6849293df075c92649eb8bd217bcbeb86d68967055c09e40c58116035c39787390fc202c406282b3096527861bb95c493b7189460349238c76248a481c04d120523ee1ff88fa93b31b1c96a49d581be2cda4e8c69f13fd2726026933a93771884b5249b38ab25faa4d7c5e9193d26b634c97c4923f185c48f49a38d121a2a4cac6d125d50f5e02383d6932310549b7498b8c0e5fd24c0c58d30311ea632287a892eb10a4a5b496f8d3a5a02248c6530921259e31097b292bb1884a1749158d4224524abc69925dd2556310960e9213054c484495387e2386a4a7c37d144125361119560928f0364a78493d89aa5d9a49dc53f235524ce31b9116925b035cbe0492b8d4e4b9a185c6a70615249e3649624861b1a9c18649238c3a402a490c2592bed247e31a91b2923752c4879491585a64d52489c69f2979243e36396908d5b1874a1b46578d8e195a2d1c6ad0b451efe01e87be921b014ca75490baa0e157c8f94909820604a22cec6a70b39240e073948c91ff11043a3489d82a6040c44e94cc91f7156c01f48f59fca0e3c82448f18e2a43b416993050bd20d12474d32d26ae0d94a90932691cb0d9487148df81563a8a46dd1cd28ea571c95f91cb080e102423395750ae9235e621943321c90c3e353830e91a7024406c87410e861cd43aa876926f2061c2a681d4918700645da48b5806e51fa44ec73b0f8a030c00883ce910f0fe401e80e702c21c7a1e1c03701ae1c4a1cfc43b073e0f0a440c69326da0b741b5487b80321ae492c824925c521d6196931d065121a600c90b71a152096068865324291e8ea3a93588e8f037c9604701807200dc742468b82e64f1a318c3390d4e0b947f8830e84db187412682b304d917de69681f30d3e188c16982510bee4cbcba58819104642ec3c4834b04e6067c56d45f79a5a07cc31185c90bee18c43cc87852ba634ca318c2d31a5a1a7ca2282f28bef34b43118d3513b64c1412882d303e61a7c311886110be216490387850f2e42ec865826d25a209cc6bc82f706960ff4118819f02ba1d1a2d2c69f04a2268c913838d1c1d140600c868b238e467a275c0190a1e1fa404e814f2de2279a273cf6903423b2a271c02b005e0662236c46d1fd20e347eb446d8726412a13fc0190d223f6cbb3803284f300ec9a842538956128c6314079a082582476e407789d619b427140738bce1b6a02bc019010e140412386ba808b006407e8d0b0a021aea021c0a72d3a137201fc15f0a1247fca6d40358d324814afa401d8f0a218436d4019a43a094c31884e7006a006400e85c9007e24844ca890b145e240c294944d12e900fe00e85c90032010c022803f00ae27644c54057803200fc4c88631121a0adc00e807300ee0b342d2403f803a1724318807300ee0b340218045121600fc47f88d311ea0adcbf0403f803a1724485863100e601dc1668043008a00fc236891a807f00742e4890b09ce015c31d869b006a00fc02293c32ab62164ac3849f21764fe4a7e918512cd015e00e85c9121618c40398077059a139c1298043145640ac1b79000803b0064273801d00ae23fc91289d480af007400c84e704a6007c4ca8903244a34c4517401f99424f0a00ec6310bee139c1298921123e243c34d8639289e234a00cc63100e600fc0228077003a00641668a14803317dc00c89af0c620adc487401d8bee00644d78631121e0adc039863100ee0b342fb807300f210ec263903880330064318891f0c72139c12989210d36128caad88d2803309e413f8371003a01cc03c85f70876131c01a80190c62034c01f801f008a1c041f3805708823a0423b8e7e803b0dc401a85f70c62007400f807700f211f423c82830e02087c1f3901a84ff1e8c13c8253148e189401a84e7007e01148e1896f04fe11f41c38ecd088241e213fc01900e618c42fb80d304fe0e1c01a427f807e011478084411cf909e612987a3148e1894273869b0d86191c03980790bee10ec2638035003218c4069807704fe36ec942886110b25a4cbae82cd12de3bd41c082791e0509fe3d18253148e1894273869b0d8601cc03c85f70876131c412827f050221a4b9f88590dad21a6318807300ee0b34712482584a6291c312807300f217dc21d84c7006a139c8e1896f070e41f23d1c07300f217dc21d84c7094618c40398077059a1dde15b90388bef432401ac0351492094c52686311246139c9e188610ffa554c2e4807300ee0b3402180450bee276451845f7806a18c44918253149a4f0c43087fd2aa60adc2d2c043008a5f82273c035129e4324496801900e618c4069894712120adc03b82cd006a253c00f80791df21924821848307ce40da129c63100e601dc166863109ce40ac129902289cf23fc129863111a60adc8114253a43a094a24dc1a103363a52129c367289a094a21ec63b2c69))) (q (q (ReplayFast.packedGroup 6 0xdfc0be834d190909ae325935f0b82156402d96890a3a09ac24e8495149a0ebc21484150296564c0e0426b80b6192c34485c10b8e080c2e480bd04d627fc24981190c2210a48ab8ccb190a09546ae84ab031109ae06580bd0b82192c2e382030b92156402d849f091201dc1258d5d03130adc31d8289228e199203bc49f03e2184c9f7862f0c5a357c6a98d5d17061a5c31d955a80b7192cb44807680b315342a7805900b6192cb44805d17ce01de8bb83e3029e086cbe38b9b09f901763259689277e42e410e919507be0e244cf80d1092221a424c405b8a9a153c2ac91f9136e2f3c1c4814f21720874326933707c2369c066974080b32fec6ac8a43013a343201dc629015605fcbd7834a803b112c12a86c30c3218ec15b86db10c22164432878f0ffa202c85d87b52afa0a1cb6796072cc20e641ca80dd08ea08a4b3a4007817a0e54142833104060cac0de8326800b1b1cbd54001888a00040028ddf139d001630c80370076001415e801d04d500164718699000a37a2001c375228621ac87687150db219bc42a4001888a0d84000889b11521a640018895219210cc46586af0c7a4c8c430885f10b220a43f590cd2cf25c148a1850510fe0dc4445825b22f9000e34c8ddb0006223a002c6192585000eae388a2800311141b08001137a273c01b803d0072186436d886110c61f4c3b181a702fa51d44bc8449083243544dc40018ab2001c001800100b2017401b803d00721a643ad932310c2217c42c88630fa620a43f590bb0ec659e403b81a70cea19f427f85090ff61fcc3ba87ab0f821d540c4861f0b6a186400283cf0c7e378c4c240058c6a001402d85b10b6e172436083310baa081231fc00700ba0f341e794511bc625fa2eac3731f5116d6002805d00b617542da863f0bd20d141b982048c7f001402d875f040a0dccbb545b5800e01742d985b50c7e0f3a3afc00500b617bc12a8bd68eb700dc01c875b034e05f4a3a86992646217c3f59679099e00f401c807709fe44544ef475b8eca2194991450790c2206a222c361088a141a38bc037007a107430d97a31bd1111622287172b0200dc01d875b0bfe18ac46e88f312ba23b429d90fd11cd1d6eac086a32f7a1b9c29d88dd10f223b43ad88d906ca235435088f90c3623f23adc037007205fc3ad875f034d1c5e47184458e2e1e4c4e7803700760af413587830fca11144e347938e2e5604958853b12011c5e4409581006e00ec01e8717131e0af413587930f0626143f2853b11724ac44c44793ab0200dc01d803d04d61e0c3f287eb117226243158de9111e1a843ad89292642254238bc037007600f4314871712ba4d1c3e887d70fd61e246f486a10f2609ac13982bd04a225b41b289448f2700dc01d8d6b14520af413547178d4600ec3c98d6b0dd214ec503871711511e4e01b803b123a1e4c989871710461e2413582bd11811e4e3c992b12b0200dc5148965057a0d9445997b51db91e4e01d803d007214ec45489630f260d943f58797126e1a84b8f82f6923b0d0c488d32d06cd240601b803b007a00e44bc889b137a18a49a387cd0fae43343b28789035209acb638391122245e432889d69103143c4dc84ff007600f401c88810d3a188c2cc88210fde01da440d581110213fc01d803d0072262403b88b30fd61e4a440c4ff2b0200dc01d803d00724ac429d80770fda1f4c3c2826b057a00dc01e898f141e18a49a345078a0e143c4fb450786c2141c44089d2918f034424a44458c2e1112440c881145a1a7401d803d1202188c2cc87e5107a5104522488193ee4324525863d0d5e160444096ad0b922914480915f107253ec48e48818d4a432452586c512961a8444095c7142613446f487e70e520b4c48e4881918e00dc01c89931102284cb1d817f123b029c4b94881807a2fcc01c86cf28a2134cb37953711023d7a47cc037007a4d1c95c8de891731a7429a45079172141c4fb48b993ee053c2cb840b2b551d860eb81d9010d165e0a79256888b00ec01e85cb0b2d0d8601d891d147a0d8450688b9088a286c29d9581131a4ac451188f90e2e272a222c9ed06c2283448e8a3d088a5d644c64445888a1d844a04445806e00f43e98445095628d24a0c8b9006e00e40e881a886c30d8445c48778cfa0d2a3afc75f09a21facb3c4361923a28f401b803b0072372c4e5875b02e221dc350875f0f0625040d3836505be05f41b08a3504961ab447c48779b961d6c0b8891d147a272c34e8a230cde19ac33486950d9621dc01e8bf313b225044f6836505be310c4958311276a13540fa818f00651d6e337866d006e00e40bf81a7296a1d6a6e5c0370072372c0d3875f0fd6272c6f4c4d12cf1379617b923f04e5372e0bf8171014e27b248ec8f90c4e22e401b803b1b961b5c430878504e6093448e825102e2218c3b1803922ba069a6edc6250dae21843e98de28c3f187c92092031bb5378e01b803d2c41377e34c84d12cf21facb424ddb807600f434b85989b971a644e54019803243a2320c0190c81370600c8e3e9b7f00647104c25803230926dec0192d7136ee00c955c9b7300648524a79803229e26dbc0192e7536d600c95dc9b630064bcc4dab803251ca6d4c01928e1369e00c93969b4700648614d9f80325d5a6cec0192c79365e00c96c29b270064b644d79803257fa69ac01923c5) (ReplayFast.packedGroup 6 0x21a45a1878717320dd443486d3218922e6a048167111522cebb78f5c91530d6c0fd488ba7823fc43eb485b8f0e2e6442d917911162e1c5c985510b6a2d8a2dbc41d0c3612ac2db852483d707ac309478b858e1e2a3c3c38b0f0d225635383390d751e1e3288b250f0e1944592837310f10d2612a83790691222ebe58b9491035c6c1b344878ffa1f6c2539797057e121c24283f71db1216e272837510b521e65a18869814e2dea42dc0a71685215621b8dbc906b159c42d86da8f0f09dc5ca82c70f0d20be25584a716aa5d4c5b14815855e250a3f3c3110d4e020412083051fd90986268837502fe04d45c682612b022d52130c17f06ea2dec47b96172cba201c59282610aa602745b147d785ba0ce418745a585a61692333c61b0956199a3e8c4d1083a0ee49898c910f5620842ad87d508851eae1dc928b26251e4e12694108ef718dc12882bd06ea53ec140938d10724fa23bbc08325e51d7e1218249061d1d6e31491408dfb59341c486111462085cadd46f98c7a000a378c44902e11a561698a048893087422446718c7a18dc5fb466f860207e2332c1590a1247fc9cf463f81c6550a2dbc567033a5a0a2dac4d32d4d16c612897810f4a0d22248c2bd05622f0a138c5870d4a1a4a003c5b70d5e0b9436880a71b260dfc92289f1000e355c351936d15c62df46508d3b04e24d9c8c58be106ca1914158849121f2346431f8127198a3d4cac0911d1a8a074479e42718d5e029c0038d5715c60dfc4f88d930d464db46508d3b16fa16dc33a817d026a3514ac088e9198a12440558d19024e58ea09ac25f0a9e4b32003c6af014e0dfc2db82e50cd22df494e886110ca1e3c3da813526ce2f8440a82b10396001c0e241358cd2029c3578b7d253a21843c785b7026a0dfc369867502fa064c69d836f0b6a153c2a9812f27821bc46a28cf5198a080cb06921117c104d6053837f05ca49141ae912f21c60d6c0c58be116fa16c4571881504e204d40d08f5c8c7f093420e96c70c521e24338461f84be153cb8745b78d5e029c1bb85b726ce2f822dbc6af0b6e029c571837105ca47dc3518d9326da328469d86f30cee19d41bb8be121c6187c1b284908c3f05f4291880310121e5c3b28d190bab602c09396708b6f1bcc17286af014e355c1bb8be126ce5c240be8d3b0b6b19a433a8a0a8b63096c30086a728124f040b391730c6113962a7825f0df2466440393348923029c616448991ae4b3c95640c1900a20248e28926801f08949ee873901820034007877a88eb05cca9a444b81ae47cc49644498c96171c1ef80d107120ab412e82591b4e00cc0a5966484bf153c438825f23310f8e2eb83618d4a1aea12fc36104be0e2483f43618ab2153c43883612f961bbc6bd86430c8a0f8a222c407091a56321a6c17f04c1097e2a7887104be0d321d7c17f10390d362ac83612f961bbc6bd9193233233acbef91951a35098643887a7068e19f41a6425f90e2097c2a797cb0ab20d843778d7b09a2464c8cc85ed0c8a148413097f7075d0f8e5e5805b17c5097e222854f10e21e9c9bd91990c8a18cc238854f2f960d842ac851d0dde35ec2c49689075e1b442a183e30a8a10a4371825f0c2511162a788712f961e9c222937b264911162ac854f06c25f2c3778d7b07c6464c981919887c7153cbe585590a3a1934b44858904b61b448c985450dc21b8c1b286132af2150c2178a37085643d434989211362135c67b43af976e31a48ca8c8084c3191487183ae84bf097c13086d117c61a8c5cd9100875f029c5f143618c7a60021a6c999069219dc37e42878fce1e543508127122a508c272428184a218dc15e972b2bd107d6b2c9630825f1074a2e9284823f095431d82b70c3250743d288612f2219bcbb44059a796016200ec373003901de0fa917280b3016403b854f1ab23634053817106e609542ac82b7161a5dec0bf962f073103e611b967c80ef016403b854f0a9a15648fc8d11056e029c635837301f21ec41cc81d1159503e687696610a9a153c0bf8aca80ef01642a7854d023e09dc02d8d5d1996186c255841d0c761b1c15b96cf107201dc12682c71c6220b203bc55904ee016c6658d5d09560adc03b83d90c9603e41a6812e81f3332c6ae84ab0c365b3c41d87cf2d0610742ac86c701aa032c14093e301f23c547fa952b0116074495942818196357430d84ab2d9e20ec15b863b1c623be44178255050232141bf9024825f13341669038823f01642a7827700b601dc1ef83d90c965a244ba834d010e0b3419e8b830a9e09340a38d5d056e18ec0f885590a3a0d8469c83af18660b74883812f06560dc40f78203050e047c35643af9aba187417783af0b860cb42e4837f2ff632121d7c62d0b7a51f4ada43618a9e051c15b81f10a3a163c1b085c31fe204bc82d8c32825f051c16e830b061e441c097837f06da1374b8d43618b9216f4912832b05ba30ca1a6c2150513176c2e1426ba21654aa0c4c399242620d203bc5c10c96171c10185c900b63574135842912ea127424980bd093e062403b82550da2321203bc49f0b92156403b824b031109ae02d8d1f0ab2016c6ae8ccb095609ac2e0864b0b8e08f49af96890512032c9f7834d0bb2021a1a6cd5d04ee4d2c3bb42899996357411e8277093a12543078a31082a052caa384cd0d2a03ec49c81c106e2)) (q (ReplayFast.packedGroup 6 0x3fbc7538fd51f4e28ac5924b378d021a3c3468b36971b03945c64e8b833e3b2a743c1a11d393a167ce8f890cb63e5a2d7d0150b5e40da6ffd039203a41447cb8f1501b637fa740c5411ca539fea9386ba9cfb1a8c3744e7b81ea015a73cc241258d399e75d8ee10cb63b5a72ecf591ef6196c7b94e558d4e0c0c35d4e53a14e410432d90b29ca339b43454e4d8826133271fc2b72af938ee2c4858712e22e9a717c0ef00ad386e1b7836d2cfe24ac16f85891c35389e7ac865b1ef538965c990389c473d141c98f5a9b3329246d386bb12a20caa466cd99119938867fa8f7303363ee270ecf771ff6066c7de4e1b974e1d7c2f04e1391ba38240cd8f729c23176c043435f86be0db2707cf5903363eb2704d0dd1fa938162de832a9bfb3f2c6fe8f509237119c9f98429081e246c1d284929bff055c0074dfd83423aba22fd49708bd37eea4b84649bef119c015842f25e1028621780a09b2b0b7cbd8429f92a20a7c07f449b9b2a126c0ce8e869beb066c0d08e9888cb17ec30584649be70d4c1b6411b8d1e1a3408d4deb834223ca6e2c52b0a89366e1f984012069366674d8f31033a3a3a6cac49b1e552ea65d48d9b1b8a36540cd8d9892ff091c4bf4d01a76a0d4cacb4cd5a8b63404a2d84a319a93436ab880b697ef2fdc68648f391e623dc2538aaa87d710241f54de9833e3a8a6f1cb430e81104631b8410962b0af415b8b148f6f0fdc3db4189856e06226edd6d30cc534e639795668c1b00e401e80371d150c560fc93af1a710aa618a86930c1a0aa25fdcbfb1bb534366868f2102ae3ce26efc04b00923dfa5fdc0e517f5376e5fd80e901c23a8a154c2a922e128ae11882251f89046e08d8a2a9b97041c7054dc1892a10c41f44db185220b1a5fbc15b17ed36366c6902f07e240d26c6c3fd07ee409a6acc0d5099a2fea69cc58d0d2534660298239010d34360ae815b02a63e02629c0e7207125fe027897e91ff3eb475d88ff2061312e02980869887310c85583f72131310e20083f32145309e77c87271d752fee5fd80df01ce3ada5fdce9f01c63f425e0cbc11dd6035c74f4bf782c205547914bd7809e03ac0434bc3847e09141874bc181be036473d4bbb86563fc42eb81f696430af415b8b20973317f4307846a96370af415b8b1a972f0adc58c4b958c9a5a225c9d05107263fd25c3c15b170d23e65dd88f9178109a61348260971b036c0708e78970f057c0a98f8296f705540b18f2696df0134a454b638d4a443248ec91d18652d56024803927412d0e3a494da96631b3c3658544964b0fe48fd4b1d8bf6182c2344a6188f254249fe8952949b038c38987230e6a1cbca9584a1015d292e80b8225203d29161d08e0a9487134409a49ab806251ea13ece971355003e13e800e947b1aec19588bb03c616a251bc19d03363a4251ac483113928b63d0925294530fcc23b889c944758b434947b789061eda50dd0a71dba11048484a139df211e481b4a0fa14211f423b8f1083db07b45cd4a0d845a08c48014a0b937243542a1443f887e3aea503c54f15b91b0e36482550c76444cb67466d8c4e093436184210c8e281c405880510c244d4336929c940f19e43359458940b1034266448784a2189cc01834485830b0424349ff857a2c724cacdc1132927de30d87fd0fa6110cbc9865c93e31a849a249ed8d4e16249d849d78aee15cc4e9c17501f6230a280c68f0a010bfe35382fe8c83013c32047b781ae22721e8c3a10f6e1ef49e983d083cb07940fc49d1820e19961ff8664939f08d401c815d2789272e23093a2938f040ca5d49b982ee146a0c4c373031110e621b84391b4d079e2c385a92d5200b40f3937c936f24a42bc49b19aa6431c665499f83e649bc9119312892f194c24b49998a7614ca4c9c5fb0dc9263e377898d96f22e0c2a78b7693135f1c01948ed895623b24c2d5e31b6125fe077808692f35fbc0cc49738b3e50b24b6cedb1f76067c7ba4965a8ee07240e180ed010d258e2e49420924f14ec2bb465981561874128841d2c8605fc40288090fa61e148e284472c461964493495180a608f4043494b9ef2066c7fe494585a613440bf94b5050d0f161e2972307950d360bf94e1069916de3e991670e3216da4a1c1271e59250635189398dd224de8f38542925312f425d8086924317fc2fc804f00aa127248ecc2b0a9e30a2480c69d0d42310247ec553157922ce4598fd891f32fb42518bc891ef12ac2508ac691e72bec55984a3158123b62518b6091cf3b247b381a11fc5207e8308f6709be41b2164c2c9103e432a129c2532666324a129c25318a6129c62548e38aa242a246ecfad1f72196c7e045f7984e2dd42fb8c7691b35f4443b48d59fde3a9ca978eec91835bc435c48b98c0217e477148798bae5ea243bd1f9223626cc6b1486984a218a403a485b824e2742417d0ed22ce05fc9b285230bea21da3c3c5e70cda1482130c879117221a41b8878717322dbc3518b9511822e34530826103a22e1c5bd882f2eb2216c5aa886f10e221cc30d87fd0e321ed4bc38569072e1724b0548c1917256043c38b9916de0d0c4348a6104c22e1c29d88470a660d9c0d79415265a3b7428c909a91732dbc5cb88690f0e2e641c48867164921a64348b4314c21e1c5cc88c1172e1b2c351837516de22e45988367024e38ecb378f5c9183) (q (ReplayFast.packedGroup 6 0x12bc78a4a379caa4daa395ca3702323a0c74c843b0e563a747998fac9d3b24b478d472b9efa3b643954e998a8643dc2614e839d263aec74e8155020e52ec3a7873b057e0adc7488ee116aa251c1fb8e831d323b5278dc10729761d2c8f687470876393426180f108e23c6a799c155057e0adc15e8fc11e662d5423f83f71dd23a647db492d820e52ec3a591ed057a538a395c7470e561cd439780371f3a3e2411993c5056e3e544968ee71d3312347ba43b7a7e2310c1db843b2a6e246a712ce0911ba3a647428155020e04f43a591ed1c4a538a74cce8502aa0b14083813d09563a627aad4db23c2550a79fc10729753cbe90084949e5b171432a4f1ba7063be2194cda706513bde06c81d49217039c4854c25836a3092598c56d16610b1606f9488813f027c162477b8c361dea46dc53911b50f0e02383c293ab06844ea4e8186ee504a729c15327f52dee0ad8b7a8cdf0904337493d886224f2728c63b283901162098044916b037c45a475d8d8e1d7266ccd050946336218bc3172f71389615e90389bf741548214dad833a36b26fac8f31c492e6604382e30ebd025e04b80b493273fcca7f8fee8233046435b89931ca604640bc80f11c9a1904948833f06dd264e08c899325ba2e624c9c99302322e6635b8e52932704645cc8993029e37cc0e34b998d6a1b2c2fe86e5252217e42ff84c3093a13b4a939200932707144c98e6f1cda0704bdc82fb069e0daa4c9c1c50d9617f418997b9038123560a78f98823304649e496ec919b05cc8ec4119823239bc72845fd8d02264a1afc6cb0d1509ae302860f093907b636d86992e7104660f6826b0196013c46a85fd023244642898515010e3ae40ed84ff119a394c2e4877d15a22bac5598af709a23532135c8d503da11c424a84f104d507b646a81191bea3a0446a81192dda144c6fb8b991bf64fcc233851503b60d7c1b7806b036607b275cc6a50bbe1aea740c11911aa3cc42338df5a14e37d447948d591aa4b7422948d58232235474081b5019606f4726843b1f323ef47fd8f771dba271c74cd1e10e8d3a0608c88d525ba11c44668b8d1f7a3fec78d8f3f2081235646a96ec9c4f03b49294dff82a62d526dfd4951b86135427e4dbda5b254dc27e48d58826220607d84ca8753103cab541e9891a540427e83510d2207a21b4c34f1101046608c81ad0376114a153d6e11ea242c20f6c3a9061e1a449ca82e28233046487e85ff2bb25cb4269981b2f7a36f41b54119adda06bc7aa81192dda06ac238952104d5063e368818f06ae0d546df81ed280109ae76e8f771e363e6413594da823314542898f7f023201440d58111248613c41538117012a3e840cc8e270d663bda153d52101fe021c1b48f312dc2235450d82a686d35b847fd82a70876286c74085df28550a9e5078f3d1f0d046608c81af1e5d04660e38353054e045c04a836d033204647d042a79efe03fc28a85132a420da48d197bd1d323cc44a885f90c02286c6ff82a711f23ae21b4d6e106d23fec79690a71e3642c476e9537143654b21b4c1c706a6119c7d183690d753e8e34190d109f93e8636591a32f7a17eca004f87a072284c6134f83a0864f946134eb9adc23ae27bfc14f1efd2c962368b2520493dfe7bf84c3252221b407d952106d20d4c0e3436986d22eec0e34f819f124e647ac4bbb87120b745dd87d69eff130c94886bb0d4e0dba7bac0f110d93d9e24a922d1ebb182c30184989eab045c89c4ef78da20d546df86929d733ae47c38ef71eaa3d74ab34f65a9b61d2c3a791ed0e765bcc159892c9ebf053c0e34f519ea23d7c565854f157d3d7e2a6855115e93d769bb872e9ea32bfc560855315d523e615b88f89e8f3f5477680db001d3a6e2368fd49237425474d90308bfb58a49ea85fd12353d0e1fb8a349e7f02449bc8737057a0e4c8f680ad1d793cf6a4183930e4e3af26cdcd9b0edd3cee9d196e09e7340e423b90369e6b42a485a90429e3b3c743938ede9e634ac42078e992da93cb679690a69e5f41fc829838d20813cb67bb8f1b213e41047cc90b101b628a2795d6390b2924c61c489309e5302d403e81fa91fb2ba447e8adc9e4f45148a588889913162c2c4860b0c063222791c2b7057a2c7a190c1c506420702503cae9140e2b7a789cf651fc2066c7d84edb9f763dd40cd8ff884c73b6c7dd819d1ff107a60f482629e23501c3314bc188262f02746ce8d212d3c367078fd4941f283cc0e90a09e171a141954f0781ba03a477c4f05882659b2781c0e101c640e2273c4e71fc93abe7578e089d0f448451bca371d0e3cca5e0c0f1098d0ea617f83a917813c0674981a11e5128ae5158de8925f18644974bc1a92a4e9c1b04b8d971a2f0277ac7a110d923567fa88d51ff93b8e2b584c29db3056c0aa8f289d9b0ff41fb90889d93056c0b08f5a9d1b120c7894a2b97ee49845158f449beb3ef47bb819f1db937a66f48f2f1bea3e8a6f4cde91bea06747464de99bd23cfa75bd053071e3fea757ce6703423972755c1790a353aa634094810d753a960d08eba801f3f547768f85001e3f22751cff51dae06847b94deb9ff63b748538deb1eed3a6e32d908c9d33119c31792b108d610ac1e34e978cb63c7a747c19b1f65126e24d92348b5f16bc8224e278a8a394a709ce0911ba384c0cd8e26964b3f541c7901e9457) (ReplayFast.packedGroup 6 0x3862af81d4812f038404b93590381025e00684170232038435985152892118423180970a8903860708119001a0ad435b8515082e126c0f48c530a8637a487b88f9038636f414f860d24c2377c51541e98232003415a80e10d6e51242a286cb0dc609ac0e181c11eea033c06881e884d710ec35b8bfb24c209aa070c11901c2314c2a190f7038223cc9ac831281c3046400686b3056a1adc28a84172892151437180e108c2025e36581c30382013c0758093012e0a84a69893d1b31038621d8317076e3f5475380e104d50ede1db8f891d763a747d643b7876e0e4c75e8e9d1f5d0ede1c98f8a86bf1d9c3b4874923da0d7cab38e251dcd0d7e74894db1d250c5e5fb8bfb062609ac6fd855f03aa1d9c3b4874923da0c5c7118f58862f536c7be863f1d250c4e76b8f971fea40e44968fb885771f5c1b342b58d160d7c8ef4279824636fc371846884d73d147538fa71eaa3e12115c6cf21ae0bfc9634123aebe151206dd261224103167ea8f451d4e3e147b28eec8167122cb2040138a8a064c1b6400d801a4b7408c800d0a2a004c2a1854b0d9e134c35191a30d26076c17d831300d636ac1b34013801a4f2405984f1001a389c507843b146e39747338013208a3be427890371c6e3c0c507952b0e72273c18b901e8027004c393819f03562372059c00d01664f2473340b3801a02cc6218e851c4e28dc72e8f03018a40e45099037113a3be2062cf03001a02cc6218a371cba3a140a980491c4e10ec01c801301b642ac8518479018a1c8c15a82bb2b665bca06dcf03146e39740a980390cb608cc84c8b6f0e9e536a059ce85023200347138a371cba145428980551e6a054c0248039016640e48228ef908fa3c1c20094db0e9e1cec392952b0442540c73340b382a6012421d80390026036c7b294db1cce1d3c395822b2155004e74b8f14801b14542898119001a13bc27880131c1209ac51b8e0927c210ec22a80b3171a3fac3808ea71e8a3ffc7ea8ffd1fe63fbc7768233090602c44c983d1024634e2059ce090c8208847ba84711fd61c047538f451ffe3f547f98fef132603841e880150e5e05740918fd701660904133426b9c9a130c078826b0a9609d635193a9234502c6026871f00d21dcc3dc8274802b013450f40138232004c00684f1002a393426180f104d60c5c8d1854a802b144c08c801327c228dc22a860d087600342788515002a3d6475d9037206236340ad81a101be01347c18f750c8211c41108404802b28dc22a843b09e2145400a8ee11ef6428c84a815b034201341f880b104420ad415d864108fe3c7a058c0e5147100560728455146e183421d84f11d9a08cc0588015040e0134389871f0f821dcc13a8ed303423dba13ac3a127a60f4a103cf7103423b52058c4ef02b63b246ec80b0802b08cc072843b002a4f143978393057a0e440598ebd06363b3a00ac4f109de396c00a80b18d6a4ea200ac393209d004e00684f1023228dc00985430a961b3c18b91a28027310c72e815b00723cd421d801308c2246c00a90391e72411481b80e70abe0f44b22401588763cd407280152156428c2af847725a5005662182330cb6426402684052a0a283a009cc431cba056c7338bfb1d5e005400990391e72157c6cd4015a156428c2af87de802708cc32d9099009a28e2006c119146e144c0068e091f0a4f8452284550e0201247538f451ffe3f547f7815329b608cc0709032801b0edc08c84af148a116422a8b630a264f8451b8d59001a05540248f591d76411481894db01be06841fe874f1f0209e45aa82ef200608a488f9014801b116422a8b630a2628dc072843b27c200347708f7b29b606843a591ed1ca90036072815500924f8422a860d087608cc73b8e831d223dbc1fe87210e3e1c4c3ba91ed0ee61d2409e800d002600540588275077a0acc7a585cb1fe2081c7a74e8382aa0124a6d81a10e9e558c7694a459c9a150c2a580f10d9e291273bc23301ca055402493e10876115473b8e911ede0ff451cc2bd147139de11980e502aa536c5aa874b07fa47b47698e55857a02ca6acce931f1228dc78082b7057a0e4423f8f9103763b9a1dbca371cba00e474281550092536c3a78749076e40e482280e708021c4c13c8229046a400c80a901f060251f21dbce85023228dc72e94db0e961d0c8f6874f0072055407283b71d0a01243958e77215608ac9ac85430a96291626986a310db39fc0e3422b88c2118c5b190952abe08c4115905720260c04a32472b8466196c5b7872521320ff448d84612a6d0ede0728e5d02060554733939d057e0af41db8b54895f046451b8513095e3e1470493e10e563a7c7cf8f3729b61d2c3a791ed0e761f1452280d5171a3564436845508e212347e689531f9d2916aa1843b1c9a130c078847126f23baa395cfa71d4e03843808ea71e8a3ffca6d815304661d2c3a78b5516de47b41fe8ff32a8656547f744af8a26046428a8a37095e4f8439580d501be03945c6886d099a3a4c74a8471091a11540838eb5148a3aca395c119146e144c28a84af27c21caa712c7670ed21d248f695170279314e72680f1038112be7098e5d095e039462944af9d0a536c3a7873b02aa012446e81191c4a47c473384af26b22f5c230822112362d54aaf83fd215512be25790391df2129c9bc44af82aa0afc15b8b55128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8668186af241d031605380c4853f1b6c3c386d885371a6c610429983a22b3a147c1c706a6070213fc6c50d5e21248da40c5818a0db2039c50506ea153c27297f710d6148438a807284f31504858427586e65e42117c33f010d03be1c480ee845745a436c885923360866866883e840f0dc4077c14f28110316365868b012e0d9a04fc82f06ea027a04bc14f012d02ce1ba8377176d027e43584e4812f0ce444a8bbb2811015e321862904a2506c2e991c50ce64a0a006c09700ae2fcc1d9800d174a027c593880d1639027e7308bf30766161c2c486810a2614540f591491eba38a466a4097801a015c5d28e2d17e60ecc7148e2d0b0e1624340809f0166015470f8a2680af031407786a3012e1b2c02b82070ca60ea449e80d10ca63d9c24a84990d22015421a8db8818b031400680ef0d96015c04b86e3058e194c10c854308660a44a43421988520a44b4f418f85423d6a04bc0ef0d961a2c04b800d28de015c06296091e62063a062d29101dd025e00680c5001a03bc04b85150a261b840f586cb28de08642a184d304ea21b210cc0ef0dc20034a3785150a2607ac04b86e124e6468c37186cb1ebe0c6c73f8319071207042768f2d1a01031632882c6812f025c2a18b23012e150c00685150a2603bc37081eb28de3d7c86b834f06cd025e077800d04320b1c28a85130dc249cc35b81eb0d961b8ca378f5f0536031404b8d0108a245240e085a909de0bfa10cc0ef0dc2003428a851303d651bc7af800d058e0e0c1b34097829e025c0e041eb809e38ba0c7ca1b0efa5b8455940ef81de015c006946f04563cbc06882c681df015c00680ef2c12152c0c7946f214e3b74479827902f2426a0c7c219001a4f34077854b2c12015c6f58e6f0d15003e0078cd9094e32c2077c057001a063c077925303d60a640669281045e151423397bb04f33adc83f422f885a460c1b641eb81de56dca6980d30136048c6fb418f80ae00340f5822b040e08bc3669469031d08bead193c90389063e9ea846727e62434156840f047228fc0c781c68457081c10cc38306d9081e163800c83d71514216918316460daa0f4c54508d5063e0b38545054d015e006841327c63bbc21480570d9618bc6d8800d08263bbc9f1842900ae03f40c786a30165063e037805514760b3208cc4fd0d22601c0e040c5851e0a6c30940b38a2a011202bc00d08263bbc059814f018a03449a58056818b4b740e340b3801a4b740a78df322220b1a058c6192b0a502a02bc0fd0826013c24696ef00ad027e20986810a2a006435d400d801a027c5d38a3717e600f496e80b1002e39d46f38dd71c0e08bc1fe804902aa4e82058c00d013e2e9c96e841317e600f4a4b86030c1628cc0b39403087638cc73a8e071bae3964072822f1d9a056c058409f801a105ca408bff03b652ba007c4ab19b1003608c800f02ee003420b86b30166076c59881ab276a027c2a585431b7a1b8c269819109fa435c269807d0456063c2d48d791175027e059800d001e05dc359811903b62cc49da81af25ba0ad435b81e90dc65d6489c835509c6027c97a93a7057502ce0598119018a21042a1418f85d60b841b340c5801e00340bb81db018a01f420b814f12c9031608c800f0246003405993cb0dc61b2c15a81b3031e13f426b817703b6105c96e807d130a1a440d9806b0d661adc0628451147a28ba0c7c6cb09da0da4a0040c58d224bd4b39830f06ce0e0c1a8865508bd02ce006800f02ee046420b80b303b601ac06285431416134c42a8a7906cd03160a780b3001a003c0bb86b324e610ec08c81db01da01ac9e492dd27961b2c2ed86b707c60ad420b930b04f2181c215842f031e13b45cd8a0f08de031410c8b1b01c1063e3598db881ff3dac767819f1f69038621f8f58818b3d4478e40b38246046204bcd010b7216ec0c7400f829e003a00ac0911215004e0788e4c801f025c00794150232003c04b959d001a548435984170026071c1a9801509a649cc70d4015812a151408b86cb2f7d004e007809701d61c0a007c119012e00343598417001e004c2a1854b09861b3c269818d032214b486b86e309fa36f407f40138232003404b800f002610eca9080150189004e0098f74802b0464007800d0d6e025ca908bf70d6603840598f75038e00549398df2802b0d4c7ba952104d6039422a860d08b2151427186cb1a025644103905529060afc1c98483002a4132059c455089a116435986b70a2a105c25c801312a2071c05986cf09a606340c890d701fe13f2059c3530a8a1b2c059818f89fa1a44c0340ff891607ac13f40e18876003c00686b70232025ca908bf702fa1acc07f8f75171a071c1af8dfb01c20dc41a981d5279615447a88adb155249cc86b8b1305a21a6495e40ff88761adc238801301c33cf46134013882e145425c895108b21acc02780130c82123c36597590486063cb20400f801a1adc04b95210a2a105c0708bfb17ee0a7c0dd80ff12a2003c1358e2307260a860d08ebc853f3a6c236826b9d4a3d620f4c1192a42003420b854509a6386a070c119012e548400686b70a2a105c070854309a6064c0c8981b09fa37d4bc783dd17320d9a070c43b0d6e54840708fd51e8a3a9c7c2846d1eca06ec77640e197f62fdc0f48f8920723aec8218e2501c107a65fd8bf708da06ec1af8dfb1726) (ReplayFast.packedGroup 6 0x140c650400f801e4cb4064800f1a8e352468a8c2b09de18dc14d861916f20d3c96b83af10ee1514bb092c5076601045ef82ed063e44ec09b8cc32c122fc2020d3c310c21ff43c2958704da589c6a181ef00810d3e6a38d492786217c3cb867709360bdc1a781f31a850ebe31b829b0c324b2c1b883a8863f18dc30c83af0dea44dc18f43af8c6e21dc48e898f0a8210a489d8861233a0abcb0c43a9832651dc6d540c998f60ebc1d480c9001e4cb46958d630d46251461e43af87520dd46a38453228a5f2c24d886d10ee263c32589e91a6e1124128861d075e10f45ef445386ea21bc43588730f0a43b43da845287530ea46a548419076211487687810f6a577a41fc69d017d0ea6064800f07521a8c41f8d4719861dec5bc483f8a7a10b4376836707120b74b569409248a47dc0b387d71116167c62c43a98192003c1d496e90d46351c5ef82b704aa4e4437b839510720cc435f85c9139a2de2143d76d050d20d622486fc8be70f3424b459d8d9217ca298c3671cf90d0610b8a308193003c0648531192a0e246c08d830c320dc45f791c3068114c663d8d491a8e032430c8a2507122f7a1a7c6a50bae1ae2064c0c9001e4cb41b5905d069e352c007932d06d64174b748e4b1c9214c419e90f91ed20dd4602812718e114c6007932d0d821af42e48685064e491429881390b3a48f461d45e1917617845108415092914c6298829b8d320a6a298c63709361864bb492d710c220a43fe88892f0e0abc24f97471a8a33c423b8830819314c419c833d06760dac82e90752dd24efc85c821d172a19342248a211316573495f88770192576415182ad0a961804a3c4531801e1af4353836b20ba53d4b74406180c214c23efc6a5284d1cae6c994468bab519c70045b99c0236b46f744ed9ed23a3c7f2449b8d5e351223ad25f1fa9114eaef8b78875318dc9a1431fa786469c61a42a185a61754950427986ea526c8cc42638d6e2252007d3cb001d05467018dd3034236ba06dc1c506360702007c00f00371e849ef82ce801f2b7c06d800f145a09e40a892910036105c35b851b290228b413c801b082e146c0b681c10d961e843458dfb10ee033c43680b50935006e13c862f27be1e84516826308ea006c46696dd1069098e131894b1f7d098e2dc8e1308b621b424d41518d461e842a181510dca05cc2fc85ff119a146c46c826284f34f7c3d08a2d0a8a09e470e847502e604cc00d80272ae105462a18fab10da3b6a06dd7ff02a21a8c1688adf0d9e1a2c0a8800f145a1e848848e4d01b61adc15040dba556146c0b681c126b2036a168c68d0fbd054656f800f2ffe28b40a880610d1a268c6cb854b145a0db493b827d0d6e116c150ce131a8d054670e8e6d134614c2007cadf001e548451687a10e060ea2007c00f2a421e84516870310da2152007c2a12a421e84516800f22124e8c1d4400f854254843d08a2d22124e8cb7087a12212393444e819302fa14ac007966b02a20e9c66b8bed2cc21e943c296c7171d054644e86cb1d5e105c35b94010a3605440b6966b164a06ec18f8bdf1e8e0adc135400f8f4239343658d4711ba172435b940105a23a8c592800f06e218dc428883922be13b2150cadf054239cc83a8e712162151429588ee854328b4150854520e637cc22942a183260a8419fc36d20e50a8651681930f42548447b889d03224f7cbff82a103762c940bc86b50a36190441f42a18a5628b40c9889d0d9e05f4150833f27be2102150d3df0f4228b477a8d472ae631eca058859217659841508dbb067f05e439592768543283c6748d0517920cfc85c8375054123de2a58f3a84f3151c13c838918b923be0c9872a90ab09ac7ea427984f223bc42a85b891db549c0e348dd89863abc6a3489da91e318a436c98d057a16e242ac2b717bd214685d834718f521264ba808690831e8428d8dbb2f9920fe20786cf085a55c4bdf852b24a2369a41ac8771e6a351a3efc68f18c65b123c3cdc123391df610a95108e5711ac1b5460f8c0a183c24c44ef89de345221cc53708725b12390c6830d7509a613490208e3f18649b446078d9e17fc303842d2c251c065bd8b871e81089e113823120291a5e01c80371d11079e4d581e684d33a8480282691d7d1a562818a488cab103496c40a184ba028231fcf0b0d79174e0af81288b77604c81145b9a53236022a0d0f11a9114b61fa850889df049c61544ed96a623b45c744b98bb20f6496444af9b8655e47a4448fa8fa0794add436991e60da2245c0f727450d46007835088df0874196446b8d4e4ec2233c6990d2e1a6c611445f96861d9a228ccc10ef62dda21fc6c90d2910d616e83392e9e4c62217c6190c6e5fe2202c00f1b010d069968c3c845f0d04117408381065e721f1d0ad0aba42c21e9c2330e490f4606c91f326f10ef693f8984876f0e0c6cf4099aa0a02e4adc809909310ea67bc8edf03423ff20cfcfbf1dbe067c7bc436991ee2ada1afd6f7190d0d4667084a11a210d3e64983751b010cfe31e86432df242e4681431797e60ff41f88e568627271450c83b9130d0c3e3058c6321a903160628d93018a0d9c44a868f0b0e162428986b70bc208f48f542ffa1a621442f6886b23310bae8e2940c85c3013c02a8494857f086c01941f582fe07d215dd7f724750ad6a7e8fe72d950a9e31284a11069)) (q (ReplayFast.packedGroup 6 0x177c142432f8a9222541b5813904fa118c2308b6305090ca628b82e109c631fcc0f95e3019e06ec0db8a4906510c864ba80cb2bc61814190927e841b1a9417086bf26e20f04af18a4882f70a94007800502f630040eb81d908660b840a3820d0ae64f6c29c832f265a531c1ec8a212a7e0cec11e802b006218fc0d5884c87b312540da81ad26b22cac758432f85c208342b9853903b222541b586c10d721a0c34286a5270e06bc0d581ad27460cbc24a95fd03c63d24134420d83b210cc2b68517148e20ccab78695041905ee152800f000a051c2bd8c8908ce0dac0bd807d06760f64123927687b315ec28b89ef0d761c843429387300e346493b417b8af64b84170817b148d0836b9388331b6a1a44106980682f701fc03d95e302720fa40158b2b058e02e46fe4147879605ec0a384b70a9215dc32596890682342a0bdc17b0797192cb4483410ec20ec61ec85d90b8105ee2bd81470c965a241a08a4712ea51aa0a3c64b2d1219ec25d817b0ec2051a0bdc20f0bb6544411d86c0828f19ec25e84b70976083c219864b2d1229241a087df010e0f2c0a3817b093a033c2469361109a36d433e852b0761127621986cf0c965a2424e81c107be06340c894bf1b4e19e2107c64b2d1215ac685820f1b6919ee219864b2d12521c24980cf07be0f6433e820f0ec219ea107c5db041e544233ecda3109919ee325948701965a241a08a470af50d062ed877c85133464add411187120344af981c50222071a109c21305110a165f282850682363cb338d891b221e943fe891e868309545fc92670bc50a166ba8d671ae2205c6b64005854a4324002425784aa0dcc71f422f828e075c0e141cf845e1af20e4c64b1ca1047e52386b8800b0a94007811f000a07c46528c770c324c8c43087fd039219f45dc95532d9e172424f889513de302c1b58256839331dc652805d0dba2ee4605836b056e049c8118f69269604e2002cc810c3218dc0e781710b021abc4b08c6d0d324c8c90791d510c20dc45d7882901a25834627828518f2448c002817d04960724add917d02960d02142cb452cd644cc33e425782725b9a0e7c6370c3211c4325805d0cf619a44ad895f175e5da41bb82b710c2219472880b1229e1e3c3da8257080217241ca83992a2208d40e781cd04061c4c38482848cf7017438f9705175d0be610183cd1351044627181110df9047e152800f023e0be40f8867b0cfb583433e833f8a920cfa33ec38908662d14b3584670736015425e840706d65764524905d0ade23d233dc2f9000219f46ae45278ebe25c217cc3750a4e19ec36b86af0c3228945f0411f854a192c02e82f91aba047c5f346dd8c965a243538895265a4ad42ed8519010e1d846858975019615e4a43854885f3192c36b8619023e18dc17c46d797c6219c68d45e18bba178233ecbe71402007233dc671000519e632596890b120ce433c868b02ce5ab419585bd0436262233cc36d264d1676bfb97e904f1149e1c490c48a4b19e4339867b0b3a149a277c49f219d10462e4889485f35fe458f42a5a7960a946ae8d5f190a33ec30c82f91a8205fc21083aa85f3357c6428d1f140227f46ae81f1003a119c5f38c3306d60e24169879b024e41741988f69298e23d2152c2a505f2356c641926706ea4514437886b10e61e1487687b52bbe2e0217cc2a5001e0be42088c8118be132463c441185f2104467b8d550c861abc0014411882213bc357852504564a7c68944ef9a7608ac67a42f989de320462f896102e2186463686992ed21b5442f83710f2e19f462791cd1b3a51d4348869902e21abc6048baf042e5784c0393c103de0cc417c8c028cfb1a64bb488610fa619f2277c4ef0d5e1be2292d29f19c913be6aa84110c325fe45be44678d9e0db4996868b264d0aee1ba84ee854b003c15282bb190a35040bf8cfb0842357c6ae8619075700d468f42bb875634fc8e88c8319f20aec68e43ab875634f41158cf6875718641d58c7922d6317a1d5c619144a0eac31b861907120874abc93c108ce1b5c43087fd2382092c87743ab8c322f1c8b58bdc854b0a946ae8d1f19f6280c50089fd190a357c00e852517ce332cabc91551aa50a961d58d5b1a3a320c4fd8cf906ea0a942928cc8854b190c30d971d04960954bee8be50b92175c1c482a51aa20abcb0843ab8dba346c34c8cf70c8632041ba800310ce19dc5f192bd277e42e4ae6817d0bb2472c1d5853690a3092c8e046dd8dba25842928c6d264621843e9869918be313c251915522a2276c63e9579163d1b7631b8619144a0dd4bfc879f09de092c334976910c21ff48e08b1e8cfb454459f4541a1760dccb5b975c8a4b473429c947511b63674348821b0b8a601c35b89d689df1c7c8a2411f86e6047a007d3cb001d126e90b817f0936179c292449b8dae21648cd817f0a4a148c2fa867d0db9003e0078ade88a759bc7ac443d824e21dc7bc400f801e352a1dfc2c71c62248a1d7caa3283245421a7c69b13f107fe101837f278103261bf83a8801f032400781ff06ca5794163970d17be0ddcb00429b86ca50f20ffc00f0192351c615804116f213bc35182bd06fe0b946c99447248a04e41a7829b04b60bb40218031077e07fca1d8d4285372de46a382bd17be0b1c14d434f8a8644b4b1f431f8852265214dc3771ea501061bf8d93288e) (ReplayFast.packedGroup 6 0x1741a38288841f320459f82bd077e2eba088c20f1692316c0558c8d0d8e316c20e829d0ca6026463b811125625ef464d85ff07720f1476843c18c52184c24c824b093e57a48b78446822332343638c5b083a0a7432980991d9604441b3429d9692329415e8bb9058e248c2c08da102e2192c04c420f92ee14ec10782c70781043e245853b086620ccb9392b12ec60a74a0a8921041e146429d84332ec62484419810f0d06286cb7084bd079114661638b3909224102107c53b041d12e60938e90868f12e46e0421380ea43241a3800f000a01d41098d5d09162e0c6658511857a12ee12896230efe466c85d88528973021462b40c1897612f414480c129951226b6b96c6868f1224007800500ea084c24584b906ea0d1c66392fd16fd0d1e0bf84d106ea5944435964f1072451433b83470f4e201cbbe8b4f09c710444e644b982fe13441ba965110d61a8cac084b9228a19dc1a389450f4e3044403964289732514617448baf4a0d9c8a94147883a051c4344489801e0014ac084678916346a109c467042634f2233c467042614ec419868309124adc9588ce1053a4a6c6c344898a7620cc21995812f7a043c2fc89210132083cb7080b32ade41fa233c2131a351146a908fac87d311446a04213ab02084c36583e908ce034424497bd05ea12f425d80c08913560410986cb07d2119c088d32d00ba15b4088447389c650d2233cb21058e4104719932d08d615b44d18f0d282a21521f4c53b2f7a248410782c71e4641021e4c4bb0ae221ea1e0d5ed2081043e346810f134615da107d5d90866083a109c39b1a825604228420facd6593410782130aed0d263bd8b6a8513017408840c181a218044988389216e0a2203ad3cb018201d464040c180ea00140078c8518be18dcac086a3018210842a98c6d189e48ec40281f5091231f2060d58118da313c63c853b2bb24ac41e4929b18f901d69e58005001e0d2403a9581018234446998d7302fe5a3c40288090f0a1d948e28ba12cbe3382060c3c10c72347c1f4817f2d1e10840608b8287d32e2c6698251057a0ca21e0ccff19da32c432c8b66869301d41a48cf707d234f40bf84d12d1e20248e28375068e19dc947434980ea560431b8349097101d61e0853b2bb201d4ac092b10a660f24a0a847308ce2e846c38d330a223382233d5d907921464292852b04a20af423383298652588a233c99d08cd14ae48384668a4b32c45b385111a1114664ee846688e757641e484731a9e331c68d851116fd11ce299817d2f7a1854aec83c90c6e122c25c83750bd642c428c82bd0b622104239451984c24a6c5a744b9995212763bd8b5c89172da43bd8cb288cf36d420cc3892cd10f061e0839b0832311c20c86a31a6625146b94419883230bc35189451a79106667283e99a260d362a9842106ea0d321e0c3c107361a8c68f8d41128a30ca1ecc3671ad50f061cd86372b020f041a4c34908a10f061ba8ce5182a33bc6548ef11fce590a1cdc53b0a6109fe2c0827e869305fc21085530b390cfea14866301461064bd3432fa17257341d689ec83eb128c4fb407580ea07d41978bcf17d62f6cb47817f100a200c40487850f2e1d948e282a1175a5e94596965f17890cbe5e88bdd178e48ec2a997f683eb01d40fa95811a3e0cbc665965d07362e2a197c32f196107d6ac0807506f209541a4833f03ea33045bb839bad8e18a42a0877e867f0d241bc8255067d0d261bc825519ca32cc689841b02fe154c3d48856867f33bcb2d8ca880eb560419f807517c50cfe03a833f04aa14ec36492b10a6633846888d8702fa5984323857f2c3a2e8219fc53b256214cc0be83490f4a1e1419f8cc72f0a353a19fccaf2d8e2d9203ad58100e90ca68b7915080eb0cfc499807517ce332c30d82b7065e128c2a088390cc217242a087cd04aa56241d99293065259744dd8d688653349c1948d2c865f33fcb2e8cec80eb0cbc499825506f20adc37b883900ea468466081f5196501d62f58ca90c3601d4677433fa2120cfc29d893325625ef429985ff0c0205f416395ed282a14bc348839b178a3f4c596439b8d9209541b996610f4a1e143c7912504060e6c1e0841b2eea5cc413043c1933a2d646da968704d90e6e5b396c719610cfeac0853b058e2824197cbbf0ef62c7a194c57f00e90c86bd696ce85c309541bc938c828f19ac2924005828e001464142a59e925414c0f4147854a43240a342859fca3b2c0ce8fb2839f1a9c0e742138ca612e41098760828f0a940a3800f050a583402e82e10a9204442b8932d06d641ca170c4bb097a01741c48433168a0e6c02a95d9149215ac35e86c10d0a1a941f68326850b003c152814700ba5834068919d2cd61254218854918fe15ca106d06f20ba41a41ff9265035e3bfc9e88fb282f74e441cc4147801e0a940a384b7067e003c1528147097612f4219817b0ade4b74419956f0d2a49620bdc00f054a051c00284bb096e12f40bd932d06d608349c392591492013c06d420da7b64cb424594bf165637f20bdc4b70ad61464b9388332756122c346961f08ce0daa0a3c00f054a00140bd832103b20b840a383290ae61524106832f14921774142432f8d7a1a94142420d841a0a12194c32103b20b840a38517148e292475c828486430b840a389ef0af215ec2a4851706520cbc3598321148e))) (q (q (ReplayFast.packedGroup 6 0x7441ba8189079643fc2a882d30ab21b2c244843308ce049ca62817d0a6e1a0c346966f1ee60f7c7a24489898633947fa8127298e3dca1efc7772b3d0f2e24f83bd095659ac5df43358c5e14f41b386ea858317a42fa833505810f066ed8566877f2ddc0558cc0877b0ef465484ab19ed0ef6253935287570944364965486f344a44df42eb86f20bacbc843918c9e01e201dcccb190a3504169825100750cce19982d304a20d2c3d391c50ec621940d283c101563322199cc4f190602ac96f432f86de5d447b4817d26d6527c92c8536854b21bc43585b710e10a5e30b8f2a81ff105c28d4099825e0a9403c800f01fe17f4958829d0da21a8cac0966f0666026414b842125620e44197923b100a1f4c1d596fd18210eae8a889bf1a9d0e465b48f77024e2cba04cc3ab01310cbe68d83af19650a96097800f00f203fc37086e30a7e0a74368822f054a0ef41c884210aa60efc97b9135100a200c3e987eb0796346c66392f70da202ac314832f268e26fc1d983df024e079c61f43df815658ec0be936717c50f2e97b8b3516e62d5c09389f112de0ecc0f38260877f154c1df83af196625ec60843bf965e25ec5b4439196ba0e441088ceb25ee3064657832f024e02ac5e5915d2c750e466728ca9057a02ac60a812707210a5e5ae829719d6306465790c71a0d0a5e15e8ce5077e303414b8cac877f33cc8638c14877b14fc14e80991a7a0a7429f8b77075e33021d5cb771a260eac6b28c37218e33421d5c2bd075e333c6098297852e049c8e48f588133305c5af8cfd0132339c09382bd07233d64b048e90854b1b441178d41054a2e0c68f8ccb072235721a3c34713e10e4615e915106521f34125919b2d350d1e1d981e68667347c5c189b118650a9660d8cb116ce33b40559715097108be09c949f1d5259ba108cd3d0aa633da07fc12f00f223a407f411fa25e1804a3040ff801e01e4097837f0666084407f811f01fe0b1c36882a5231a02e41bf8b2521ce21541a3913c81ff0b1c36882a5231a02e41bf822f027203fc070834786ee0b5a199c37f04221b441528333068e047e0d681d703b20b946c9837f0d465324a2383cb0676140c34a85e1023d0d1e36882a5066652fc36882a5058e57b48c680b910a90cce16395ed231a02e41bf822f02720382193c49116ad0afe1588b7e854b0afc15242d79e462f8a152c62f0a7e12dc49d82a52c510afe325862f0a7e12dcb0d90f52a0a4fca14ec53b22fd04be05890c9025d084612d913b0ca624340d3c2c705da209410882172be2069a058c035001e04bc058807883ff0ddcc0641a794624672058c37f05be1b4492293c123ee1a9c44a932d0dba08f420b8929077900d601a8d5b001e01e40978035057e0a741bf82e52e6e499c6e4818b02fa0ea43688d571a7e2f9440b82b706ee5c146a8886b10e61a9413891670f6a133cb0a839519920cc431683272bde137201ac2d700f2069c19980b1066601e4b9b8035174630b435796b5281500d631b800f000201e434d837f05ca001c6e4970302fa475401a8be0834f0b5c03c8333034e02c6b9b80b0834f01e40d38c29126a365a0d3c12f00f24f0c430882903fe096c17683832276194c1d4890d1a76069c8be41ff86fe0b948fb8d97000e07fa199c00f025e01e414ec64b2d12365c14e42d7857e01e2165c5a125b209c215fd73703d90a76325968907620dfc172924506822124325968906fe0b941e59245068215244db41ed86de0b1caf69022834f10c437e40b197c630bc6aa869b0d5e475201ac91717a21a6c2c086190db6218c3b1885f09a2049c01a89d903da068c0d38427084a0b5c16a816307221c1c05841ff97ba18dc1bb9703241e1a6c60f40b1a29e02c42e685cf27e907de2e0951107be0afa097c079289a04bc6af81f700f20d1c09781ff0da20a7467c41ff83ee5cdc03c41f7825e0d1c6af8bcd0a3a474467c833317c904be1a38079025e07dc0ff82df269233ec5c1817d0842189c1d541ff84562d7440d88610ffa138c67b41f780f25cdc097c34700f204bc0ff82cb1706141c5f3842103e21b1c85e8d5305be1b441bf889506724cb49e085d70d1607da165cb67103621845e78b67049a0ac41df41ff84562f1c5ae881b059607fa097c079068e04bc6198cfb17ce357430c93c310c21224125890f06de391a244d3c310b2466cb4d8d1e87931a940f3412f868e08ac03c8347182a26944d08bc719ee04bc1e2c17d2d7d0f06b2b90f1169d0d1e03c8347019234fa1a3c079068e03246a043bf8f0a4c041bf81ef2d621f5a1a3c079068e03241df93231a250efe430882906fe364c36893c1112a4cb434582030c6217242eb88371a750d1e1a3807901920dfc1728dc9031630e46938137024e0dbc7b4434780f20dfc064836f20ba438c1bb8bdc865f12248e7429d853a4534197926686670ddc8cc829d90d6459c91d8d1c84270ddc8d641ff8c8a0ddc0ff9210825f186497d88650f6a21843fe869b04560ddc8ea82b72d9e581c91883990cea10040738161066604bcafc420f858e0ddc81041118d32307a087c1931b5103061c880b0813332ac0558b5e80f301d48648005842601d4002800f09160444007800500ea084c59f848b189e02ac36286cb1902043c15e8c79083a01e410780d10ca6026475d8db31d961b8437183c10182) (ReplayFast.packedGroup 6 0x301a143c68309ed085602a83db042a1d82129c1a5003d086612983750141085e746847708fa3c3a0ffc0f103fd05665c3870102b23c820a6d7ef029907fe246803a83d3053c00f40a381463f7a0a6d7c3180e05340cc41e78bae2d8a0d4c049008e3b920d3c27d034b029c1b541a38bb23842093c14f024e070a0a2c14f26e644e2093c14f07125baa087d4e51bf1028e7b181a11d8902861a8840481334dac27b4061827204dc9b5814480af2c545f4403b880e132a01ac0351f65007e9e5801e806b3a2c7b4401f80ae30cc02b803b006a07440308d411abe4bec00f869b0936321404c8ccb10c61c642b3849f0ec615641b781a48133357c1e2834e803f00ec02b8d5f00c24bec42c90bb1a82007c64292ed04a22e0a00fc057007600d40308d5f25f621943da88610ffa35040e88d5d2e6e2f9c00f82b700b217241ce95c906620d846a9406180ae280c6cb803b006a015c6af92fb10c61d8c42c90bb10be1e5c0e88559190a53f45f382d31406347c09382a12ee606a40be81ef01460184af084d909b636d4019854b019a028202bc057007600d42ac8099123a30c46148801045646d42728c15185a0ddc02e8ba28133015c01d80350132154460a8c31183a043c0648c02821f4c8c42c90cd126a0dd4433917917461124616409980765c1c02b803b1862300c60e97db2645015e01d803503a215641b7810f00ae151c7f093631d8e41c42a783be80af00ec1b7943d021e00ec01a81d10ab2015c97d8859217602642a881e92f1a05f41998b3f06ea4a8204cc03b006a043c02b92fb10c61d8c42c90bb219a1a6c0e885592fb2313c59f82a7217e02640be978c80af07442ac805724c62e04bc6817d0665015e0e885591992320c5c083750666015c0be978d19f1043e01d803503a215640d3854f021e263469f90f11d0221645ee90bb2e6e1c7449f410f807600d41b781d10346064c1d4810f2c0a0dc447589fb232224620d1c03b006a069c2a8836f03a2079c97d885910c642ec3b181e9034631b438e8b6883471b3c09381a302fa4e1c341868d2cde3da20f4cc5f0e3a2d720f3c42d00763474093832e834b462c897817d0c0218440d280a303d1069e01d836f20e9047e1bb87c8813f153c04f409999f2317c97d837510b227ac85d949c807700ec04c811f0009062603593068077069c61981a71aba069c0c4803b03a2079c5f381ff199612ac3c98b8283ff07fc31781a703a200ec0c481e717ce18ec6a086cb00b22e0c2c095fb0c3a09346a986a91a82347c09397a1068e1b1c3f687f110161d9428f81a283ff069c0e8803b0312079c5f382b703fd079e2ac8217227620940f3823919962e0cb8a91bd18ae12ac46f42179a8226cc67d84a70ace20448b3915d1df507fe1639042834f062401d81d10ab2069c48e8c2f185218dc10c8c1503fe25ac5d141ffa2760abc0f38c110c3609e20f3c62f063d069e0c4803b0ab2069c94c837f16fe079c5f182c703fd079e01d93671a3652fc4bd41a7831200ec0e8855903ce153c43b89e5042e2f740d3913a842f0ddc15b8399201a1ecc69d864b2c6e263a0f3c03b03ce062c0be818903a22784152821717ba2efc9a08b1e842f18dc0e882870432085c5a78b5d0c3612ac89d82af0781085e0e882190c6e0af430e93410782260c654849f104a11241018217198a0dec51885f2850f33041438b76854b27840f382a505ae0b1c5e894bf024e3d5a152c1e703a200ec317831f0c6e06242ac82a5043252fc21e8ce4854b33bc5bb84a703eb0af430e83c083cf062401d81d103ea0a942a78cc10c3612ac1ef81e6854b18dc0e889e126ce2efc30d84ab05ae0f02143c629057a09e625583c083eb062401d81d10ab218bc0fa854f10ee0c7c5ee8377056e0e6480687b31a76192cb1b8b7683eb00ec36589e126ce364c16b82c717a2049c351845283cf4d9c5ee4189808200ee0e881f503ce30cc6ae8c8503122f9c13c86a3050e00ec5c142878ca632146a0817f03e230cc365862f06ce59bcb2089431a3d09e66a089b319f620bc253919683cf07d42ac82870c6e079c13c8c03123a304461482a50df509e60e8855904f2258463c8c4f127e0a944b58219236a2ebc3788c5e84f318dc169827907d10a1e2ac8c811a7a4a6404f41e783ea156431b81e718062474614882f10d61bea0f3c6370c5e07d40e885590d960a1c4b08c79127e25ac5d7821918be10a42248171167e57ec15e861d18fa0f04354849f092e12bc0f34219894e159c408880f22ce0862143c63703ea0744169837503120a1c13c89e517ba2ddc22482bd201a34ea13cc54f02fe09e2143c1d103120dd416986370ab221dc13c919902fe21bc435887313c6277c67790ed0f6a52741cb82c1073107d60e88559066a0a1c6198d5d190a332c0c48be703ea59ac5a2840706ce56e41618b8283eb357467d8c3303a2332c2558d1f03ea1e6440989150ad20cc427f931e83eb18e420d87d303ea491c6a94287866a0a1c6178c0318221dec5974287866a07441438c81189e186c25583df175e0f2c62f83af167d0f2e0e8855906ce0f2a1efc37727750f2e627966b168a101cadc8b3f0587564c8604287866a07441ba83cb07be27d41698d1b0d42049c35194c502fa4e1c267867f0d5e0b0c224828717c50f7e1de8cf70aa2190c87f43cb8c6e)) (q (ReplayFast.packedGroup 6 0x24420f8c1a102a21a348ed9105295213dc00741a182a21a343408ba90baa476ca5495050d723d745d584f5001d04b626f812c82470ce409141518c0617ec2ac81a10a1e05442b6823c82a31a3c340868d02a20684a9096c526d6143c0fe855917e60ecc30585fb0b7215ac2348549264201e20d0c1510d021af40cb921b0431065e34086bd0d721a3413e84f482a339b40fe86030542143c2b6856b0dfe32240f88151055e14ec0d0819704210686150856d0d6e068471c42af8542180c37f850f0489065e0d08ba6832b182c2c6858b032e0652150c68d0ab217ec34082690d721af412481750542007c0ec9321144213d403c42a197e60ecc0fe860b0bf615bc23486810d7a1ae42a4821928ae09f69578e1884d315ec2c385890d021ae435e8253a3ca4a9a122c559016108662ac86030dfe02c20fec21903fa143c2ac86030bf608f637f97bd016108660fe850f0ab2180c34086ff047a50540fe86030dfe143c2ac8681043208f695b80b0843307f434786810d1a5b1430186ff03e2143c2b58c890a92582410c807d1c76084473841fd83fa02545f983b30d0208f412280f31a1a264435c42458aee08f634681fd220a13dc2ac8603047a03cc37f8219016108f60fe959d0af507f62ac86030d1a1a0437f86b90d7a09240fe80f302ea086451084f5016107f6340868f0d1a5b142bd81fd01ee116c2a48219ab0202ea0fec5870b121a0435c97130af906a6011806d0265069e7148c4904c106867038dd7033606846f895a31b65064634794a3047a0caa0c6c0a706d905669ae8e52828b089c52541378da259ba093d4d51bf103f6a4c8e008067101c22d9492803f007c01980a3006b007c053836701fa007c01a8033014e14c40a793d901da03ec07993d71cd21a8c9e594611ad6479c1b082f50a8636f4a3281af2b9e1adc134821920d103f600f803301fa028e28781d9014503f607e801f006a00cc19893d91cd23c5c07d80ed029e029c1b581270d9e134cae7912b2ebe1adc35a8981058241d48118eff20d23b2c83b906303f2285423e865b23dd049e2a28f8d20ce3b1c838904704a63bf207ec01f006a00cc07993d90a1e028e0a7809b89f60a1c27b8055118221ea019c09b003e143c04d936b01461b2c01a801f01fa053c05393cb018a1ad4a30827d024e479c2fd84d3031a0644c0d9527130200cc45981c71eea08641df40fd818a1ad41b091e72829028e04d801f018a41cc00f809b0a2600d435a850f02f2151436784d330360c3c05181eb029e23b2051c01f00c2026c06284e7003e018404d850f018a0e5c2a2981b061e00d435a90d70a961adcace846308c244340fe8fe520d2408c803907720c60dec32d85911aed026e01a801f013609140a784fb00aa04dc2bd80fd080e42dc043409b806a007c09b857b0aee028c02780f1013614fc3f484151186053c925848d098d026e0518137003e05140dd809b036e0a849bf814d06de0d6a0a2c01f00c2048c0d340a3826e15dc2bd8559003e00d40308123028a1a8c493853f0fd210540a780db287213ec27b94b909aa5644053860d02b21b2c5c696410dc618ac6fe83ed014606a41578ec1044a555a0a2c137003e05140a785770af60a1c27d91d326fe13dc0e394b92416152426a959108b211341ac9640826f007c16b813702460c1a16bc01f00c2048c0a282e70d46053c27b81c709a60b5c09342e7803e053c0a2801f00c2048c19981c71422587a0a2c0db006904de04d81308247007c09180950263053c05395cf2f860a82093c9372c3d048e00f80a7024500d6093801f03d200d2093c01f029e00d40938131035e051489c869109fa04dc0d7913905d20b9ca3781ad1e2e053c0c88d79031e24c443a4137803e04dc01a4131803e049c0c48035026e1a8c6db4127803e053c0938131065e0d1c273432f824e007c01a813722125052098c34f026213da093c01f006a0c1c09390f7026d0c1e00f80611d0d0b5e1a9836684a7536c23e808b01ba5ca20f4c50f263d063e351946102bb031435e41378d461af4062893882470d9c09b84ec81333f5c7d7819d1d7900d60f4801f034a0b5c04c803520923e3c7b4815d29b61d4c3e590730ab215b42b7906f24fa41a201ac0350246026600f81a501322fdc01a818f09ce0c1c07a907309ce13b47f28f8f1ed2401cace89cb0092536c116906920c61d3c106c0e72abd048ea37801f065e048a04cc099003d063e1e595a3031d00d600f81a5003e053c83983df003e094c2b6856f041a531c34b8035035a41248118f8f20de3da48348f070462040c1ff8350841b15b4197856d09f601542b781d90ab20a9c2a4843b028a0dc40da90751dfe41a423e820c831f063c7eb425384a60f7c8249023024606bc1e24099869e02621efc25324ed0f2e92e8fd68247007c0919072878b0e3482e43c1ab3a139a1dfcf611d8606847ee439782463c4a0a6d5f302990dee83a855f20d10d868f386e70dd2150c2ff90d486a3055caaa4335866a40e21a7c6830d121a34b374347818a496a19ad0371df240c45308fac8667371427b432f835e051216bc061003d0b0e2de8d7c826f04e409b807b2a890a9e86a830f0c0d05760ae82a6858301541d28da2855f3ab47a681a11f8d05665bd8158854f055c79242a59c0a1afa019c03317364ba2150c4fb00aa) (q (ReplayFast.packedGroup 6 0x4cb400f41379ad60c349ab4111878213b2032d3cb00ca044409b8af32ba22b9a09bc57b003e068426084bf039d0446032857b026e14e425f84c1093e073c14a8af115ea186408888610ffa5e1c2e48a490d8104de7fb813683230c4c00f413780ca156409b853901622b7209bc57b048a04dc2a48ae50432127c996819110c21ff4bc385c90d821ae4a4f86a52db6365c566836b2de904de1228ae880cb0a8409b8b130af61564573819d0876115425b84c1097e116c5648553055e019209bc2a10af6127c2ac8137033a10ec22a84b7098212fc22d81a504a50d460538a96834b073c03080650aa62aec0d296f480cb3ff48578edf1ef2424c03289d50fe9094e56d8b110d32186412988610ffa5b3c4f38a80826f0a8428e857b0a9212dc47e827d15b62c444828aca802f005c09b434f802e48b21a3c01708d50cce00b8a22865f005cacb4317802e1f9a18ac01727510c4e00b8b228623005c345430f802e0c42185c0172e350c1e00b892a860b005ca804291802e0a4217ec01706090bae00b82fc85cf005caac42e1802e521216bc01727fd043600b810c85a3005c30942c1802e1a4a157c1cf00c10aa630c9786854315ec0ce8295897e13040e7801e83a7029c058419d8a3a152208fc0a715b9000e19c81d280031a6414a930b000258340ce86710d5e000c552811f14d50a565728a9b1146229400e960d14e509f657284c9157909a6572976910b24334172837f2c1a49142f89705000e192c1a083b11091094ebb48b1084830ce415295aa82235da49e18110847b46d4571423b86ee0dd4535419d833a2c2210cc6190c4a2ada0d3c1a7156d07f69b385f0834315640d08548828f05fc0a341f1805600c421b884c83d710c441a41d385ba0caa0d3c88f11222a5400e8a6c833b06740b8412f8ab204ba0d0d5cf0161067645e801d14f5065e00b9748832b005c9b64191aed24f0c34c8a888313191417041518c8a0baa093c19d0e4d048e0a797008237055c91c40458c76011201ac5130069043e0238a4c80bf1a743e8404586e6449201ac2871181006634e87aa802f043c00b80190ae2017a00cc11b17e60ecc2328045009e043c7ae8035003222c444c88930942397a08dc11b002e4b74087411b821e01140378017006a378471d88c4821f011427c8035114d017e0228189002d0116091801700be4b74022405f9666005c02280fb00bd011602281228033143c00c4045821e046c00b856d008a00d434785870b1a4f2478b81fb06160642022c0171cd21adc5d38017006a161c2c68f1703f6011208dc68102361af2091c10f1c85046e34086b9032e180c37f860b1c324abc2498681006a0b440f8410f802e046c96e810e82371a0408d86bb0236043c06280190342005c2b68de12792054208dc10f0b0e16244b8811b1cd9006601a86030dfe006208dc0170ada3c5a087d32d024501165f983b30b0e38a45814017802e392200ccc890c161a342978194802f39b408780c50d02005c0b98e3d2a42006408786030c161a342b586ff191214dc02240198a36105c35d4017802e2c9c00c4045806a07c200cce39002f043c01a85870b12162c34081790d6e068408d81270ad6104c00c80c51c2a31fc18b81a7008a014445f88b71162005c7278ddd0a16074c5aa8dd4834f567435b81a102a32fcc1d98587034d049e08d810f0d6e068401a8bf30766182c2c385fb0b1216342c58151018a049c63f81eb16022c0c70f8ba72bfa0a54ad195a908d2516c73041eb97e6486470b4151821e1adc0d08179006a2fcc1d985870b12162c340850f0a2e31fc6448ae5174e07ac5078e291585046e087811b0ad603142098eaa824f1adc0d0803502a1046e2c4858b021e031463f86b7034200d45f983b30b0e046c40681271c3e38a4580415197e60ecc2c38e2915ed046e08786b70c0600d434686870b1216343408ba71612231470f831d047657f40a880cd023507c647e8e70821f2ccca77810e83431a3434385870d0209041808314821f39b40d081f10d021ae42c685872b3a38b4bf98035021d07c673685fb0d0207c437381a123b600d42c686810cde1ae4716810e83e309a42a5843b0342476c9048bf31bf239046e68ded1b4a137c9a641a1a95209a401a8bf30766371c568419591fa39aa0c8cbf30766182c2fd84690b0e373c7068ab5150a07cc52a415186320aa2093c68700a60a5418e8b368247364c1b3410f97e60ecc6e38c4914b103f6062851a806b054401a8895021e03f40b984170d6e054434785870b12048c28d80c50616090c4b84123a6d603f2087c0fd02a21a3c2c385890a4e00d207ec1510d0203f408786be81fb1a0435e80fd032a01fc70c410f867200d207ecb3301fa5364087944b01fa059c0c8410f81fa048c71e810e81fb1a3c07e8127299203f40a88bf30766182c34685fb0b12162c340819500fe01ac07680fb25ea3d741f384f5001e0b442a183bd1cbd049e599868f0d021a34b62812701fa05445f983b30c06182c2fd85890b16065403f806b01da03ec97a8f5d0a860f9c4b684f510ee3094382419582a24f62093c0fd02a21a04b8586bc81fb05445f9868d0342049c07e8e65220a13dc6e88e6b1c02137c2ae8d14824f161c34086b90b121af412981f1024e06840a88bf30766182c2c385fb295211a42a18313032a) (ReplayFast.packedGroup 6 0x38dca6d874f0ea61d243e3873b0f5a1d9c0ea9023078a40dca828ef908fa56bc2ab855506ee1474812811706a6007c03c86a7069d0f1651483c52a350efe008849f09fe15ea008d0410ada40f40088fad020e15641df8665207104e60b781390d4e0b5a1e2cef908764d621e0d037077754dc81843b1ab823d62008d0412b823d640089031077e40e42b69043207a0ffc0d68ef91e0e28d4a6d90370e9e54dc3e3843b2b0500461d995c100225edc2b69040802306b41df903907820ec41fc85591df23c1c25887e10fba1ef439a83bb0022030a1e0c1ad1df211f482143b1887611041d843bf8ade41021d8d53b1d750e5e07380d92072190477c437b86360c740db9025202a3be4151828300c10d8606285ba86b754847ac435982ce3e2219ec2290632405207bc0f708ae02ea19dd1db2081043e045804701be00dc08794ce866701942bb415982b2536a197c05124d50c9ea9b8dbd0a2613ea175c2710d4a169cb4a82eb1cf10c361b9922084ff09fc1508c7084ff0c342e4827f112a3082186c27f18420b7419c830d2db2003a186c27f18420ce469495bf1a560dd418688891e4e20ec33b90ed04ea34540918bd4861b34a415e8b6c85970c447f642bb8ef608b2157c313001d09fe177827e8543029c007429586ca007a144c0c5265909fe00f8ad084d3193410e85c30b8e11bc124840b105605d451080ed0545091615e82b7163209143288b58848b0af452a82bd048a2ce410982b71632007c470831316a20d3404e8b4a848b029c10941f78b8201540fb422d8c6e18741288281057a207435683950cc60e64116840102c222d2120c48f28fa08fcb884213848a09a41098cc904822394608427d85de007a122c24500810906177824084d32abc00f8cc7177e084c6648b4f056601045578559058e408c1b280788483007c55742138da601042ac824101622aba099c0650ae901061348b4f155e007c661804106e20dd41bb8c4f177e0b949b38339248a239417697152e1253240998cc10a8e153c4254041955e084c13e87b10f5e1c5440d8cc9198e18dcbe594fb0a9e313c0208cc084fb2abc0e8827e8427007c0e8886b10e61c543da881b042633245df827d04ff58ac663427d86ea23946274269a796332a120c559289a0902122c559048301e455740ff85ba4cb444a924501fd01861228a7f00c22164a2f406194d6090453a93cb15020dd40308a77219a42ec8bc97d914f6154453985b514dd09161208a75048a0c4c5394245848229d49e58a810be229ac3518a4f06ce1bb4536877b14f9090653593cb15020dd4120806114ee4f2c5408a4314e1090653593cb15020dd40308a7704be201c12084d114e109065398a6b029e060c0c093cb1502018453b854f282e220c43f8a712d961484537842500b63e6c53d814304fe1d2c16c870a80c31564539824114ea0c4c030424194e609a41228a81287e156453594170a0a0dd4030867f0d4e1abc16e814f14f6143c1204245a87e29f430c9309048909a633b941f14d650fca0b83752e0629f2122d43f282e29cc53893cb1502285c36a8a6f14f6053c287975480c329dc03095d114e901862c985f106d614740308a810d9a0dc4122854920e50186538851d14d6164c1ba8245029e018428795ab0a9254dc82f4245a87e29ac53488f110d60b4ca0b95c714ea29c426885e527962a04357932b14f64c34537422f86ea334a0f6c1d107321ec43d790ed219a4dea0e7c347003d069e00f800505ba47aa097d29d057a463a08fd487092a192c63f40c180ba03443c340018da60194287812f279600046cb854915ca03042f8863b056e047c56d8699229e172444a81ec823f047c2648abd04d21a6456640c185ca1b4c287812f27964d9cb06896902fa23f4a058859159a466c8669315047a2bd2000c6d300ca143c09793cb0ad603042a48ae5034e08bc56681cf000209f20e7c699039e2a720d3c6d3051223f412240c18da60194287812f279615ac27f85590d9e14e41888ae50182069c117c8cb045d069ea0588650f6a217c3f588610ffa1e3c0d38acd052a1a64a0242958c6e094c7b490691fca29cc25684a902b60ddc15b96972aa6533c11a839484a71b4c1b640c1871259ac060424586da41d2060c24515722b2c31c84a320fa03047fa424595360dd483e8aaf09462af2117ca811552233c00e421985965aa20e7d76910be1fac15d86752cf2278c00e8bdc80cb4f2c00bc01700ca14ec0ce8af515e2073c54e86a30d7a4cb41988a8d2b1e164c2758adc839f14ec57880a705ca14ec52e8637159e14fc55886cb0d461ae499685c906660af4b0881cf15d9036e5908b88802f4f2c10c8017033a019429f853b0d961a8c99686b90d7a08bc19e833b048a094c3ff9115029e24a446184d709aa1954ad580f12b22036c19786e3103e154c54b8aab14ae1dec5634253955e2b9454d877b14b5091656b8aad1532107430d81890b2613ac566421980ca14fc0ce8ab90d464cb410c86b90d7a175c2ee8a492552165c5744017833a019429f86a3014e0dfc17288e90e5649142679259002e1ae419d962d155e019429d81cf0d461ae42e4819d043215ec49488fd239e20143fe909315ae273452c4219883a1ae42e48adb12022c1c1dc84ef0af5073e365862b079106962488b97064d068615b89fe833b))))) (q (q (q (ReplayFast.packedGroup 6 0x4b7406a903908fa4de439c874d027a536c0ab8f59203e0b9c9fb404d810203cc7c48fad020e004402a806b206e120c05a874f009a4f6480f40b58e761f14a95950912a63aec81c80f7206102061d881ad1df2020481c847d1e0e01f481e80f31f1200ec0a98103145240dc02a84092a923aec041d3812a5502060d79025035a3be403e903d02ee00ec07d84131b76312c043901505460a0c3c8891880fb03cc7c480811f5a06b40d78ef900fa05bc0ba8f5929b623ec3a5874f207247b439d808306763aea041c0110116035ca958471010610ec0579107003d01f60408fad2b8201f2040c0f31f12020481c80f31f12041c9cf874b0e8603ec0be84ff002246240708f5927664104bdb808588aa2812040c55b13a101f60d79025035a3be40798f8909fe00ec7ac810311f640e407d810d010e312c197901505460a0c48c403b802201f404081db074202d47ac8353010a40f40b2803b1f5a06bc0dc81bb1faa3e2482190411df2157406c88fb138e40e43a4959d0ece09ac0ea40b58076456c7d64085810201f400881db06a60cc41bd801127bd00ee121803b010a02d422d9040816b043c77c832306a6058401d808502fa088403e9039040a049c05a90411c1e009c23080bb29ee04b2102c205207104b63fc903d20521422093c0911216410a087d505007502ee22d846120720834818403b810a10ec1a983311d7600ec0968fd50e8e1cbc3a68b25037a00f679f8f888077090c77c83231d76021421d803d06a6088403e801102c2049c39688b508e2129401d9038810b05f401e8353044201f404280111c6e0aac1918ef9025a3f540b080d9021e131405d84711d7611d4a959043006e0f4439c87370aba1c8c820903d06220a9a087cfd502c205f4110807d20720d6c05d8fd51d7611d4087435b87f20eea155c08100fa004415581db1fa90aae01e8011088a40e41a98221040a4d640be925f02c200442228ebb1e0600dc81c872d115e533c2548afa854f4e947ac9031020a554201ec03d048704b47ea404d81e612cc7c4403d85563eb401e903706a60cc4110807d010a072c0268ebb24be0d6c77c82a720720fcca8582431f110a9e042807d007a0a9a1adc16106b60a9c81c435b87e6043a153c01109990136820835b055601f4037801123b60a9c81c800f0ac201321adc03d0022150a155c39f007a40dc03e93a31d760d6c7ea82ab07ea0fc41fb903d206241142ef96d486b73aec82180df006e3e241a98221078606ec77c84832a561ce43a689c9138e0d6c81e43c383960e861a9833116490e7e1a9833101e606e45924243837a2c9201ec03d208101369ef903c807b40dc0268353044200f475d803704863f540798f8902ae0e7c81c8f0307e61c94155874f1f5a041c259439f86a6090c7ea80f31f12055c01e8ebb006e40dc042801108aa40c41f883a105563eb4083839f1c1611c4440439f87e20134110929685570d4c0798f8902ae08840d68ef92086035c1e184830555090e01e8ebb087640dc02683530662088404080110396058406f82432072115481883f10f7e22d47d693ab2f6e4f7c1bdc0c524ed090e06f8037206e01341f9839f2bf208162af9042807b10ec81b804d06a6088422d8461207240c41fc803d07963f540b080e7040a0dec389900308e2284c3b88243046e534c80a85af04ee082a1e5d03707420d4c0798f8902ae0e7c1bd8f07035a372c7d6439fa06e11dc8214205a06e0e8401e83f9009a0d4c110808100fa02140b080e7110e1c4c3b987712d5641144a8901503be0dec2388a1329a609dc102437b809a0fe401e82210e261f04a984205844208121a9d01f00fa01bc0428a4883e33f5413584752a1e408a096c0111e2d038619d80e0821b3d641f78413081a101c81e90312f6e40dc0af83a109060f3c3e18743025609f409640f3802206c477c816903b604247ac81ab1f5a0414821801101e603ec75d80e120720434c0b851d208210ec2a1410982124fda086c1b11df23c1c048847d252a030a065c1671eb1004682080111f12043481e856d0ad6059c81c8f5901963c340db8ef90a1e0d4a065c10d207a15b47ea80111f12059c7ac815b0ad640e407390430ab207543b3876d0f821f1c065850d09e240dc23b95312aca546c1cf9030819700447c4810d207a15b42b5903902ce3d641a98ef9037a06dc78685591faa039c7d6810502b607543b491ed03e21db43e387670eaa410c36680cb11f907c62b590390ada3f540088f8900a207c43d185392c6623fa065d0251f5a3f5481c80e708e25d1c06780cb00c20dec75d808d06e606121bdd3592a7a10eca92903086a73f5482180111f12156400a8fad03724f2c1a9835980f202c4bad801e86a7004408bcf8903720dec592401582b6066c00a410d80223e2402884ff00ca06ac7d680111f12014427f80650ade40e4821855903623be4783847d0122030c39c87f7021a3d640af927c821b0d64008c55902760044820810d207215ac08b8065009e0cbc1a941178022410408690390ad6019419788a6821b043408b8011208206a4032410d821a045a1e4cdbb206d04369b586a71c6e0434a7b411780223f5407381550ab23d6408b826b077f117c0ea41179eb200447ea80e70ab20efc81e954d022e3eb21a9d023051e01e208bc01120863f5407381550ab2) (ReplayFast.packedGroup 6 0x464453403b86fe008a001c05300a2000a011c14500de2324036806b00460084af981db28ee066429d88c52f7a00ec45c8884828b01bc46486a30a060652037c8c500de00ec030406f82ae05f4037888d032622ac4628619028a234402988251132154c4d688a080df231430c814511a201b4035806f00e2289486c83631109055e0a288d1118a18dc30c806d00d6014c027805100de01c40ab888d06ea289444283892c920d8c15183311029055e0a288d106fe4d9cbb2806103963a0443e4145918a00ec3288884807701ac0378277056e00ea0a1c6392f1505062a69134825b085c78c4127858e57b4008411785622992087c2bf17c504364bc81c2820f0adc03040f79c5603da07ec6a705c60b0207bc4ab083a1b0a079c1d1231e502a078c61b09560c84a7e40eb894e18e40fa40d38c36034a070c4d1083a4aea069c63b056e09e2065c203008902ee31b861d057a0944a7d828110720cfa045d5a70dc900d600793cb15fe022c53b8afb01762504006808b14ee053c4588035013a279a05dc8b1076e5d6454f8ab30ef6297a05ac00d2b9d022e57d827701030adc026c2c70021012e31b83750576457a01dc2cd002100ce06287a0802b012c95240118022005477c8081207207fc01d903d0066410c0268fd50aba004427d800e810300ec81e804d1faa00cc03d8f88807701347ea808b040a013400a8ef9007619040b98179203e2c947ac80331f12005477c804d1faa00440dd8fad1e1a410405a84450876116c75d874701021cba05ac0151df203c40198f89007638dca6d93990ea20bbc1788775200651f410081f903ca4054113802903ba082480785af04ee166c18280d2811700cc7c480151df200ec04590390c8205cc0bc8f5929b63d6480f80151df201347ea87490ece02d406f8ebb0126537482040b580663e2400a8ef9009a3f541c7938b204a06ec7d6408b809a3f540198f8902aa005477c803b01ce022c7ac9043016a06ec812838f203e05e4a6d874f0e921f1c3b381d504d603ac1e283c8816b00cc7c4808b009a3f540738fad1e1a47c2045d04308a205cc0268fd500663e2404582c51d75022e0198f89002a3be40268fd5007603ac5eb8dbb081e40dc818956d27ce3cfa019c0cb208601347ea8011023a00cc07380df20723aec07b808b207a5edc2ae827e811701347ea803b02da0e5a019c033002a3be40db8fad009a3f540cd815b208606f401d81d5164a15742af816b207a190481c4033809a3f540ad811d002a3be482181b71f5a1da43b587430fee4fac019903d2f6e1574820852d206e54dc21d84610e5a3aea019c0151df201347ea9043037a00ec008816d0c8240e42af8361001d00560268fd5002a3eb405d80331f1206e42dd4033a08602ec0268fd5002a3eb404590412a423d640ad803301b202f409d81c7016a117c35b81d5208a157c81c8f43206e4e9481883fd067a37fa05dc08b018a00cc00a8fad009a045c821813b0022003c00a8fad011601347ea90412a423d6401980bd0abe0a3c81c959d1d7602ec23884830aa240dc574864907d502eea9587390e8a0d9c1778908816b013493b408b8116410a04ac4550a85022e0268fd5207a058c019855d1dee1dac3fb927d009a3f54019903d02c6157477b876b0fee1da48f687670e6a00547d6904101b238d471890392b3a3aec04580af015a112ca958629049a191c38783fb0a1100ce00a8fad00663e24821804d1faa4104008816704d6567481c855f008f053c00740338066407c023903d04c6007a023c0151f5a01347ea90410066407c0f8959d00f640e2019c04d1faa055400f9041002a3eb406c80470066548481e807b2072408c1849003141a02543a78140812b4ee4a7983f520624e9481b407b82aa15841ff803d828247fc2844033802a3eb4198804d1faa055400f82ef208200447ac826b0072536c04a959d0e961d3c81c87431ca600cc0a28235141a411438181e31e5201fc03d859f2f6e025c28d4033808e240c05d83d707810056026801502fa02f40e0401582ce05f40268fd51eb23c340ad8105002a234c8214015816a3e247ac8105009a3f540ad817d1e1a00f406c801100664de4070873506361d9c821927703aa00542ae9039207a04340b680fc806701347ea8f5902b605f478680b51f120364008803303aa410c00a84830aba40e481b903d080e05b44e140e1809a40945928283063a4052019cf59009a3f540ad817d1e1a59ec05e803306e20712019c04d02fa3c340488f59020a1d9c3aa8187084200f40c282550ed247b432384711faa004471a8e31208600542419039206e41040198ebb0e8e538c3149131283502d60268fd5016a1d9c3a48f3e816b3d64082804d1faa056c0be8f0d007a024406c81d501021ce43ab80c3030a061c05a874b0e864fac15a967a816b013479f8fd4810301347ea874d1e7d00f60268fd5128e1ce43a6803d0102013405a831d164902d61928081817a02041c482a2810340540268fd5128e1ce43bc894d200601840be804d1faa007c7078309204501f600f8060809b410c0798f89007601f481e817701023eb4083804d1df2013c07686411b76021c81c9037081e40c4ab687b90ea6050a026c0bd010201f481e804d0826103c2048334809b03cc7c480811f5a041c03e903d02ee00ec71b804d010e)) (q (ReplayFast.packedGroup 6 0x1a7c4898de5030602ba01bc4d108060ff41104031811a109c01840198b1e02fc2fb80ad01fa010c2ac80a5218e00dc4678018806f08cc11a8b71155100664d388210fde25bc090869f00ea188420e83b90faa110c26881f30032100c4ae80a912aa023401b88191922431c2bf93f500d21d543dd8135096a196c4cf82510309029600f8a668087010c5c880a516ce2e0c2e49331173a172c5d040438c4207cc02f8043192902fe07e801f15b62ae453381f3134e2554411817d0f1257540fe40ad832a062407e81370d8e13444b38d4d0d3e107405f80e309560ffc87288192336585c41087ef12de01d41dc89f102420234411878909461c5c2bf85090fe61fd43e091ed015a07cc13681eb0e520b540ce83d507461c1c4da8a0114824654492419da1ca206430b819c83d7439428487fb1032185c358819d8c6a55ec1329610826f062409b8195803e2ae209bc0fd21ca20843f7896f0242259c40c919b2c2e02341dc84d113e2235c6a6841d0d3e02fc2ad83ff0c4215fc36388cf026e1d640c285a514cd04d68cd9617083a1b1c09a413781c600dc3e38731096a02b423d8477105a0e8c1278710826b11ec0c28251105903f600f8a9280eb13441dc896f02be138201dc5770af213fc24f803a8087094416983b9134e267c1648819071a5c62018c4d104a20b4cade834a805b00b40538d1a805b067401681370062007c569403180624d9c10040318c5600b4365807504fe56046b5835706aa062c39582190062010a03ac1f900ea00b407e88070486097a07ec1f900ea05f42a786a30a46133c0ca4075831200b607e81f9026e0b7c1b282611a5a00b413f854f00ea05f41ae83712f9621cc3da820715a501d613f82df06ca1a9c68b830700ea133c1b88134826f04dc0cec385040104de09b8b75033a01320f2c4350393059c993419d826e23940c4c01f15b504de0fc81890b1e06742e5813710e21c6443787850b92185c0f281c906ca29645448ad52baa07aa0e4d0e303920ddc53841c98ffa06840a1806114b22b5455d824d039107962e4854f003e5af42b241378a9e1b2cbe58371026e007c1b282df062e22a4187419d8a9e185c0ce883d10721f9486691a52f9619a42ca81ef03ca090e00f813683cb1b2c1b282df061d067631b94210cbe5e5c022862f03420af418f8b5a831309fc01681890402163c00891c9003e2964544837d03e6402409bc1e5159900b6ac0836511ca04dcbad978326ae3654163802d035e019428794f71e4637f4566407d894e1abc2a88c66800b2edc03e800517620c4c5d74005800a2ecc9e58bb90a9e01f4030819d2f9621cc3da8b17040f0744b15419d840e2eba026c2bd009900169e58559000a143c0ce8060800b0014030422d80b62bba113c6570fda25ba110c69d2512138210bc47f24d108362ac92991ab908060d0804c83130af400f8a58808b32ec0c48045197a054462688e50401054665d820d02a232fa022c20d197e011462680a7196508363288cbb031302045de404599760dd40c4886b22f232e441d80450c6e1864aa9879f10a22ef20c4c37521da1c541064151808a2d34011c637004501161ba897d008a32e43578cbb228a21bc43588730f0a1ff487687b5044d011665d8045196e185c2e4821702a222546074151856e18dc1698189061a0544240821300b6329a022c5c906ea25f465d8221197a4a4ca9b93bf0b8a2ef410180450f1a1e3c38d90ed0f021ecc4228227845a2d32110ccbb0c32289410bd3bf177908362438b4c8403007c55641ff829e5992000c1f9000208041b641f99a4607e4ac08cb503fe349c100834918dd07e613f8b6b1a4607fc10b8d26800307e469280011cf907e6691820118de26f44e08b6b085e08346934001840231bc9e58d2704420004692853f196a2dac3bd8d22800300042b6932d03f108869e58d271a4609fc1008c6f06ea5cbc5e982b70c6e0804637837505320e6480687b3272234843fe824b0bd209548e08bd2842f18dc1008c6f06ea094415e939105320e62106c01d0ca22f4a0ffc65103fd081606d804c8403029c68941ff9a4602045e941f9803e2b3a0fac09d00c107c62e481eba77e01820f2c375014e2a620eed24115a5076e0f786ac838f1914be940fd86ca35aa001c00301f9071600182688267000c09941b780060cca0d4c00303d5005e00180168003000c0004065800601920d1c0030871066600189d2830f000c0d1417980060eda0bac0031cf505ce00189d682d7000c8d44165800620d20abc0030a01051600184ea825b000c6da409d8006027208cc0031b4d0446001960281c3000c69840b78006540a043c003193d01d60018bb480e3000c524406f800628fa036c003105501ae0018a3080ab000c0434053822241ca010c38700e9000e0108003003d014631b8f10809f185cbca403b8c420382012c8392f11008ea7d88391399008603788c900da01ac01d81db004606bc4cc88ab00a64ac445b805500420094027805100e222840d483c70d3a046424f812d016e224c20e83b9017e423c7c98f6d1da23c243db9084825b00ec035806d00de2324ac081da8233014c02a804f092a04b444c4053807601ac03681db00aa01442b684fb114d00ee462803b111a008c1c4806104aa0e2c468864506e20154029804f00a20adc9c883950662) (q (ReplayFast.packedGroup 6 0x154405e41198086294a066c64d043a42e40ff82ad07c2033408c412f8c6e46649958551153a574454f40bf817e0482056c0ad22f208b48bc80430b6a298a038c78d0096048403880bf815a029602d80a4815b0ddc0fa40a5808645e4531407180e202940569179158a4cac25380bd95de574457c40ad86ea1bcc54b914d094e128c54e8a9f2b8e2a52052d7cb236a4e3a038c49f0086029403897cb01530dd452940718a3a1bbc7a8814f0a1e1ffcad5911503b208541ed869100e247aa052c49f0c6e029454e8abf06ea129c8cc8aeb08fa053c3ff850f04ae13ec0eb81d9042a01840c39776814b010c03e84a72ba2297a03ec04314ad012e02180a714b5010e31b80bd2372127c025804301521b4c03e85c9057a0dfc1d48add014a1e3c097836f017e02b403a886b26ce2b340be8956825f438c1078060814b012c02180a90da601d40529736817b012c02180a910761ff438a93c3014a2a2a054c04b008602a441e883b107201d44139167219a0e0c176825b03d6067455e81a922f902a60258ae7008618dc8dc849f017a003cac0807504260bb425180a9157902f6025803680d3194c168404b828601f42e4806910de21ac43987850ffa43b43da80bd2662225c0258350817b02f403488730f6a21ac876886f0ffa1e1445e804b030102f603488730f6a21bc3fe886b21da1e1441494ad009601f42e5812f0c6e46e424f878f0286172430e82bd06a20274030824d051602f417a80a7029e0a4c550910d2b6a0c9c0f7843b0e4e09ba097c14306ee0dd40ca806080d3050c0c1806100d20dd40ca4069828601f42e482bd0c6e45e48a1866900d21fa40a6892f02c604ba034c6372332060c0308143057a072c0ef80690abe094431b817a83bf027456041cb8c6e450c33481432372556c41c818929f601a20c1c2770099058e0e5849f0ffd053656493311615050e026807d0b92187415e8637277e029c0a680350aa2129c0a1805110721abca7d8170829b029c1c4814f281201f42e4861d057a060c35d833103be0e540a681630aa2129c357805083bf18dc3d887af0e2a53ec55390f1150505360a780a7072a0e741ba81cb153e461c28795d10299060e15e8637052655dc1ba8251272252aa01ac7e9006901f630e82bd111220ec8b38839219a060c0ef81eb0e2a20f43f28023014e053c1c4940915064f0c9978aa715420514abc803500fa05c20f5c4710c6e1bbc021825b26ce5a740be88fd15ba1bd4210828c83bf060c30e82bd111220e4866883d104e008c0ef8195157a0dc431b805d047a1bcc0f0817110620be42d941e18c6e209489d82392be202b20efc1830c3a0af44448839219a008c8bc8195033b010c55e894f15c501a60348195813a0d420c4c03515f9060e30e82bd111220e4866921f10761e0431b86c500c20ddcb82824d2652213c14591790ce65ff4240826d2f92077c111952b0e7a08220c0c0a702e1058e9df938e82af27b49df90b903fe01741d695ca826f2c1c00c8af48243048409acae915ca1944092c08100c104860218ae481fb0dd41289724817f296c3578ae327824efc10197cf00c102b637786f52e0a01849b396a1031623f4054c65301a206a424c40a590c2296c03a88e515ce4d3c5664075809a296a021c04315ce2a6c2178a5a80872a6c021803715bd010e52d877b042618bc29f80ba806f01a4435871510de01d4030804315ce186401b407580ea2a6c1bf82770f1501d603488730f6a21ac876886f0ffa1e14452804b14b501a603a8061014a5f2c8bc855115c62af432580a915ce01a4b1b8a5a81530294be586ef0ab2281c0648a9b00ea018445188a50039029611d80758c6e0e2403a80a5047a469402e93bf043a19a455e85c90bae4f042538ae115160a5c0f98a5a814b1bbc2ac80a480eb5f2c8bc855115c6017455e40698dde1564437807500c201a4571823d22f2029650380c906ea2a6a03ac86f0f4a1bbc2ac9705265219dc50380c904ea2a6a034c6cb00ba4efc85c8a5b2b9a17241d689ed0e5655e45458a9b0b4a2b82021c06915c61ff431b80a90b92172c57092931e92010c1098a5b00ea02948dc40a98ffa20a431b94211062084c1e68a5b0c3a01d432e80a5957a127c214849680d31ff403493bf12c6084a03ac637094e46e2034c62f0d961934034842d0a7a0b4412c812c80d31f6c31b86ef0ab22b74503805d21722af41e6935a80871ff431b84ab2372296a01bc6df159900c6255861b0c6e203c41c88590ac6159c331865d22ea100c0b180e504664cf200bc56f002d0066093801901fa007c5888b0d2bf6299a00cc019008618bc018831f04b61b2c326815705a210ac1be821d23025732018c0370061010e01b9737006100de00f8a931622299c29485a52bf601842e496468063007c5544019815a03f434f858f0afe1b1c05f85f709a200644cd899716b2316c31181f305a6094442d803700d249bc96882730466010c01880af024a1cbc17b89130ef21e643ca8181240e42ec394859928360ed4386858304f601d2034c2d303e6172434f87830f0a1e5c43082f3066243c48d18ce28087216c12882d303e6188c268869f0e461c4c39787710086048403482730f061dfc3f2843f21760d2c0c1852900ea16640f083b50e0d01d62d6820a80d3216c01880ae8087094416981f30c46) (ReplayFast.packedGroup 6 0x26023906f00ba3f9406c8109081204ac0b69077112a024466e8f690072056c0ea87670ed21dac39a91ed0e8600bc06183a520c60ff483994cf002a15ac004800b06464064834953302520c74765923d046e2f5a061c14f01de54a463f81f70112033c0618efe805f01747f28f6902b62254204814f1c9600bc0808113022a55a409482710306447c91e4109808e41bc832813520d241941f98108812308d41148090821301747f280d9025605b428b81310d6e1acc824816107260754811876712fe05d439a81091d9504c602e8fe5112a33747b4815b03aa04c43b5413580ba3f9406c804720de021c83b83f7026a056c7b4889519b9021e0b6805d010e3f9209ac04720de04ac02e8fe503aa1dac0b6805d1fca04c4043c6b7010e49d2098d077112a33747b48039139e005404840d981ce0364834412b829e01740bc81b927960d62023c05d09fe06dc023410981de04c2072c0df02c63b2a06cc0df01b203947658eff096e4d62077c14f01de0174084817720e5042602e80ef08e241d472590690af611dc23e90651dfe54a40de83ad20ba060c47a40ef829e003c0a7816700ba3f9483a855f0aa241a4029813481cb392c07280df01b2408c7658eff26b2534c227845d05210246077904880bb053c0d58fb3030241bc83a81b103663bfc0848f6920e601740c4906901f602140488105a3b63a2a048cf69020a41bc0af809102561d043aa818506860482042c0852de906262ad800e80bb41cc2b785591f663da4082906f02be3bfc83483ff01ba11f49bc93d10e721cfc21d87450f7612d40c4801f02560174b7a8195aa6e12520c4c2ef25fe01e42e941818302061e2b6907283071ad418a4181829e052c0d5818127ee3da20c0d3c91f66462c745812082f7392c1884007a0e60194003417982ce13b20bbc56b00c9058e06c95051dfd05362af90732b3a41a20a1c409137213c47c7817720ea392c05b8dbb1d9603ec07690691dfe11f4a9587390e9a536c1888f68826354ac77f412f88f204660d68efe81df0c7480c40d387ea0fec83283a520c503262b7907280df08fc03740bf88264eb2056c23900dd01c65e182ce803b22bc456818915f60a8454f8071003a0182038c651017e02b40308aff054201c454f40bf855e001a056cafb15fe0a8454f81890c322892003c2a1153e001c0308a8f05a6062434d8afb0c320dccbb840078ca206245478afb000e2bfa038caeb001e06241ba807105fe09fa03ec1d106ea43fa018d3cb015a012c018803500ba01f4437886b10e21f4c41491670e2a1c648ba80c9017e134c367861b1376562458283b301a6514417583cd0b92175c4188b0a81a713fc28797790311032691d8af2817f21ac38a8031006a45d45734031806a017403e8ad900962b3443787fd05521724435871522da2b3c367889f113610ec26980310aa209fc28794572a6e0bac0ee4031883618e443790cd0fb600c4242827f079a515a056c03500fa017431c8b1315b61a64aad8a668077010c52c4035806a1a8c01d86e4806b017403e843b2796029405685590a7642a447e850f006a07a43ff910304920764510809b0362283a056c6d300ba106c31c807d0c36062405f84ff019202b42b188130fa61f6c3fe844724d21d6c23f40c9817e1b4c0c493cb007601742a88ae9018a518205fd3cb0da6062402e80bf0aa23d44ae78ae8817f1b4c0c493cb0076017420d863900fa186c05680bf0086012c43787d30fb6085c22340bf8c7202fc3ea88430eb6299a05fc61b2b12032405f8b068193186cac483b30836111c03086d3031218e421d929303ce1724586979710722ba43ec926908fe0eac55481790a8502b69e5805d00fa186c639883b10721f3c866958900960ecc05f8b07015a4a4a05fc3b915b502b602e93cb18e620e4866804b0da60624069843b014a01f405f8e63015902fe2bf8581160e175cbbd40ada79601746398839219a012c30d973f049a299a01dc5f90dfe00ec371807d087641a4052c4c31dc6005a01dc6a30876029401d951901f6131c20a86b8807702b4052843b237e1a8c374862b017e031428b8bc11e0a5b6c52d805d00860af45838adb0d3a0ee401d902d1de602f424195d907ca409a05fc577015902f652e804315e902b621d84c3014b01f48534007800e4f0a03ec4a300bb4f2c03e8aca800f216438a90cd000d012e021800722ce012c03080a5015a0dd4529800722ce012c03080a5015a02f402e823d0de6078205ec04b00c202940039167015a07ac1ba83710dde2a5c0a180c8815b45e40f5819c814b001c38a8637014a02b48a186692ed1029605280ad86ea029c08c40a5809601840528471029e02f41c481c5277e11bc0e197ef0d6e04c2052d179009601840528ac9232a2c2a052c04b0c6e4664030800721da1a8c07780a50a3a134c0cb80ad03462a5cb458a86814b1bbc0a28071813a3d42025c00721da5c1433b8275009601d40388377025e2a5a03ac04314b501c61bb80a4800f01c405f80a700ea017400381e080eb01c40538074817f01c405f80c88287029c1d488fc81930b9431b93292f961bd4030837120d6001a05fc04314ae154c0648a5c80e318dc09080bf02320dd48cc80711076010c05e81430c32295c2a881892ba24cac52e41438cba5b3c0f840bda2f218dc8cc8ac52656)))) (q (q (ReplayFast.packedGroup 6 0x443d780c7058d011601a817f007e1344bbe880710e220248e2863710b900fe01a80cd0c564c84958853b000200fc5ba8b73167a0d3410080af16d100fe31592b1019a4c8401a853f008a00fc63a804d075e256201fd2b1006a14fc022853b000212ec0a3803f057a34ca01fc63d0c6e5f7cabc8d2e806b017c95880cd006a18ac99080170a7e0e2405c803f2e8e01fc8dd40b9954a02e455b4035a562005c29f812501a600d406884952a6e4a4c205803e819b033495880170a7e35ac1b3801f024a0e0c0698035048203440ca96d081a72ae40218a54819b0f6400f80a715c903266c28bf5007a354a063c55900f20e241a38313029e048c26b8331246e0432061c3650183007c0214055892a183c353833905ba49fc4dc82a480071a9c0b481b1036634d424a860f00060b740a593c124fe086c2df8054800712541ee86a709e6052417081ab000602dc07084990c12495205fc047002102e65888a6501fa2b1a035cbd905622dca010c01f00f200840c59357016101561a0806b00aa03b424c40af813a2d6a056c035158d01a6317806881370da400e4095956200c45784093991a153463540918b921fa2046c37f221d02261b68006807b00f40ff90b904b209741748d78810f064400740859ae600646c34083803e01b203dc29500f101be26e830a80d310a4034406da7962a4c548804314a1019e62d8b5919a609440bf809d00720544658875d19bd018e025804310de098452c92070822439202ec65100bd00a602e82dd0d564ac43658339112a4cb4188875f12e21f5c0fd8ff100520cac05c896903665b8402fc2c700a6004202ed2b10d960122029c061020e045a024d32d0622222a023cf23021d00fe04e80c0807b0e24066403985ba055a010c391004100be310805e802f15ac00b4015848e0b3a009c09d02c9002e2a78c608013143c04d4007800e00240728fe48013001c0048eff01ae3b2c06e906923b641ca004c00700c60354009906f00123e3c0058015035a024c9ac8fb320ea41cc22d953d20d25bd42ad939a802b001c00980091f1e002c7b481531d96038c83480c9035a3ecc745808d20e604fc9c996f50a3a0252003c007002641bc00a90690ab641d200ac0070ab2004c83780091f1e002c7b490750aba3f9483980fb010a04fc13e8158800f001c00a801320de00247c7800b007e3da200ac01320de00247c7800b1ed2040c0a9806707fe0fec20180d320d2418c83b80530332412409e87510f3a005491e8336802b543422a9072800f004c83780091f1e002c7b480070e9a4eda003c00b1ed200247c781530ed61f8400381d51fc9001e839800720d215bc00e4007802a001c7d94015802641bc00489d11f1d001e24f801320de001c83283f5025e12c425a8031035a1252003c01320de002c7b4801520e65bd40048f8f020654dc21d84611d9600bc2e982ef000e00e47d9803d0e5e559c08c403d80123e3c00593771ed100e6081954323c24e7a003c013000d00560048f8f001604fc7b4401380123e3c0058f6902a6004c2ac80151fca03641df800b002a13b427395a3007200547f280110b7649dc1128319203100e600980151fca03642ac80091f1e002c7b481530072012401e8eff00ba014c27384ed20d2011c83a872308fa1ce4afc91dd018e10ec15b90eb2045017600980151fca03642ac80091f1e002c7b481530072012402e94ce807b004c01e805d808e41a42b59072808f004c00a8fe501b215640048f8f00163da40a983f307f2419483183a5077e005400584e72a2a41ca01ec013002a3f9406c855900123e3c0058f6902a600e402494cf2a0a139a017c0091f1e002c6f18f68802b061c009c01300123e3c0058f69002a103c204906529b6418c834874f0f8a55b483a4015802641a40048f8f00163da408181530072012400a813d0ea21d3c3ce803d209200bc08d9019015a004407482310e4a0fcc8328f17028500f60048f8f00163da40a98039009201b435b801120ee03a420083d2805f0bbc0048f8f00163da40a980390092412491e806f002203a411887252abe1004831897320ed00560178fb3002641a47f280e700123e3c0058f690206054c00a84e720ea0534007801f027a1a9c28a874f02ea1f1c00892770b761adc0dd90771dfe100432d847d0969005600990691fca005400e402f9fca002c7b4819b002641a407380091f1e47c400ac55f20e9004e00992dd1fc9004e009802f1f6600247c7801520e500be7d9800b1ed2041483940138016004c96e80528027566c7f28013007a00bc765403d887600247c7800b1ed2040c0a9813d0e9e1f143a591ed1c96037cab380af1dfe02248398455089a1164831803d2b3206ec14885ba807b11c4246895320c9004e0099716805f5674839401380123e3c0058f690206054c3518e7d23ce567477180131d9611c40418efe8017002c7258138802b476c7658f3f0e9647b40aa808d0e8e4e4c21d851d0a85002e7f28e4b20ea002c2ae831120dd002e0bd81b7001241bc7c78fe502aa003c27d9073001641a49d2906307f600f2005c0091f1e01ec8374009829e01747f290750012157c2ae906920e641bc0b680be8013053c007804720de04ac0b6814f01de01747f281090812002435b85850d66021c824906320d205841c983f90ede408c22081751d95) (ReplayFast.packedGroup 6 0x76cb68405f80323102020cd6f09560af455186672d9e33fc2e496bb2a21002e130800b192d006e004801a806f034c55b403180261b2c2398346802700dc00f8313006e007c14d803700d2017c0188013008218bc29e81d100ce317c59f855101d5019e31b80bb16ba1544253807c808300dc01880690c6e017c009800900820ef403883af0aa201f459f403780d2017c0188067006d01c624e8c5e80cf017c018806900260024bac84c311e6238c033406980d2007c189803100e20dd4034801f00be07440098cf70aa2464c0f688710e32437c109853d008e1064096407180d2007c038829b190101c60c8806980621bbc009800900d20d0c0c983a715ca4464bac80a5013642a2034caa500be00c41ba80690aa2190c8c9886f10e21f6c38c8ae509a65d6455b9455079a459486d406980262b1a033c013015a2aaa02fc00900bd00c6004803100bf021c00e403180be4f2c0098067157200c4588406780be4f2cbac8ae880cb05bc0b395c112c9017e9e5801f2dbe017c0098009014207440048c9c80bf00249eb801f062626e4996405784a21b2431c84a7057a46e430e883b108a43b43c097210f6a20741a295e90836107c211839905b60b64b59874680930b1c02b801080872b94019c07515d1004e021804901061a9c29e80090d960c4c1a382dd0672136c26c801300a21b8c99692ab00663934188851b023e1f5c92780cf065604447f8405186720b7435386cb263207241658435065618ac3ef80768093010c014808280870bbc00f805f05de005eb508016801b0af430e863704a20a04011877b272250a4aeb808f0ba2081c1ca87330731002e06081e500160dbc00580c306cd002e021800b06e20122005c04306ca0024005800d05ba0ce4b56812323d617241018023109e0012021c05100860db2028c05106ea019c64c4043814e002e028800b0c6e354400483651a86010c0328c7c80a3014436982bd0dde094c02180b100ce03ca028c6d30319002e005836d00a2029c6a8405180160db402180510dde074a028c04300160af403880f280170024126825104960af430e80c3000a01a403c805118fa02d400540698012323c36584a7095631940348c5480f31abc0b8803d18f9012606186cb00920d9a038c36d00cf0dc4368804906dd01969c88206804b18d4abd802480c721c4c04404d8ca20132027c2ef002d012e315804b2a6e079a025c5d70b8a51f489f403f8b9643943f1804e801724fc04e800b06bd00d600e8009a796002200bc367000d00260258009007e005c28e8035026e00fc03a803f15c9012e28787e903d205cc28780a300c900fe00b801e80430dd41bb8004802f00a400b932d0ada1ffc031804b00524cb42b6803f002e5e94004851d0ab201e403d835900424c849ab8d95037653dc17a821111cd018e025932d09fe00fc01480172f4a1a9c00480350d9600ec02f8b0305ba2adc956855315ca2b1c1a788c6809700fc025806300be010c4728a5280c700a4996856d2f4a018c1b293571b2a5484273406380524cb42b6801700cd012e014932d0ada005cbd285590686018c02580d280c700fc014932d0ada005c01a80630686019e2ac804b8ffe01e201fc029002e5e94004803500962c1c5338ab915b61a741dc84d100be2c4401f82bd01a2467400882f501c24c8455482510cae089c3f6811d09c201c427f92a88097019c0258009006a15640578079169231dc64d80ab0122259a057c0292f4a5d6c1b293571b2a0e0c0d78065058e57b4a908dfc80cf012cbd288e918b5012ebd280090a3a00d42ac86cb068601e40258b5919b6188c0338126809715641a18079001200d40258b752cba0514596404b883a14446998d8706f2590a01fc03101a500ee01d8ad68013002414e853b108e00a41b34009801200d42ac8d69007e323457a801f00f25e945c58cd304a200046b9869d07722bd415e83292c4633fc3c1805b0fca14d46b7400980120a7401fc03f003e011605e8af0807f0a7401497a52eb60d949ab8d95002e0e0c0c581af0266017c16380db29ee37f2004c0350ab200fc1ba804500525e9429d80170002012c1308a5d16a20ee403c89ef0ffe07a43f481d902d600240d9907a8097011401480170a765e9401f80350ab2012c6688ab10046024403c404b805227bc29d80012f4a15643bd8d6515e20ee403c80ab0ffe07a43f4936303b205ac7694045806a0e6c00f8aed15e256040258ab110de000490390e50122048201fc03f0736007c54e403f8ab200a429d8a9d00f2322c0a28080806b00fc01a80cd015e049a01fc0cd006a02bc022803f006a03343159321256214fc16380b9016600440d282b30cb20012059c0b9019a0b1c022803f006a18ac99092b10a7e02cc00881a505624bf400240b9858e4ac429d80c6808b4ac429d804501720812063c0db002102e606680af0069011601f8035019a18ac99092b10a7e01145a48b592cba2cb4057c62b264215640a28078808b00fc01a8d6b019a18ac99092b10a7e1b2c0228b57168e59745948b7f068e13542d183010245011601f80cd0c564c84958853f008a2ce420e8b3f015e48ec59d809d0103020400240afa56214fc59c8637100a201c4fb887109462cec03fc05b013a05c44f98004808b00fc01a80cd0c564c84958853f0d9601141ba82452c9e)) (q (ReplayFast.packedGroup 6 0xea005c2c700610016002800786860022002d3cb001e05f400686990db2001c42c919b219a002c0029367002a156401082c7002200bc0234005802a00346458ca509a205042a7804518d232048ca80048017003400a86990ab21b6442c90cd000e003c0be86cf074e00646528005236a35ec01c800a8033003434c86d910b243349b380150ab200b400d400f801a1a6400783a700324f2c36c8859219a00140c98fbe8037049c9948be2800b00149948ca48033003c1d3800d002a156434c86510db2216486696a1194a46d46bd803d1901003e00680150d32006c268801d09a2003400a86990db221648cd93152bea179c00c80150ab24324053800e803b1b6442c919b262a05042a78c692192329200dcc8b014e34f200cc0a70419005600993cb00062b92009c0a70011003e0068cf71a8e509469e400d80320094024800f003a008c0068015013e029c009400d8ca20064024800d004200aa00cc01d0a1e4cb400f8022801b0124007800d0036154c9e58014801b012400790c9002a007402d800d0d5e029c009809d0032095401485e30045012600e84d30d9e073c011402b858e00ac81f403180620042022c54f006a01cc43598088087156400f8313000501060538002807f0c4c07f40378042391201ad1670e2a0a7a018c1a100d500be06290ad07c600bc7fd80310332429c2ad90b08063235409d925a805f235409d82870d71000e00180b0805b000cbaf402b80062caa014c00317f1009e001836c804b000c6bf402380062c3a010c0030a8900760018d5a8037000c687401980062ff200ac0031b21004e0018ca2801f000c6b8400d8006362a005c00306d5002604480038006002412d800d06ca0142004c00d00060d94046400380060e240044003801a1a9c00186cb001e00240d982d705ba1f5c19c932723d6031407c82a509f5002600a814f000700240078f1727ae004c001801902d206ac05b8065001500660098015a8120032001c0030027003c00a800927ae00340d981b500aa003c00686a70d960b5c00781af001654e4013802b002601bc006400b80124f2c0098877033e002a001c00f00123c5c9eb800d0006502200ac00f001203ec9ec8f1727ae34d48c492dd001a0b743eb94090656078c7f883890fbe087a007c015001e042ca7b8018802b005400780310019005604b800c801f006c007800b002a3a1a00dc00f216e003435386cb05f9003e008800d0d4e002c00980090d960084a82801b0046476c00e802503a207341c98b8f1ac2287400782b902fe3ba47dc80071f5e2e7c0e082fb05c23eda012c01b001600740098fa702fe036c32880131ae60dd4012401d8012006c5a382b1000a002c64981d1003a00961c48fe8803b0024010801b168e0ac4002800b19260744a828371071a0a8c0df831d1fad006e00e800b057a006c0e88fa6803b008400e800d23b600a200ec01d0041008e014800c803b541400e401b80260024b868b8516824f2c00d401d801a002c00e8e2117260c0c003401d857a0adc004801d000a2d0425384ab16765a7c59c401d857a002c009817f040a007425384ab16be5a7c5a840218042002c00680131d0e0a141818b2501320e4c7d3817f07120812010c00b0012008415e8c9303a20a14006800b1d0e0c241334021801a002c5a382b7000a3a1c1428303071211b200ec01300122e1415e8d6080370024005800f17220d3404e8b60802b582407a80150c5e2034360818f00350066996800d803e002e02e800b14b6002c0098a5d001200740058a59001a13442a7800b014e02a4529825f09ca201c437886b2d9614843c790ed14ae17d4a4e806d029e027416e8339065601840658a64801b299c005c00b002600b454c801915b6002400e8ad7113e226c86486511576003403040198076002e005862f0d461b9c00c80a700862b941c2812480330d9c1448120801b0dcc02b400b8016004c57882bd00160064012802f001a004c0108c792192323431b97891072433403f402180160064012802f001a43243bd84ab0c3a1a8c0098d41004235a431580232f1218d4020402384a220ec3c086ad03de16a40a78326801b004c62890c904a2334c1178637004653ec00685c90efe333c0ed913e805f002c0098094804b004c0048ccd190e35843bd93cb1ac500660058019070a004c102401980160062010c03f1ade4cc42e496110bda20fa00cc0130089002e009800900161a8c00c83810a86022a00cc00b014e010a005c03709a200d401080190c3e153cbbf8805100e481c4388375236a05c4025800b134e00ba00cc0490042006401a80370c5210742688013009a32146058c9b009632940128067049a201400291cf013a024a026c049004200d401b82510032004c02685ab0096021402f80f10191013600c84d1004a013c62340258c52107436382bd004a311402c8d850a42019c4024021806a012401b802115d200dc01a8021009218a455480090026150c19c81231622018402982c701ed008626886cb0c3e153cbbf83750042201c01c80628093004c00486cb0d461944026804f00920d1c19c928702ba490c3158434809b194416380be805f1344bbf88030fd620143e9854f0d3a48341dc802f2cf226bc4a484e8806f00dc0268ab680cf1e143e982ef095627dc22185ef0c6618d41d98879173a) (q (ReplayFast.packedGroup 3 0x1a9c00085592796000c287931a80030004053837f01fe007a000c027003e4c9c000800b27961564001814f003e0b74353833926321aecad580052cc6001c161400b80161b3c01b400b803e0c44996400783c6001c19640098002004c004944d0065001e003838906fe0202002c041034d0006004800b00021564002804115ad0006007800504fe00140068001219233ac3288bd90a9a19b45b9400f801e001413f8d330022029c63a40118002153c002800d045600d4675886b013a071c5ec400f800a346a000c00f000a0002007c005001e34cc005c0050ca2002a007c005001e002c1c4803f002d003e00286ef0086) (ReplayFast.packedGroup 0 0x9003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32934 : (runProg 6 (evenMask 217) (s32934,get4 s32934 0) p32934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h86 h91 h96 h106 h111 h120 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7502 u30 30),(R u1 Z4 1)⟩,⟨(R Z916 u86 86),(R Z4619 u43 43),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1837 4),Z5312,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z6334 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3982 u78 78),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z171 68)⟩,⟨Z1143,(R Z4783 u78 78),Z1143,Z1143⟩,⟨Z1992,(R (R Z5555 u43 43) u120 120),Z1992,Z1992⟩,⟨(R u121 Z2932 121),(R Z6728 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R Z4181 u86 86),Z387,Z387⟩,⟨Z1325,(R Z4889 u78 78),Z1325,Z1325⟩,⟨(R (R Z2263 u43 43) u60 60),Z5732,(R (R Z2263 u43 43) u60 60),(R (R Z2263 u43 43) u60 60)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7001,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z618,(R Z4478 u43 43),Z618,Z618⟩,⟨(R u91 Z1592 91),(R (R Z5163 u43 43) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5849 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,Z7191,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7643 u30 30),(R u65 Z24 65)⟩,⟨Z970,Z4670,Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z5375 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6462,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,(R (R Z4012 u78 78) u106 106),(R (R (R Z7831 u64 64) u111 111) u128 128),Z225⟩,⟨Z1175,(R Z4820 u78 78),Z1175,Z1175⟩,⟨Z2032,Z5580,Z2032,Z2032⟩,⟨(R u57 Z2956 57),(R Z6783 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z450,Z4246,Z450,Z450⟩,⟨(R u91 Z1379 91),(R Z5065 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2316 u46 46),(R Z5763 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4517 u43 43),Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5189 u86 86) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z5981,Z2607,Z2607⟩,⟨Z3591,(R Z7297 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z4707,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z5407,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z6550 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4033 u78 78) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1202 32),(R Z4852 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2071,(R Z5672 u43 43),Z2071,Z2071⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z6840 u30 30),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),Z4293,(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R u124 Z1436 124),(R Z5108 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2395 u106 106),(R Z5795 u43 43),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3412,Z7077,Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4559 u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1750,Z5251,Z1750,Z1750⟩,⟨(R Z2660 u123 123),(R (R Z6098 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3642,(R (R Z7397 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R (R Z7745 u30 30) u111 111),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z4762 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5534,Z1968,Z1968⟩,⟨Z2882,(R (R Z6670 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z346 4),(R Z4144 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R (R Z4870 u43 43) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),(R Z5704 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3203,(R (R Z6883 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z563 4),(R Z4388 u43 43),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R Z5141 u86 86),Z1498,Z1498⟩,⟨Z2472,(R Z5819 u120 120),Z2472,Z2472⟩,⟨Z3455,(R Z7131 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z833,(R Z4590 u43 43),Z833,Z833⟩,⟨Z1805,(R Z5280 u43 43),Z1805,Z1805⟩,⟨(R Z2715 u120 120),Z6206,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3691,(R (R Z7449 u30 30) u46 46),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R (R Z7538 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),Z4626,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),(R Z5336 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6350,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R Z3988 u78 78),(R (R Z7802 u64 64) u128 128),Z175⟩,⟨Z1152,(R (R Z4789 u78 78) u106 106),Z1152,Z1152⟩,⟨Z2007,Z5561,Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R Z6738 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4190,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z4894 u78 78) u120 120),Z1331,Z1331⟩,⟨(R (R Z2267 u43 43) u60 60),Z5742,(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,⟨Z3318,(R Z7012 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R Z625 u15 15),Z4489,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5168 u86 86) u120 120),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5862,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R (R Z7237 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7662,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z4677 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R Z5382 u43 43),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),Z6474,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z244,(R Z4017 u78 78),(R (R (R Z7841 u64 64) u111 111) u128 128),Z244⟩,⟨Z1179,(R Z4825 u78 78),Z1179,Z1179⟩,⟨Z2042,(R Z5654 u43 43),Z2042,Z2042⟩,⟨(R u121 Z2977 121),Z6794,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z461,Z4265,Z461,Z461⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5069 u86 86) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2321,(R (R Z5770 u106 106) u120 120),Z2321,Z2321⟩,⟨Z3359,(R (R Z7052 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4522,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5203,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6002,Z2611,Z2611⟩,⟨Z3596,Z7334,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4718 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),Z5417,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4044 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4857 u78 78),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5678 u43 43),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6845 u30 30) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4299 u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1471 u30 30),(R Z5114 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5800 u43 43),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3422,(R Z7085 u30 30),Z3422,Z3422⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4566 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1763 u106 106),Z5261,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6114,Z2666,Z2666⟩,⟨Z3649,(R (R Z7422 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1088,(R Z4768 u78 78),Z1088,Z1088⟩,⟨Z1973,(R Z5538 u120 120),Z1973,Z1973⟩,⟨(R u57 Z2914 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4154 u43 43) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4875 u43 43) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2161 u46 46),(R Z5710 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3207 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5148 u43 43) u86 86) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5827,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R Z4596 u43 43),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5288 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6234,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3708,(R (R Z7460 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),(R Z4634 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),(R Z5354 u43 43),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6374,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4003 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1158,(R (R Z4795 u78 78) u120 120),Z1158,Z1158⟩,⟨Z2016,Z5567,Z2016,Z2016⟩,⟨(R u121 Z2944 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4213 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R (R Z4900 u78 78) u120 120),Z1339,Z1339⟩,⟨Z2275,(R Z5749 u120 120),Z2275,Z2275⟩,⟨Z3323,(R (R Z7021 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z640 79),(R Z4498 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1614 32),(R Z5177 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,(R Z5871 u120 120),Z2576,Z2576⟩,⟨Z3543,(R (R Z7264 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R (R Z7666 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4690,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z5388 u43 43),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6489 u64 64) u128 128),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z251,(R Z4024 u78 78),(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),Z251⟩,⟨(R u32 Z1184 32),(R Z4841 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2052,Z5662,Z2052,Z2052⟩,⟨(R (R (R Z3024 u27 27) u43 43) u60 60),Z6820,(R (R (R Z3024 u27 27) u43 43) u60 60),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4275 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,(R Z5082 u86 86),Z1394,Z1394⟩,⟨(R Z2344 u111 111),(R Z5782 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3376,(R Z7064 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z736 79),(R Z4540 u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1706,Z5227,Z1706,Z1706⟩,⟨Z2634,Z6022,Z2634,Z2634⟩,⟨Z3615,(R (R Z7358 u30 30) u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3856,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4752 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1955,Z5524,Z1955,Z1955⟩,⟨(R u117 Z2847 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4048 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1235,(R (R Z4861 u78 78) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5683 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,Z4373,Z546,Z546⟩,⟨Z1475,(R Z5130 u86 86),Z1475,Z1475⟩,⟨Z2409,(R Z5805 u43 43),Z2409,Z2409⟩,⟨Z3428,(R Z7108 u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4574 u106 106) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1788,(R (R Z5268 u43 43) u106 106),Z1788,Z1788⟩,⟨Z2679,(R Z6154 u46 46),Z2679,Z2679⟩,⟨Z3674,Z7428,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),(R (R Z4774 u78 78) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z5544 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2919 57),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4162 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z4879 u78 78) u120 120),Z1302,Z1302⟩,⟨Z2224,(R Z5718 u43 43),Z2224,Z2224⟩,⟨Z3228,(R (R Z6970 u64 64) u128 128),Z3228,Z3228⟩⟩,⟨⟨(R u68 Z586 68),(R Z4408 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R (R Z5152 u86 86) u106 106),Z1553,Z1553⟩,⟨Z2498,(R Z5833 u120 120),Z2498,Z2498⟩,⟨Z3477,(R (R Z7157 u64 64) u128 128),Z3477,Z3477⟩⟩,⟨⟨Z879,(R Z4604 u43 43),Z879,Z879⟩,⟨(R u4 Z1822 4),Z5298,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3715,Z7472,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z956,Z4652,Z956,Z956⟩,⟨Z1871,(R Z5369 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z6418,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4008 u78 78),(R (R Z7822 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z4816 u78 78) u106 106),Z1163,Z1163⟩,⟨(R Z2027 u111 111),Z5575,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2952 57),Z6773,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4220 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1372 91),(R Z5061 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u124 Z2287 124),(R (R Z5756 u43 43) u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3337,(R (R Z7031 u46 46) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R Z650 u78 78),Z4510,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5182 u86 86),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3568,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4695 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z5396,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4029 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u32 Z1193 32),(R Z4848 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2060,(R Z5667 u106 106),Z2060,Z2060⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z6825 u46 46),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4282,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5103 u86 86),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2376,(R Z5790 u43 43),Z2376,Z2376⟩,⟨Z3385,Z7071,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4553 u43 43) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1729,Z5234,Z1729,Z1729⟩,⟨Z2645,Z6054,Z2645,Z2645⟩,⟨Z3629,(R (R Z7387 u64 64) u128 128),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3873,(R Z7733 u30 30),(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,(R Z5528 u120 120),Z1964,Z1964⟩,⟨Z2869,(R (R Z6650 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z339 4),(R Z4133 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R (R Z4866 u78 78) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6877 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4384 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,(R Z5137 u86 86),Z1487,Z1487⟩,⟨Z2454,(R Z5810 u43 43),Z2454,Z2454⟩,⟨Z3446,(R (R Z7117 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z793 79),(R Z4586 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R (R Z5273 u106 106) u120 120),Z1797,Z1797⟩,⟨(R u124 Z2700 124),(R (R Z6168 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3680,(R Z7444 u30 30),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3977 u78 78) u86 86),(R Z7773 u111 111),(R u68 Z167 68)⟩,⟨Z1131,(R Z4778 u78 78),Z1131,Z1131⟩,⟨Z1984,(R Z5551 u43 43),Z1984,Z1984⟩,⟨(R u57 Z2926 57),Z6716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4169 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1314 u30 30),(R Z4884 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2239 u123 123),(R Z5723 u43 43),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3234 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4473 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R (R Z5158 u43 43) u86 86),Z1568,Z1568⟩,⟨(R (R Z2504 u111 111) u128 128),Z5842,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3501,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R Z911 u86 86),(R Z4614 u43 43),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),Z5305,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),(R Z6310 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R (R Z7483 u46 46) u111 111),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R (R Z7511 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z917,(R Z4620 u43 43),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z5331 u43 43),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6338 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3983 u78 78),Z7797,(R u68 Z172 68)⟩,⟨Z1146,(R Z4785 u78 78),Z1146,Z1146⟩,⟨Z1995,(R Z5557 u43 43),Z1995,Z1995⟩,⟨(R u121 Z2933 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z4890 u78 78) u120 120),Z1326,Z1326⟩,⟨(R Z2264 u43 43),Z5733,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7003,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z619,(R Z4480 u43 43),Z619,Z619⟩,⟨(R u79 Z1593 79),(R (R Z5164 u43 43) u86 86),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5852,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3530,Z7197,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4673,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1887 53),(R Z5376 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),Z6466,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,(R (R Z4013 u43 43) u78 78),(R (R Z7832 u64 64) u128 128),Z228⟩,⟨Z1176,(R Z4821 u78 78),Z1176,Z1176⟩,⟨Z2033,(R Z5582 u120 120),Z2033,Z2033⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6787,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z453,Z4250,Z453,Z453⟩,⟨(R u91 Z1381 91),(R Z5066 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2318 u46 46),(R (R Z5764 u106 106) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3353,Z7042,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4518 u43 43),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1680,(R Z5199 u43 43),Z1680,Z1680⟩,⟨Z2608,Z5982,Z2608,Z2608⟩,⟨Z3593,Z7301,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z4708,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z5408 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4034 u78 78) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1205,(R Z4853 u78 78),Z1205,Z1205⟩,⟨(R Z2077 u120 120),(R Z5673 u43 43),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6842 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),Z4294,(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨Z1447,(R Z5109 u86 86),Z1447,Z1447⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5796 u43 43),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3413,(R Z7078 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4562 u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1760 u106 106),(R Z5254 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2661 u123 123),(R (R Z6100 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3644,(R (R Z7410 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R Z1070 u86 86),(R (R Z4763 u78 78) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1970,Z5535,Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R (R Z6671 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4149 u86 86) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z4871 u43 43) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2158 u46 46),Z5707,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3204,(R (R Z6900 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z564 4),Z4389,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R Z5142 u86 86),Z1499,Z1499⟩,⟨(R (R Z2475 u46 46) u64 64),Z5822,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,(R Z7132 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z4591 u43 43),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R (R Z5281 u43 43) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z6218 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3692,(R (R Z7450 u30 30) u111 111),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7542 u46 46),(R u1 Z9 1)⟩,⟨(R Z942 u27 27),Z4628,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1854 68),Z5339,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6354,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3993 u78 78),(R Z7805 u111 111),(R u1 Z176 1)⟩,⟨Z1153,(R (R Z4790 u43 43) u78 78),Z1153,Z1153⟩,⟨Z2009,(R Z5562 u120 120),Z2009,Z2009⟩,⟨(R u121 Z2941 121),Z6740,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R Z4896 u78 78),Z1336,Z1336⟩,⟨(R Z2268 u60 60),(R Z5743 u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3319,(R Z7013 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z637 79),Z4490,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5171 u86 86),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5864 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,(R (R Z7247 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7663 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4678 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5383 u43 43),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R Z6477 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z248,(R Z4020 u78 78),(R (R Z7842 u64 64) u128 128),Z248⟩,⟨Z1180,(R Z4838 u78 78),Z1180,Z1180⟩,⟨Z2044,Z5655,Z2044,Z2044⟩,⟨(R u121 Z2979 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z462,Z4266,Z462,Z462⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5071 u86 86),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2328,(R Z5773 u106 106),Z2328,Z2328⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z732 79),Z4526,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1698 65),(R Z5204 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6006,Z2613,Z2613⟩,⟨Z3611,(R Z7339 u46 46),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R (R Z7704 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4729,Z1023,Z1023⟩,⟨(R Z1950 u46 46),Z5521,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2844 117),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4045 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4858 u78 78),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5679 u43 43),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4305,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1472 u30 30),(R Z5127 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5801 u43 43),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3424,(R (R Z7094 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4569 u106 106),Z758,Z758⟩,⟨(R Z1764 u106 106),(R Z5264 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z6122,Z2667,Z2667⟩,⟨Z3651,(R Z7424 u30 30),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R (R Z7759 u30 30) u46 46),(R u68 Z160 68)⟩,⟨(R Z1097 u30 30),(R Z4770 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,Z5541,Z1974,Z1974⟩,⟨(R u57 Z2916 57),(R (R Z6690 u46 46) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4156 u43 43) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z4876 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),(R (R Z5713 u106 106) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3208 u128 128),Z6934,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4404,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5149 u86 86) u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2491,(R Z5828 u120 120),Z2491,Z2491⟩,⟨Z3471,(R (R Z7144 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),(R Z4598 u43 43),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5291,Z1816,Z1816⟩,⟨(R u53 Z2726 53),Z6246,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3710,Z7461,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R (R Z7566 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z950,Z4641,Z950,Z950⟩,⟨(R u68 Z1862 68),Z5355,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z6386 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4004 u78 78),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z202 65)⟩,⟨Z1160,(R Z4798 u78 78),Z1160,Z1160⟩,⟨(R Z2024 u111 111),(R Z5568 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z6763 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4214 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1368 91),(R Z4903 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u124 Z2276 124),(R (R Z5753 u43 43) u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3327,(R Z7023 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z641 79),Z4505,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1623 32),(R Z5178 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,Z5954,Z2581,Z2581⟩,⟨Z3547,(R Z7268 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R Z7669 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),(R Z5389 u43 43),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2806,(R (R Z6490 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z254,(R Z4025 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),Z254⟩,⟨Z1186,(R Z4842 u78 78),Z1186,Z1186⟩,⟨Z2053,(R (R Z5663 u43 43) u106 106),Z2053,Z2053⟩,⟨(R u124 Z3092 124),Z6821,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4278 u43 43),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1405 32),(R Z5083 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2345 u111 111),(R (R Z5785 u106 106) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3378,(R (R Z7067 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z737 79),Z4550,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨Z2635,(R (R Z6026 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3617,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4754 u78 78) u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1959,Z5525,Z1959,Z1959⟩,⟨(R u117 Z2848 117),Z6634,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z330,(R Z4122 u86 86),Z330,Z330⟩,⟨(R u57 Z1242 57),(R (R Z4862 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z5686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3158,(R (R Z6862 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),Z4374,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R Z5131 u86 86),Z1476,Z1476⟩,⟨Z2415,(R Z5806 u43 43),Z2415,Z2415⟩,⟨Z3430,Z7109,Z3430,Z3430⟩⟩,⟨⟨(R u32 Z777 32),(R Z4581 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1789 u43 43),(R Z5269 u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2691 u60 60),(R Z6158 u111 111),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3675,(R Z7430 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R (R Z4775 u43 43) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1979,(R Z5546 u106 106),Z1979,Z1979⟩,⟨(R u57 Z2920 57),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4165 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),(R Z4881 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2230,(R Z5719 u43 43),Z2230,Z2230⟩,⟨Z3230,Z6974,Z3230,Z3230⟩⟩,⟨⟨(R u68 Z587 68),Z4413,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1555 32),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5834 u120 120),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3481,(R (R Z7162 u64 64) u128 128),Z3481,Z3481⟩⟩,⟨⟨Z882,(R (R Z4606 u43 43) u120 120),Z882,Z882⟩,⟨(R u4 Z1825 4),(R Z5299 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6294,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3725,(R (R Z7473 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7615 u111 111),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),Z4653,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1874 53),Z5372,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z6434 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4009 u78 78) u106 106),(R (R Z7827 u46 46) u111 111),(R u65 Z212 65)⟩,⟨Z1164,(R (R Z4817 u43 43) u78 78),Z1164,Z1164⟩,⟨(R Z2028 u111 111),Z5576,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2953 57),(R Z6775 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨(R u91 Z1373 91),(R Z5062 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2290 u106 106),(R (R (R Z5757 u43 43) u106 106) u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3339,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z653,Z4511,Z653,Z653⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5183 u86 86) u120 120),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2599,Z5970,Z2599,Z2599⟩,⟨Z3570,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R Z7678 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4696 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5401,Z1924,Z1924⟩,⟨(R u53 Z2810 53),(R Z6534 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4030 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1195,(R (R Z4849 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2061,(R (R Z5668 u106 106) u120 120),Z2061,Z2061⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z6828 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨Z493,Z4286,Z493,Z493⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5104 u86 86),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2377,(R Z5791 u43 43),Z2377,Z2377⟩,⟨Z3386,(R Z7072 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4554 u43 43) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,Z5247,Z1734,Z1734⟩,⟨Z2646,Z6077,Z2646,Z2646⟩,⟨Z3633,(R (R Z7392 u46 46) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3874,(R Z7739 u30 30),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4759 u43 43) u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z5531,Z1965,Z1965⟩,⟨Z2878,(R (R Z6652 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R Z4134 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R (R Z4867 u78 78) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z5697,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6878 u46 46) u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4385 u43 43),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R (R Z5138 u86 86) u106 106),Z1495,Z1495⟩,⟨Z2459,(R (R Z5812 u43 43) u120 120),Z2459,Z2459⟩,⟨Z3451,(R (R Z7127 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4587 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1799,(R Z5276 u106 106),Z1799,Z1799⟩,⟨(R u124 Z2701 124),Z6174,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3684,(R Z7445 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3978 u78 78) u86 86),(R (R Z7775 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1134,(R Z4779 u78 78),Z1134,Z1134⟩,⟨Z1985,(R Z5552 u43 43),Z1985,Z1985⟩,⟨(R u57 Z2927 57),Z6719,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4170 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,(R (R Z4885 u78 78) u120 120),Z1315,Z1315⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5724 u43 43),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R Z3235 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z595,(R Z4474 u106 106),Z595,Z595⟩,⟨(R (R Z1579 u15 15) u27 27),(R (R Z5159 u43 43) u86 86),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5843 u120 120),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3503,(R (R Z7172 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R Z913 u86 86),(R Z4616 u43 43),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z5306,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z6322,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3730,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z7522 u30 30),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),Z4622,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z5333,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6342,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3984 u78 78),(R Z7799 u46 46),(R u68 Z173 68)⟩,⟨Z1150,(R Z4787 u78 78),Z1150,Z1150⟩,⟨Z1998,(R Z5558 u43 43),Z1998,Z1998⟩,⟨(R u121 Z2934 121),Z6733,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4186 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z4892 u78 78),Z1329,Z1329⟩,⟨(R (R Z2265 u43 43) u60 60),Z5737,(R (R Z2265 u43 43) u60 60),(R (R Z2265 u43 43) u60 60)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7009,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R Z620 u15 15),Z4481,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1594,(R Z5165 u86 86),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5856,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3531,(R (R Z7201 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R (R Z7659 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R (R Z5378 u106 106) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z6469,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z236,(R (R Z4015 u43 43) u78 78),(R (R Z7837 u46 46) u111 111),Z236⟩,⟨Z1177,(R (R Z4822 u78 78) u120 120),Z1177,Z1177⟩,⟨Z2035,(R Z5583 u120 120),Z2035,Z2035⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6789 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z456,Z4251,Z456,Z456⟩,⟨(R u91 Z1384 91),(R Z5067 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2319 u46 46),(R Z5766 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3355,(R Z7043 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4519 u43 43),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z5990 u30 30),Z2609,Z2609⟩,⟨Z3594,(R Z7303 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4713 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1946 u46 46),Z5411,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,(R (R Z4036 u78 78) u120 120),Z304,Z304⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4854 u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2078,(R Z5675 u43 43),Z2078,Z2078⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z523,(R Z4297 u120 120),Z523,Z523⟩,⟨(R Z1469 u30 30),(R Z5110 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5797 u43 43),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3415,(R (R Z7081 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4564 u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1761,Z5257,Z1761,Z1761⟩,⟨(R Z2663 u123 123),Z6106,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1079,(R (R (R Z4764 u78 78) u86 86) u120 120),Z1079,Z1079⟩,⟨Z1971,Z5536,Z1971,Z1971⟩,⟨(R Z2884 u64 64),(R Z6674 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4150 u86 86) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4872 u43 43) u78 78) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2159 u46 46),(R (R Z5708 u43 43) u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3205 u128 128),(R Z6907 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4397,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,(R (R Z5144 u86 86) u120 120),Z1533,Z1533⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5824 u120 120),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3458,(R (R Z7133 u30 30) u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R Z4592 u43 43),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R Z5283 u43 43),Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z6226,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R (R Z7556 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u91 Z945 91),Z4629,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),Z5352,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z6362 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3996 u78 78),(R (R Z7807 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1154,(R Z4791 u78 78),Z1154,Z1154⟩,⟨Z2010,Z5565,Z2010,Z2010⟩,⟨(R u121 Z2942 121),Z6742,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R Z4897 u78 78),Z1337,Z1337⟩,⟨Z2273,Z5746,Z2273,Z2273⟩,⟨Z3321,(R (R Z7015 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z638 79),Z4493,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1611 32),(R Z5172 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5865 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R (R Z7253 u30 30) u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7664 u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4685,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z5385 u43 43),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R Z6478 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z249,(R Z4021 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),Z249⟩,⟨Z1181,(R (R Z4839 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2046,Z5657,Z2046,Z2046⟩,⟨(R u121 Z2981 121),(R Z6808 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z464,Z4270,Z464,Z464⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5072 u86 86),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2330,(R Z5778 u106 106),Z2330,Z2330⟩,⟨Z3373,(R Z7058 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z733 79),Z4530,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1700 65),Z5207,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,(R Z6014 u46 46),Z2622,Z2622⟩,⟨Z3613,(R (R Z7342 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),Z4730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,(R Z5522 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2845 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4046 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4859 u43 43) u78 78) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z5680,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6853 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4306,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1473,(R (R Z5128 u86 86) u106 106),Z1473,Z1473⟩,⟨Z2403,(R Z5802 u43 43),Z2403,Z2403⟩,⟨Z3425,(R Z7097 u30 30),Z3425,Z3425⟩⟩,⟨⟨(R u32 Z770 32),(R Z4570 u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨Z2672,(R Z6130 u30 30),Z2672,Z2672⟩,⟨Z3671,Z7426,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R (R Z7760 u30 30) u111 111),(R u68 Z161 68)⟩,⟨(R Z1098 u30 30),(R Z4772 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,(R (R Z5542 u43 43) u106 106),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4157 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z4877 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z5716 u106 106),Z2217,Z2217⟩,⟨Z3209,(R (R Z6945 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z581 68),(R Z4405 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5150 u86 86) u106 106),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2493,Z5830,Z2493,Z2493⟩,⟨Z3472,(R Z7148 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z859,(R Z4601 u43 43),Z859,Z859⟩,⟨Z1817,(R Z5294 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R Z6254 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3712,Z7466,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R (R Z7577 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z952 91),Z4646,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1863 68),(R Z5364 u43 43),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z6394,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),(R Z4005 u78 78),(R (R Z7817 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1161,(R Z4814 u78 78),Z1161,Z1161⟩,⟨(R Z2025 u111 111),Z5571,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2946,Z6767,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),(R Z4218 u43 43),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),(R Z5057 u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u124 Z2278 124),(R (R Z5754 u43 43) u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3331,(R (R Z7026 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z644,Z4506,Z644,Z644⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5179 u86 86) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2582,Z5958,Z2582,Z2582⟩,⟨Z3563,(R (R Z7277 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z7671,Z35⟩,⟨(R u4 Z990 4),(R Z4693 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z5390,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4026 u78 78),(R (R (R Z7852 u64 64) u111 111) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1189,(R Z4843 u78 78),Z1189,Z1189⟩,⟨Z2055,(R Z5664 u106 106),Z2055,Z2055⟩,⟨(R u124 Z3094 124),Z6822,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4280 u43 43),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1406 32),(R (R Z5084 u86 86) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2346,(R Z5788 u106 106),Z2346,Z2346⟩,⟨Z3382,Z7068,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z739 79),Z4551,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1720,Z5230,Z1720,Z1720⟩,⟨Z2637,Z6034,Z2637,Z2637⟩,⟨Z3619,(R (R Z7369 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4756 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z5526,Z1961,Z1961⟩,⟨(R Z2857 u120 120),(R Z6638 u46 46),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z334,(R Z4125 u86 86),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z4863 u78 78) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z5687,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6868 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4378,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1479,(R Z5132 u86 86),Z1479,Z1479⟩,⟨(R (R Z2423 u15 15) u43 43),(R (R Z5807 u43 43) u120 120),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3441,(R Z7114 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R Z780 u15 15),(R Z4582 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1790 u43 43),(R Z5270 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2692 u60 60),Z6162,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3677,(R (R Z7433 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3907,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨(R Z1102 u30 30),(R Z4776 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1981,(R (R Z5547 u106 106) u120 120),Z1981,Z1981⟩,⟨(R u57 Z2921 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4166 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),(R Z4882 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5720 u43 43),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R Z3232 u64 64),Z6976,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4414,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1557 32),(R (R Z5156 u86 86) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2502 u111 111),Z5837,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3498,(R (R Z7167 u46 46) u111 111),Z3498,Z3498⟩⟩,⟨⟨Z899,(R (R Z4608 u43 43) u120 120),Z899,Z899⟩,⟨(R u4 Z1827 4),Z5302,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6298,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R (R Z7478 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R (R Z7622 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R Z4657 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1879 53),(R (R Z5373 u43 43) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6442,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4010 u78 78) u106 106),(R Z7828 u46 46),(R u65 Z218 65)⟩,⟨Z1165,(R Z4818 u78 78),Z1165,Z1165⟩,⟨(R Z2029 u111 111),(R Z5577 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4233,Z440,Z440⟩,⟨(R u91 Z1375 91),(R (R Z5063 u86 86) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,(R (R Z5759 u43 43) u106 106),Z2295,Z2295⟩,⟨Z3341,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z654,Z4512,Z654,Z654⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5186 u86 86),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2601,Z5974,Z2601,Z2601⟩,⟨Z3586,(R (R Z7292 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z4701,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,Z5402,Z1928,Z1928⟩,⟨(R u53 Z2817 53),(R Z6538 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,(R Z4031 u78 78),Z281,Z281⟩,⟨(R u32 Z1197 32),(R (R Z4850 u43 43) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2065,(R Z5670 u106 106),Z2065,Z2065⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z6838 u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4290,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R (R Z5105 u86 86) u106 106),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2382,(R (R Z5792 u43 43) u120 120),Z2382,Z2382⟩,⟨Z3388,Z7073,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z748 79),(R Z4557 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,(R Z5248 u106 106),Z1735,Z1735⟩,⟨Z2649,Z6078,Z2649,Z2649⟩,⟨Z3635,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3875,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),(R (R Z4760 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R Z5532 u106 106),Z1966,Z1966⟩,⟨(R Z2880 u64 64),Z6654,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4141 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4868 u43 43) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2131 u106 106),(R Z5698 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4386 u43 43),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R (R Z5139 u43 43) u86 86),Z1496,Z1496⟩,⟨Z2461,(R (R Z5813 u43 43) u120 120),Z2461,Z2461⟩,⟨Z3452,(R Z7128 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z811,(R Z4588 u106 106),Z811,Z811⟩,⟨Z1802,(R Z5277 u43 43),Z1802,Z1802⟩,⟨(R u124 Z2706 124),Z6182,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3689,(R Z7447 u30 30),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3980 u78 78) u86 86),(R (R Z7786 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z4780 u78 78) u120 120),Z1135,Z1135⟩,⟨Z1986,(R Z5553 u43 43),Z1986,Z1986⟩,⟨(R u57 Z2928 57),Z6722,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4173 u86 86) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R Z4887 u78 78),Z1316,Z1316⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5728 u120 120),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3237,(R (R Z6997 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨Z599,(R Z4475 u106 106),Z599,Z599⟩,⟨(R u91 Z1590 91),(R (R Z5160 u43 43) u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2506 u128 128),Z5846,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,(R (R Z7187 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z914,(R Z4617 u43 43),Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5308 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6326,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z940,Z4625,Z940,Z940⟩,⟨(R u68 Z1851 68),Z5335,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R Z7800 u111 111),(R u68 Z174 68)⟩,⟨Z1151,(R Z4788 u78 78),Z1151,Z1151⟩,⟨Z2001,Z5559,Z2001,Z2001⟩,⟨(R u121 Z2939 121),Z6736,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4188 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R Z4893 u78 78),Z1330,Z1330⟩,⟨(R (R Z2266 u43 43) u60 60),(R Z5739 u120 120),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨Z3317,Z7010,Z3317,Z3317⟩⟩,⟨⟨(R Z621 u15 15),Z4488,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1595 79),(R Z5166 u86 86),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5859 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3533,(R Z7234 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7660,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4676,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z5381 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),Z6470,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z242,(R (R Z4016 u43 43) u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),Z242⟩,⟨Z1178,(R Z4824 u78 78),Z1178,Z1178⟩,⟨Z2038,(R Z5653 u106 106),Z2038,Z2038⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6792 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5068 u86 86),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2320 u46 46),(R Z5767 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4520 u43 43),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5201,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z5994,Z2610,Z2610⟩,⟨Z3595,(R (R Z7306 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R (R Z7693 u30 30) u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4714 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),(R Z5414 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4041 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z4855 u78 78) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z5676 u43 43) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6844 u30 30) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4298 u120 120),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1470 u30 30),(R (R Z5111 u86 86) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2398 u78 78),(R (R Z5798 u43 43) u120 120),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3417,Z7083,Z3417,Z3417⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4565 u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R Z1762 u106 106),(R Z5259 u43 43),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2665 u123 123),Z6110,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3647,(R Z7413 u30 30),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R (R Z7755 u30 30) u46 46),(R u4 Z157 4)⟩,⟨Z1082,(R (R Z4767 u78 78) u86 86),Z1082,Z1082⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨(R Z2885 u64 64),(R Z6678 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4153 u43 43) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4874 u43 43) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2160,(R Z5709 u106 106),Z2160,Z2160⟩,⟨(R Z3206 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4398,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5147 u86 86),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5826,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,(R (R Z7134 u30 30) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R Z4594 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5284 u43 43),Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R Z7458 u111 111),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z947,(R Z4633 u120 120),Z947,Z947⟩,⟨(R u68 Z1859 68),(R Z5353 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6370,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4001 u78 78),(R (R Z7812 u46 46) u111 111),(R u1 Z182 1)⟩,⟨Z1157,(R Z4792 u78 78),Z1157,Z1157⟩,⟨Z2013,Z5566,Z2013,Z2013⟩,⟨(R u121 Z2943 121),(R Z6744 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4210,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z4899 u78 78) u120 120),Z1338,Z1338⟩,⟨(R u124 Z2274 124),(R Z5748 u120 120),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3322,(R Z7018 u46 46),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z639 79),(R Z4497 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1612 32),(R (R Z5174 u86 86) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,Z5868,Z2560,Z2560⟩,⟨Z3540,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z7665,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4686,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R (R Z5386 u43 43) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R Z6482 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R Z4023 u78 78),(R (R (R Z7847 u64 64) u111 111) u128 128),Z250⟩,⟨Z1182,(R (R Z4840 u43 43) u78 78),Z1182,Z1182⟩,⟨Z2047,(R Z5659 u120 120),Z2047,Z2047⟩,⟨(R u57 Z3010 57),(R Z6819 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z469,(R Z4274 u106 106),Z469,Z469⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5079 u43 43) u86 86),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2342 u111 111),(R (R Z5779 u106 106) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3375,Z7062,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z734 79),(R Z4538 u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1703 65),(R Z5226 u43 43),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6018 u111 111),Z2623,Z2623⟩,⟨Z3614,(R (R Z7352 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R (R Z7717 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4751 u78 78) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1954,(R Z5523 u43 43),Z1954,Z1954⟩,⟨(R u117 Z2846 117),Z6602,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4047 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z4860 u78 78) u106 106),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4310,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1474,(R (R Z5129 u43 43) u86 86),Z1474,Z1474⟩,⟨Z2404,(R (R Z5803 u43 43) u120 120),Z2404,Z2404⟩,⟨Z3427,(R (R Z7106 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4573 u106 106) u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1787 u43 43),Z5267,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2673,Z6138,Z2673,Z2673⟩,⟨Z3672,Z7427,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1099,(R Z4773 u78 78),Z1099,Z1099⟩,⟨Z1976,(R Z5543 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2918 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4158 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z4878 u78 78),Z1288,Z1288⟩,⟨Z2219,(R Z5717 u43 43),Z2219,Z2219⟩,⟨Z3211,(R (R Z6958 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z583 68),(R Z4406 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5151 u86 86) u106 106),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2495,Z5831,Z2495,Z2495⟩,⟨Z3475,(R (R Z7151 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z864,(R Z4602 u43 43),Z864,Z864⟩,⟨Z1818,Z5297,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6278 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3713,(R (R Z7467 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7587 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),Z4650,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),Z5365,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4007 u78 78),(R Z7819 u46 46),(R u65 Z207 65)⟩,⟨Z1162,(R Z4815 u78 78),Z1162,Z1162⟩,⟨Z2026,(R Z5573 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2951 57),(R Z6769 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4219 u43 43),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),(R Z5059 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u124 Z2285 124),(R (R Z5755 u43 43) u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3333,(R (R Z7030 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z645,Z4509,Z645,Z645⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5181 u86 86),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2583,Z5962,Z2583,Z2583⟩,⟨Z3566,(R (R Z7282 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z4694 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5393 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4028 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1191 32),(R (R Z4845 u78 78) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2058,(R Z5666 u106 106),Z2058,Z2058⟩,⟨(R u124 Z3098 124),Z6823,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4281,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5087 u86 86),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2347 u111 111),(R Z5789 u43 43),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3384,Z7070,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z742 79),Z4552,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1723,(R Z5231 u120 120),Z1723,Z1723⟩,⟨Z2639,Z6042,Z2639,Z2639⟩,⟨Z3620,(R (R Z7382 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,(R (R Z7732 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u53 Z1039 53),(R (R Z4757 u78 78) u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨Z2865,Z6646,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z335 4),(R Z4126 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R Z5689 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4382 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1481,(R (R Z5134 u86 86) u120 120),Z1481,Z1481⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z5809 u43 43),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3445,(R Z7115 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z791 79),(R Z4585 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1796,(R Z5272 u106 106),Z1796,Z1796⟩,⟨(R u124 Z2694 124),(R (R Z6166 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3679,(R (R Z7443 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3954,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1129,(R Z4777 u78 78),Z1129,Z1129⟩,⟨Z1982,(R Z5550 u106 106),Z1982,Z1982⟩,⟨(R u57 Z2922 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4168 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1313 u30 30),(R Z4883 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z5721 u43 43) u120 120),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R Z3233 u64 64),(R Z6978 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4420,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1562 32),(R (R Z5157 u43 43) u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5839 u120 120),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3500,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z905,(R Z4613 u43 43),Z905,Z905⟩,⟨(R u4 Z1828 4),(R Z5303 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6302,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3727,(R (R Z7482 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R (R Z7642 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z966,(R Z4658 u120 120),Z966,Z966⟩,⟨(R u53 Z1883 53),(R Z5374 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2758 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4011 u78 78) u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1172,(R Z4819 u78 78),Z1172,Z1172⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z6781,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z446,(R Z4238 u120 120),Z446,Z446⟩,⟨(R u91 Z1378 91),(R (R Z5064 u43 43) u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2310,(R (R Z5760 u43 43) u106 106),Z2310,Z2310⟩,⟨Z3351,(R (R Z7036 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4514 u106 106),Z657,Z657⟩,⟨Z1659,(R (R Z5188 u86 86) u120 120),Z1659,Z1659⟩,⟨Z2602,Z5978,Z2602,Z2602⟩,⟨Z3589,Z7295,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R (R Z7682 u46 46) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z4702,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5404 u120 120),Z1931,Z1931⟩,⟨(R u53 Z2818 53),(R Z6546 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z291,(R Z4032 u78 78),Z291,Z291⟩,⟨(R u32 Z1200 32),(R Z4851 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2067,(R Z5671 u106 106),Z2067,Z2067⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z6839 u30 30),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4291,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u124 Z1435 124),(R (R Z5106 u43 43) u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2388,(R Z5794 u43 43),Z2388,Z2388⟩,⟨Z3390,Z7076,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z752 79),(R Z4558 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1744,(R Z5249 u43 43),Z1744,Z1744⟩,⟨Z2658,(R Z6086 u46 46),Z2658,Z2658⟩,⟨Z3641,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R (R Z7744 u30 30) u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z4761 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,(R Z5533 u43 43),Z1967,Z1967⟩,⟨(R Z2881 u64 64),(R Z6658 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4142 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z4869 u43 43) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4387 u43 43),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5140 u86 86),Z1497,Z1497⟩,⟨Z2463,(R Z5816 u43 43),Z2463,Z2463⟩,⟨Z3454,(R Z7129 u30 30),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R Z4589 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z5278 u43 43),Z1803,Z1803⟩,⟨(R u124 Z2707 124),Z6186,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3690,(R Z7448 u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3981 u78 78),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1137,(R Z4782 u78 78),Z1137,Z1137⟩,⟨Z1988,(R Z5554 u43 43),Z1988,Z1988⟩,⟨(R u57 Z2929 57),Z6724,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,(R (R Z4174 u86 86) u120 120),Z384,Z384⟩,⟨Z1319,(R Z4888 u78 78),Z1319,Z1319⟩,⟨Z2242,Z5731,Z2242,Z2242⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z7000 u30 30) u64 64) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z609,(R Z4477 u43 43),Z609,Z609⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R (R Z5161 u43 43) u86 86) u120 120),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5848 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z7189,Z3527,Z3527⟩⟩,⟨⟨(R Z915 u86 86),(R Z4618 u43 43),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1836 4),(R Z5309 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6330,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R (R Z7488 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32934 ok32934)
