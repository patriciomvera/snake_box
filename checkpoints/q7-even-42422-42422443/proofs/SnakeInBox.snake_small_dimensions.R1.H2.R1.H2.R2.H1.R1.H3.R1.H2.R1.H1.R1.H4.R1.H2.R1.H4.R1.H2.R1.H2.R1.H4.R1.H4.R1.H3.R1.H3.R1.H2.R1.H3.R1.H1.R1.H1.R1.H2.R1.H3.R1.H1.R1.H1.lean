import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34196 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195197) (lf 90170288537626) (lf 90117)) (node (lf 88858040197222780681601030) (lf 123151745400837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 9150503890549486485550) (lf 14027399367) (lf 14027399367)) (node (lf 1108016365720846534) (lf 1022405086409916438) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1253521) (lf 3391851) (lf 14765293604) (lf 1253521)) (node (lf 1062946280693858444) (lf 1144040757645852677) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412305) (lf 9150666023434607001652) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523751535) (lf 124809335144496) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 14630838362) (lf 107764890763326) (lf 14027202705)) (node (lf 33538930286629) (lf 136351925076026) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1008918473160114252) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 81373255860236) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983751221386) (lf 837768495663366196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 1008900880973873196) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 9150593986731289870426) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 999920073085534222) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3359055) (lf 91270202834976) (lf 1597575)) (node (lf 7046766629) (lf 1026938371845161046) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 8412724199592309817390) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 124804905009178) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3408249) (lf 108862791794726) (lf 13624254603)) (node (lf 97318524477583) (lf 126455380754476) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 126450682937398) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 124807723647036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 17046741118) (lf 14765555780) (lf 14161240211)) (node (lf 31339772796967) (lf 16107044942) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 8486511192379956658252) (lf 6510288921) (lf 6510288921)) (node (lf 136905708437720) (lf 120955674755084) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120957017686156) (lf 1144013270325116980) (lf 120957017686156) (lf 120957017686156)) (node (lf 13356277955) (lf 1008900880974069804) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 9372026976508780085344) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 7674584206371291693076) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3178841) (lf 8191237162221244547104) (lf 1613957)) (node (lf 11745452195) (lf 1080983766396960858) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 837768491972378676) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 120957017284640) (lf 1941731) (lf 1941731))) (node (node (lf 13758505101) (lf 3441023) (lf 118759067680816) (lf 13758505101)) (node (lf 62125695688745) (lf 139649654702126) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 1144037459110920246) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 1022425980218163268) (lf 974899) (lf 974899))) (node (node (lf 117657945956486) (lf 963864887317676076) (lf 122060286967896) (lf 117657945956486)) (node (lf 66524279136281) (lf 125359358771296) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187843141784) (lf 1144031961552699470) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 69826438225983) (lf 122055186694156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2885984291) (lf 126452897726518) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 8855446056262632734764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764496) (lf 1022431474018287628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 14765162516) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335877) (lf 3514795) (lf 7674593222366639472676) (lf 335877)) (node (lf 90673421238059478307651620) (lf 1144037459110920199) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 9371909858729212428340) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 15235055652) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 442373) (lf 120960775290936) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 14362001462) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641470487) (lf 8043744288718243676218) (lf 52232641470487) (lf 52232641470487)) (node (lf 1728691) (lf 120960775381080) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 810743599498428462) (lf 10805780629) (lf 10805780629)) (node (lf 11584834533905444192282) (lf 8043564137036567134252) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029675162) (lf 8486484176279750525014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 90169483231246) (lf 3260675) (lf 3260675))) (node (node (lf 125905692565667) (lf 112159112151116) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 918829986595913774) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13134568226422340206660) (lf 1022435872199081998) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375413) (lf 972859988790181910) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 10335256602) (lf 155659)) (node (lf 783718705347707014) (lf 125351037091847) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 1008901980485697582) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 1022425977131155478) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3285391) (lf 936839987327336486) (lf 1646745)) (node (lf 34637904994343) (lf 1144046255808168048) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 981886979388424246) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 16845766704) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 15301910628) (lf 990906279982137406) (lf 3422724115)) (node (lf 11363464596172608782372) (lf 119860458373196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076770979996205891734) (lf 8043744298613848326220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 720652910220017676) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094669) (lf 98964972617780) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 8264979109117012951084) (lf 17114325179) (lf 17114325179)) (node (lf 12913153249393756520526) (lf 9371972930014716657754) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178773) (lf 5903633724897170210836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3211601) (lf 936836688792453152) (lf 1335443)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162573) (lf 9371954891426951331886) (lf 59928820162573) (lf 59928820162573)) (node (lf 909421) (lf 124804905369626) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3187075) (lf 118758396592166) (lf 11476885643)) (node (lf 131403519221903) (lf 98967723868206) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898653840) (lf 1008923970718318646) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111225344864161882050265136) (lf 124809065988156) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268876947) (lf 783720902222528556) (lf 990910678565584966) (lf 10268876947)) (node (lf 65425170178103) (lf 123159664394326) (lf 65425170178103) (lf 65425170178103)) (node (lf 103972048137830297584074776) (lf 8486529206778466173004) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712122584) (lf 7305793435686459179020) (lf 16712122584) (lf 16712122584))) (node (node (lf 158336117121048) (lf 112159112134710) (lf 158336117121048) (lf 158336117121048)) (node (lf 14161600707) (lf 1144008871808450604) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1022395190134030348) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 96766955749396) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3359067) (lf 891800694129475616) (lf 319495)) (node (lf 6862972516324592599178) (lf 1026943869269082208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 9371783757939645825076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 15235022880) (lf 1958115) (lf 1958115))) (node (node (lf 43433863553039) (lf 9060139013) (lf 114354578489400) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 12080234548) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5570600981) (lf 1144039658134208566) (lf 5570600981) (lf 5570600981)) (node (lf 1666396739890462770) (lf 1022431477910601798) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797335) (lf 1008900883457245228) (lf 14899019870) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 139653010145376) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909840411) (lf 1117012562409111630) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 81373390077966) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11476967587) (lf 918836587491065914) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 9150620983040286703660) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976446263456) (lf 9396051980) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375405) (lf 720658407509721110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3457381) (lf 792723701350400036) (lf 598041)) (node (lf 97318390292645) (lf 1080989263820882020) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534087) (lf 9371927873127721943092) (lf 52232104534087) (lf 52232104534087)) (node (lf 893005) (lf 1022425978204897318) (lf 893005) (lf 893005))) (node (node (lf 3288604689) (lf 12482723845) (lf 852024) (lf 3288604689)) (node (lf 3959873587) (lf 15435874358) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 8265123232001670463546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 14496325720) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 95666437734446) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 8855220876281263800364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977997) (lf 8486511197877514797142) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 936826793187803150) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1008918475643289676) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1008901980485500974) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260036) (lf 15234875406) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424567) (lf 104463671476246) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 122056126218266) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 136348502523982) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 8265105211006091182126) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243881) (lf 124809334931478) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3482023) (lf 11140562982) (lf 1006739467)) (node (lf 34637770743823) (lf 11543167020) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901350691461298454544) (lf 981896874993221686) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449731119) (lf 124807723647032) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 15436144742) (lf 118760007204926) (lf 10134659219)) (node (lf 134702322458773) (lf 131955086458956) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 8855401037858544992332) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 7674584201973245181964) (lf 2039929) (lf 2039929))) (node (node (lf 14832378005) (lf 1008905281637974068) (lf 14832378005) (lf 14832378005)) (node (lf 12819243169) (lf 7896125292435443646508) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 9372026973210245202010) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293461) (lf 6051252713483388846100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3375445) (lf 10737877024) (lf 1089541)) (node (lf 3154485291) (lf 1008926169741606917) (lf 3154485291) (lf 3154485291)) (node (lf 12249124496039062568972) (lf 9371972905825460846638) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909411) (lf 1022413883174158368) (lf 909411) (lf 909411))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 96764003024944) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 11677581358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 712787) (lf 1008926169741606966) (lf 712787) (lf 712787)) (node (lf 132507124990160) (lf 811068) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1237015) (lf 837764097616855084) (lf 122059079008326) (lf 1237015)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 8855473095452583051340) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 7969885229540465754124) (lf 2056379) (lf 2056379))) (node (node (lf 1319065) (lf 119855693643830) (lf 1319065) (lf 1319065)) (node (lf 6778560579) (lf 8486466138791496826924) (lf 6778560579) (lf 6778560579)) (node (lf 123710025212065) (lf 1022405085738827788) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293473) (lf 9932570644) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1368199) (lf 3490139) (lf 936836690403262496) (lf 1368199)) (node (lf 24741897609229) (lf 1035951068658057312) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 8486421107193269551156) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 124805576065060) (lf 1859787) (lf 1859787))) (node (node (lf 783705509597364358) (lf 11543814188) (lf 12751192120) (lf 783705509597364358)) (node (lf 11879702697) (lf 125356405981236) (lf 11879702697) (lf 11879702697)) (node (lf 186922480205844) (lf 7896125300132025040954) (lf 186922480205844) (lf 186922480205844)) (node (lf 2007251) (lf 13288366150) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 1035922481355735084) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 139653278580836) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558295504352788506) (lf 1144037459110920270) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148555360443678942) (lf 82472901722126) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8338730055520019054755) (lf 981886982274367546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 6862999539014284247086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1022405085873045518) (lf 811075) (lf 811075)) (node (lf 3359023) (lf 7674593214670058078230) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187975) (lf 3424615) (lf 90166933258276) (lf 1187975)) (node (lf 130304007577765) (lf 1117018059967332359) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364581849158054887438) (lf 9371954894725486215220) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177933) (lf 124805710676006) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 13691314252) (lf 13153894460) (lf 10805715087)) (node (lf 12550840499) (lf 112162668904506) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 8855446063959214129210) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 15235530846) (lf 8121147495) (lf 8121147495))) (node (node (lf 1270064574753816586) (lf 1008901983103090734) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 7527082324569524437036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 8855464093750886432854) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260681) (lf 104463134605326) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 1026932871938015239) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 7896044228741662457902) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 1022413882368851988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277113) (lf 108861718052886) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 90170691190816) (lf 1597573)) (node (lf 3825541159) (lf 981902372551442437) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 8486484154289517969454) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 15234940950) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885902347) (lf 3473779) (lf 7305793449980110340134) (lf 2885902347)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 1117004865827602486) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 15234564152) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 16644087928) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 1098977826827436180) (lf 14630469710) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 8486484170782192386124) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264484920) (lf 91268860657676) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 990879889287708812) (lf 1080962875541815348) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12752126112) (lf 8855355984270085161004) (lf 12752126112) (lf 12752126112)) (node (lf 139652943790294) (lf 8855473106447699329120) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227927) (lf 7674566191972782178324) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3359063) (lf 10737909792) (lf 565253)) (node (lf 11745468587) (lf 1026940570868416602) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 837768490630168628) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 1022424878290599968) (lf 811051) (lf 811051))) (node (node (lf 11610988683) (lf 3539325) (lf 107763951239216) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 125356003328046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 1026943867054456886) (lf 14698602707) (lf 14698602707)) (node (lf 132507124760752) (lf 120959030550590) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517546404981246148614) (lf 918828887084204039) (lf 14765654096) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 126458467762266) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570696) (lf 9372026965513663807564) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 25502253116) (lf 118756651761676) (lf 25502253116) (lf 25502253116))) (node (node (lf 1843361) (lf 123154362794038) (lf 1843361) (lf 1843361)) (node (lf 125907840311491) (lf 8412697176895033917484) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 124803965452300) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 107762072190996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335879) (lf 3375457) (lf 14765260832) (lf 335879)) (node (lf 33538393350157) (lf 1117015861816655968) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 1144013269854961716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1022435873675477028) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 12080021509) (lf 999907975236206648) (lf 1187857)) (node (lf 11879686289) (lf 139650057355316) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587159) (lf 1008908577555464250) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023635) (lf 1022439175163199568) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 1116987274648551468) (lf 5973155865) (lf 5973155865)) (node (lf 11584834534455804051498) (lf 136355548954736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 121510733439131) (lf 1117024657037197390) (lf 121510733439131) (lf 121510733439131)) (node (lf 9408965512754617893054) (lf 720654009731645454) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88253503491431971867082756) (lf 1035930177802911802) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497987) (lf 8264952088618760306734) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859779) (lf 124804099670030) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 936831191234314262) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3260777) (lf 104464611000356) (lf 1187973)) (node (lf 1062946280693907620) (lf 1080990363332509798) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 9371972909123995729972) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 124806381404208) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 14362001413) (lf 14496235580) (lf 11879456909)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 8855464078357723643962) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 7674485122781442850828) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 1116988374025961518) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 9371981935014948159574) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301))) (node (node (lf 30239321546787) (lf 1144026464464650316) (lf 30239321546787) (lf 30239321546787)) (node (lf 5973352521) (lf 8043699246124900122670) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 1022435872601735188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 14765178902) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 91269800181786) (lf 155653)) (node (lf 88859811120682653817520134) (lf 123154228576334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720846502) (lf 1022407285433204758) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1384593) (lf 3441003) (lf 11006705700) (lf 1384593)) (node (lf 1433647) (lf 1144040758115811430) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 9372026952319524274228) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 124806381764656) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 15033475168) (lf 7969885257028256448574) (lf 1204243)) (node (lf 33538930286613) (lf 139650460008506) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 1026932871938031692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 7969669056758351577100) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805797013) (lf 918833285130780677) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 1026915279751790636) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 9371954915616207143002) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 14765113358) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3440975) (lf 96767761055776) (lf 1204363)) (node (lf 3825606697) (lf 1035945568885194759) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 8486511175887282241582) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 1022425977399590938) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3424633) (lf 990906278371524646) (lf 10403045515)) (node (lf 131403519221927) (lf 131952938975276) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898653896) (lf 136347495546934) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 124807857881148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 17046683655) (lf 990906280519008326) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 16643981390) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 8855446073854818779212) (lf 8120901657) (lf 8120901657)) (node (lf 16712122612) (lf 9395699724) (lf 16712122612) (lf 16712122612))) (node (node (lf 1318945) (lf 1144013269854748679) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1026915279751987244) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 9371981942711529554020) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 990882087907393556) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3211609) (lf 882793494874718240) (lf 1105927)) (node (lf 12550791339) (lf 1117012563281772634) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 7896044232040197341236) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 124809335013408) (lf 2056429) (lf 2056429))) (node (node (lf 13758734477) (lf 3473791) (lf 14765391920) (lf 13758734477)) (node (lf 62125695672361) (lf 12080037940) (lf 62125695672361) (lf 62125695672361)) (node (lf 981902380672499858) (lf 1035953265466703926) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811091) (lf 1022431477776384068) (lf 811091) (lf 811091))) (node (node (lf 117657878806662) (lf 981879285692973100) (lf 14496366680) (lf 117657878806662)) (node (lf 66524279119897) (lf 126458870415456) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 1008926169741606990) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1720444884563640414) (lf 9396092940) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3422855203) (lf 131950321729590) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878448541828) (lf 9371954890327439704108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8302034753247350751392) (lf 1022435872064864268) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260711) (lf 122055723565076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204817) (lf 3375461) (lf 7969741127546529169444) (lf 204817)) (node (lf 90673421238059478307651596) (lf 1144037459715145824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 8265123228703135580212) (lf 44535523106831) (lf 44535523106831)) (node (lf 893029) (lf 1022413883576811558) (lf 893029) (lf 893029))) (node (node (lf 2214731789) (lf 1089590) (lf 999917870841004088) (lf 2214731789)) (node (lf 1466419) (lf 14630469686) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8265105217603160948794) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 124809335472216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 95666437537838) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276715) (lf 8264925065921484406828) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 8855419057754612645974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 7674593210272011567118) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 963882479503720524) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 95662746550318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134568226422340206628) (lf 124809334865934) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424565) (lf 10066821142) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 104463939911706) (lf 286731)) (node (lf 8486285992611741450374) (lf 126452897726542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1035923578652573742) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1022431474689376278) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3375473) (lf 11140530214) (lf 1646761)) (node (lf 26941189316623) (lf 1144050653720461432) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 1008908577555300406) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 15234203704) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 15301927012) (lf 114361960628286) (lf 1812127763)) (node (lf 11363464596172608782356) (lf 123158993305676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061472918) (lf 8265105227498765598796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 7674566187574735667212) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832328853) (lf 981883683739484212) (lf 14832328853) (lf 14832328853)) (node (lf 17114325167) (lf 9150422824656682041388) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 9150621008329054142554) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 675621311724306452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3244369) (lf 972865486348288032) (lf 1597587)) (node (lf 11879653543) (lf 1117010364258517078) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 8486529190285791756334) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893027) (lf 16845586458) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3219847) (lf 14765309990) (lf 13624369291)) (node (lf 105015105904783) (lf 11677384750) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080987069898621072) (lf 1080981565829988406) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510795824) (lf 14764761148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 810742499852582956) (lf 118760544075846) (lf 12147925139)) (node (lf 31339772698647) (lf 125358687682646) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 8855464088253328293964) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712106200) (lf 7969876222341210996748) (lf 16712106200) (lf 16712106200))) (node (node (lf 158336117121040) (lf 8926117942) (lf 158336117121040) (lf 158336117121040)) (node (lf 8338874188302428700867) (lf 8043744281021662281772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 1022398488668962828) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 936830091722686484) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3391835) (lf 108862389141536) (lf 581639)) (node (lf 1417261) (lf 1026943867054456839) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 918833285265195060) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056431) (lf 16845635616) (lf 2056431) (lf 2056431))) (node (node (lf 9961448974183116652550) (lf 8925921287) (lf 118753161871416) (lf 9961448974183116652550)) (node (lf 11216124826914660876304) (lf 117659824472116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973254165) (lf 1117019159478976566) (lf 5973254165) (lf 5973254165)) (node (lf 2023669) (lf 1022435875957178438) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 1008900883591462956) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 126459138850916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558297154224275530) (lf 1144034160575987790) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 14093884494345342271550) (lf 6124994650483552600078) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013838499) (lf 102263507501114) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 9371981911925203976236) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013430876934635680) (lf 15234859020) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440941) (lf 87970996813846) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3506533) (lf 96768029491236) (lf 598057)) (node (lf 97318390292621) (lf 1080989262411497479) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435743043599) (lf 8412724202890844700724) (lf 43435743043599) (lf 43435743043599)) (node (lf 892973) (lf 936839988602601510) (lf 892973) (lf 892973))) (node (node (lf 5436088337) (lf 12483338298) (lf 936853181466918972) (lf 5436088337)) (node (lf 3691405347) (lf 16107044918) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 8412697184591615311930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136355885383860) (lf 15235481688) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 50031738707987) (lf 95666571952174) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 9150368781461153497132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 8855446079352376918102) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 9529917454) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1008918475777507404) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1116988373153005614) (lf 4899528773) (lf 4899528773)) (node (lf 1099008066820260004) (lf 16845488142) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178809) (lf 990899680227917846) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 10335617050) (lf 1138821)) (node (lf 1384489) (lf 139646903238734) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 8855401021365870575662) (lf 5302214667) (lf 5302214667)) (node (lf 66527500755017) (lf 1022439171270885398) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812045835) (lf 3359091) (lf 7674701309857208188966) (lf 1812045835)) (node (lf 34637770711055) (lf 102266124582956) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 1008918473160097846) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 124807857881144) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 16107217008) (lf 120959030591550) (lf 10403094675)) (node (lf 99517749035156) (lf 136353133035596) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401673) (lf 9371909871923351961676) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295513) (lf 90169349013516) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14832377997) (lf 1026919680013271092) (lf 14832377997) (lf 14832377997)) (node (lf 12752126112) (lf 8043699245025388494892) (lf 12752126112) (lf 12752126112)) (node (lf 123160269373654) (lf 8486529217773582450784) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326229) (lf 720657307998093332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3424597) (lf 882793492458733600) (lf 106501)) (node (lf 3959791659) (lf 1008926172224684122) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 8855473078959908634670) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909387) (lf 124805307629600) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 11811618864) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 745555) (lf 1026940568519524406) (lf 745555) (lf 745555)) (node (lf 132507124990128) (lf 1859644) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47832446984211) (lf 837764092583575559) (lf 13288407110) (lf 47832446984211)) (node (lf 65424633159703) (lf 139652339056726) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043033) (lf 9150621000632472748108) (lf 136903762043033) (lf 136903762043033)) (node (lf 3113068) (lf 108861046964236) (lf 3113068) (lf 3113068))) (node (node (lf 15100813465) (lf 119855827861558) (lf 15100813465) (lf 15100813465)) (node (lf 6778593349) (lf 8855401020266358947884) (lf 6778593349) (lf 6778593349)) (node (lf 123710025179345) (lf 1022407284762116108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 936830091722719252) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3539291) (lf 114359947362336) (lf 1630343)) (node (lf 33538124898317) (lf 1080987063388209157) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 8855355988668131672116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 124805576097828) (lf 1859755) (lf 1859755))) (node (node (lf 79174434898054) (lf 11543830572) (lf 120959432949816) (lf 79174434898054)) (node (lf 11879702673) (lf 126455917625396) (lf 11879702673) (lf 11879702673)) (node (lf 186922882859028) (lf 8412634134196832010298) (lf 186922882859028) (lf 186922882859028)) (node (lf 2007219) (lf 15235334214) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 1080958477495304236) (lf 5972893717) (lf 5972893717)) (node (lf 33539064487963) (lf 131956831289446) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610379350227) (lf 1080989262411497550) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148555360443678910) (lf 84671925010446) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351717) (lf 1008908577555300357) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7527082325669036064814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 1022407284896333838) (lf 811043) (lf 811043)) (node (lf 3408175) (lf 91269531746326) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3457383) (lf 11006312484) (lf 1253511)) (node (lf 130304007577741) (lf 1117018060974129252) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 8486529193584326639668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 15235072038) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 638981) (lf 13288128572) (lf 11879456911)) (node (lf 12148170915) (lf 12482887738) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 9150593969139103825978) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 852067) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1026916381478387758) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 810742496161595436) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 9371972927815693402198) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 7305793436785970806798) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 1035940073407561804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 8043618181331607306286) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 124804502323220) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 990906277297782806) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 747685502832132128) (lf 1138823)) (node (lf 7046766631) (lf 981902372551442439) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8855419035764380090414) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 16845553686) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3506547) (lf 7969876236634862157862) (lf 9597722763)) (node (lf 105015240155307) (lf 119858310889516) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085556881) (lf 119852807864374) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 811064) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 16643981319) (lf 891820485338775620) (lf 12013723795)) (node (lf 1098977826827436180) (lf 15033172046) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348761) (lf 9150566957436944203852) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988264353848) (lf 96766418878476) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 120957017735316) (lf 1116991672560844852) (lf 120957017735316) (lf 120957017735316)) (node (lf 1441952) (lf 9371864818334892130348) (lf 1441952) (lf 1441952)) (node (lf 1843297) (lf 9150621011627589025888) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3408215) (lf 7305793446681575456800) (lf 1155205)) (node (lf 11611234467) (lf 1035947769988956250) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1008905279020384308) (lf 121509793849541) (lf 121509793849541)) (node (lf 614443) (lf 1022425977802244128) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3359103) (lf 108863462883376) (lf 13758472331)) (node (lf 1450033) (lf 126455514972206) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1035951066443415606) (lf 14430134467) (lf 14430134467)) (node (lf 132506990543024) (lf 12751495230) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10256777044238889312262) (lf 918828891043889196) (lf 122059750096976) (lf 10256777044238889312262)) (node (lf 31339772813353) (lf 131956025983066) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 981902372551442510) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25502253116) (lf 999920072951316492) (lf 25502253116) (lf 25502253116))) (node (node (lf 15100813465) (lf 125353251864630) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 8486484153190006341676) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 124803965485068) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 108861583835156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598023) (lf 3408225) (lf 122056528871456) (lf 598023)) (node (lf 33538124849165) (lf 1117015861950873696) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 8043744285419708792884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 124809335046180) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 12080685108) (lf 13288128568) (lf 1140973581)) (node (lf 16174686381) (lf 12482723894) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1026922976333381690) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 124808529248336) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1144008872278605868) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455804051482) (lf 139654083887216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066907) (lf 1144046255204073550) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 7674566188674247294990) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1080966174076698682) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 8486313017503677579310) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1022425976594284558) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 972859988790149142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3309929) (lf 114360215797796) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1080990363466727526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 8855473082258443518004) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994217999302828) (lf 1022424879364341808) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14026940557) (lf 14362386518) (lf 1802300) (lf 14026940557)) (node (lf 837768498751226002) (lf 125356808634426) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 9371972912422530613306) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 990869992742436876) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 1116988374160179246) (lf 14698373275) (lf 14698373275)) (node (lf 1423171021246464044) (lf 9371756731943835041836) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690001999) (lf 9372026971011221946454) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 990906276760911886) (lf 3260685) (lf 3260685))) (node (node (lf 56628003282983) (lf 117656804573262) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 8265060175009817395246) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 124809334915092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 122055857782806) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 96767358402586) (lf 548869)) (node (lf 88859811120685952419553286) (lf 123154362794062) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 963865983540903982) (lf 14027399365) (lf 14027399365)) (node (lf 1071983720075411622) (lf 1022408384944848918) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1646737) (lf 3457387) (lf 792724800862027814) (lf 1646737)) (node (lf 26941189349415) (lf 1144040757645852679) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 918836583665713206) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 11811971120) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 15033491552) (lf 108864402407486) (lf 1543675923)) (node (lf 31339638464533) (lf 13690847308) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1035940071326990412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 82472767504396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805797005) (lf 918833288956182580) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672815) (lf 1116987273641377836) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 8486529214475047567450) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 122055320911886) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3457359) (lf 87964957212704) (lf 1335435)) (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 8855446057362144362542) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1022431474957811738) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3449251) (lf 114360350015526) (lf 11476787339)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 1008921229187940496) (lf 139646433083446) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312605488510992464) (lf 124808529051708) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 17046757502) (lf 936857581124190278) (lf 1220629)) (node (lf 34638441930791) (lf 17046683726) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769417) (lf 9150593979034708475980) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708437720) (lf 9395732492) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 158331889188880) (lf 1144013270459334708) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161584323) (lf 1035922479140945964) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 9372026978707803340900) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 90169885884436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122887) (lf 3227993) (lf 107762877497376) (lf 122887)) (node (lf 12550758563) (lf 1144034161046044762) (lf 12550758563) (lf 12550758563)) (node (lf 130306960662733) (lf 8264979113515059462196) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 124805308022816) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 122057602613296) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 102266661453876) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973368901) (lf 1080989262411497526) (lf 5973368901) (lf 5973368901)) (node (lf 811059) (lf 124807723941956) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 981879285827190828) (lf 14899970142) (lf 1253401)) (node (lf 11511025036863824265240) (lf 131956428636256) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1026940568519524430) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 5903624714399380570126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87650737709102135901454371) (lf 136348368306230) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1026932878649892996) (lf 8855464070661142249516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013431976714764448) (lf 1022439170599796748) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 9932963860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335889) (lf 3391845) (lf 91270471270436) (lf 335889)) (node (lf 90673421238057828838834188) (lf 1035953267547095140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61029271347279) (lf 8486484157588052852788) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693645) (lf 124805710282790) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 442375) (lf 1802296) (lf 3288473613)) (node (lf 3691421747) (lf 15033172022) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 8855401027962940342330) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712114405) (lf 1022439175700070488) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563942553) (lf 837765197128482862) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 8412499018511429255212) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 9371927891819419615318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 91268994875406) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 981896877879017548) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 963865983540707374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13134568224772871192612) (lf 124804100063246) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522869) (lf 7674701301061115166742) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 114359544709146) (lf 548875)) (node (lf 1035920284480454790) (lf 131950321729614) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 1080959575597367342) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1022435872735952918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3408241) (lf 882796790993616934) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 95669054717996) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 1116994970222805046) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 124807320944696) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422773267) (lf 15436128358) (lf 990910678028714046) (lf 3422773267)) (node (lf 11363464594523139899412) (lf 125358016593996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798001593970114710) (lf 8412679180088710447180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8191075021639542636556) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328845) (lf 1008905279020367877) (lf 14832328845) (lf 14832328845)) (node (lf 140200551866543) (lf 9371783753541599313964) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 9371981937213971415130) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 82473304375316) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3260753) (lf 999887084515164192) (lf 1597603)) (node (lf 11879653541) (lf 1117010364392734806) (lf 11879653541) (lf 11879653541)) (node (lf 12248998395249496195084) (lf 8855464071760653877294) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893003) (lf 1022407286104293408) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 122056931524646) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 102266258800686) (lf 131404458745999) (lf 131404458745999)) (node (lf 8855446076609772716176) (lf 1117010363385823286) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507191877809) (lf 15235514428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147957909) (lf 94566925910060) (lf 999920076843630662) (lf 12147957909)) (node (lf 65424767508503) (lf 126458199326806) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930391) (lf 9150611993433217990732) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 882782499758440460) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 9060335670) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 1022399588180606988) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 972858889278521364) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3440987) (lf 990906277968871456) (lf 1171591)) (node (lf 26941055131685) (lf 1026943869403299936) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 8043699249423435006004) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 1022408385884373028) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 117656804573189) (lf 491576) (lf 9961593089371192508422)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (node (lf 186922882973764) (lf 1144046255204073526) (lf 186922882973764) (lf 186922882973764)) (node (lf 2056437) (lf 1022439174492110918) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 1026915281966759980) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1080987063388209230) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310257855) (lf 7305586271203111387150) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476983971) (lf 963872583764852794) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 9372026947921477763116) (lf 56630687899719) (lf 56630687899719)) (node (lf 827491) (lf 16845471756) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 738672806287671318) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 90163980468260) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1080989263955099748) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 8486511179185817124916) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 1022431475763118118) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 12482723847) (lf 972881979022753852) (lf 5436219409)) (node (lf 3691405331) (lf 16643981366) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038389123694614) (lf 9371927876426256826426) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1802339) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707979) (lf 981880385204600878) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998013082) (lf 810742494550982700) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 9371954913417183887446) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 78072305385486) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 1026932871938015237) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 1144009971319881774) (lf 5436416071) (lf 5436416071)) (node (lf 1062975421309026468) (lf 1022405086275698708) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211577) (lf 107762206408726) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 738678303577374752) (lf 1204357)) (node (lf 2751782949) (lf 139646433083399) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 8265123225404600696878) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642341) (lf 124804636934166) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3391859) (lf 990896382766727206) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 1026932871938015286) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 124808529051704) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 16107233392) (lf 14765506622) (lf 12013707411)) (node (lf 134152566751396) (lf 139651667968076) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120901719) (lf 8265123241897275113548) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 747674507984289804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832279693) (lf 1026919677798285319) (lf 14832279693) (lf 14832279693)) (node (lf 1556656) (lf 8265060173910305767468) (lf 1556656) (lf 1556656)) (node (lf 139653010940122) (lf 8855464099248444571744) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162391) (lf 720657308266528788) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3473749) (lf 891800691847692320) (lf 172037)) (node (lf 3959808043) (lf 1008926172358901850) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 9150620984139798331438) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 87967574491168) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 11811651632) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 119858445107246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 679955) (lf 1117012562409111606) (lf 679955) (lf 679955)) (node (lf 1085498367919390896) (lf 2056252) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632912558071889926) (lf 918828887084204037) (lf 118761215164496) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 123159932829786) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930377) (lf 9371981929517390020684) (lf 136904298930377) (lf 136904298930377)) (node (lf 25502253116) (lf 114358605185036) (lf 25502253116) (lf 25502253116))) (node (node (lf 1319057) (lf 123151745204229) (lf 1319057) (lf 1319057)) (node (lf 6778626117) (lf 9371909854331165917228) (lf 6778626117) (lf 6778626117)) (node (lf 123710025179297) (lf 1022408384273760268) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506467) (lf 9932603412) (lf 3506467) (lf 3506467)))) (node (node (node (lf 139271) (lf 3277151) (lf 118757993938976) (lf 139271)) (node (lf 33538393350181) (lf 1080987064797626464) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 9371864822732938641460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 1022425978070679588) (lf 1663147) (lf 1663147))) (node (node (lf 95667176464518) (lf 11678031918) (lf 13153894456) (lf 95667176464518)) (node (lf 16174686383) (lf 131953475846196) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 963872580610670650) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1022435876628267088) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 1080958477629521964) (lf 3825475609) (lf 3825475609)) (node (lf 33539064422427) (lf 136354877866086) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350219) (lf 1117019159478976590) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555360443547838) (lf 6125039686479826386958) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 24741763391523) (lf 1008908580038639674) (lf 24741763391523) (lf 24741763391523)) (node (lf 98531217821732469624815622) (lf 810743595673223214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1022408384407977998) (lf 1876195) (lf 1876195)) (node (lf 3440943) (lf 96767089967126) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384583) (lf 3211625) (lf 936838887815741476) (lf 1384583)) (node (lf 130303739076749) (lf 1144039658604183652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8855464075059188760628) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 16845684774) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 1089614) (lf 13959299132) (lf 14026940559)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 9371954898024021098554) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 1859688) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1035923580733145134) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 7896017206044386557996) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 8855473100950141190230) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 107761669537806) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855876) (lf 1080976069681348684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 918829986730311726) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 124804502355988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326265) (lf 114359276273686) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 8191102054232423186464) (lf 1204359)) (node (lf 3288670245) (lf 981902375571374166) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 9150566940944269787182) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 1022405086678351898) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3252619) (lf 990899681301659686) (lf 10403029131)) (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 123151745400886) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 1859640) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 16644104312) (lf 936856481612562500) (lf 14161207443)) (node (lf 134152566636692) (lf 15301640270) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288969) (lf 9371927886321861476428) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543862660726840) (lf 882782497342423052) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120957017735308) (lf 1116991671687872519) (lf 120957017735308) (lf 120957017735308)) (node (lf 1597507) (lf 963864884029276204) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 9371981940512506298464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 87970862596116) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3424599) (lf 7674728328156437577760) (lf 1220741)) (node (lf 12550774955) (lf 1035947770123173978) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1035926877187260468) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164704931299370) (lf 1022431475360464928) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 112711552835723) (lf 3383707) (lf 990906279042613296) (lf 112711552835723)) (node (lf 26941189365777) (lf 131953073193006) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 1080987063388209206) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 15235268670) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 94566926106668) (lf 13959495760) (lf 83573018345606)) (node (lf 66524279136309) (lf 136354072559706) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570648) (lf 1008923970718318670) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25502253116) (lf 120955675148300) (lf 25502253116) (lf 25502253116))) (node (node (lf 1335331) (lf 125353386082358) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 9371927868729675431980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 1022421578413490188) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 114359142055956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 139269) (lf 3440993) (lf 10738270240) (lf 139269)) (node (lf 59927477723149) (lf 1144037459110920197) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854109071898083468) (lf 8265105214304626065460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925805) (lf 124805576458276) (lf 925805) (lf 925805))) (node (node (lf 2214731791) (lf 12080021511) (lf 120960238354488) (lf 2214731791)) (node (lf 16174686377) (lf 13690830902) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1116994970222968890) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 13959454800) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 1144008872412823596) (lf 10805780631) (lf 10805780631)) (node (lf 11584834534455803985946) (lf 139654620758136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245001371) (lf 8265123247394833252438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 87970459942926) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044227608580) (lf 1116994971095728186) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 8855247898978539700270) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 936826794463068174) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 999881586957025302) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384581) (lf 3342697) (lf 990910676283883556) (lf 1384581)) (node (lf 1062946280693907596) (lf 1117019160351539302) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 9150620987438333214772) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 972874283179769904) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 14362402902) (lf 14898937916) (lf 11879587985)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 9372026955618059157562) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 78074720927756) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 1144009971790233646) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 837764092583657516) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8412724223781565628506) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 114358739402766) (lf 3293453) (lf 3293453))) (node (node (lf 56628540153895) (lf 119855693643854) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 8412634127599762243630) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 124804502716436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473723) (lf 10067181590) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 10335223834) (lf 155655)) (node (lf 127005338427555) (lf 125353251864654) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 981880382318821422) (lf 14564270277) (lf 14564270277)) (node (lf 1108012517094375590) (lf 124804636540950) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1384601) (lf 3506539) (lf 96768163708966) (lf 1384601)) (node (lf 26941189349391) (lf 1144046255673950320) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395921) (lf 102259816349750) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735143) (lf 15235153968) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 15301640197) (lf 7969930293024530235454) (lf 1812111379)) (node (lf 33538661720085) (lf 117661435084876) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1144026463994495052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 84671790792716) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832378011) (lf 918833285130780679) (lf 14832378011) (lf 14832378011)) (node (lf 12819325103) (lf 1144008871808253996) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 8855464095949909688410) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 9530310670) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3178833) (lf 891800691847659552) (lf 1597579)) (node (lf 7046897705) (lf 1080981567239487574) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 9150593962542034059310) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 1022435873004388378) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624270987) (lf 3473785) (lf 972868785957175334) (lf 13624270987)) (node (lf 131404458762415) (lf 139649520484396) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080978823225868432) (lf 981902372551442486) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992432) (lf 118753900298300) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 783720902088310828) (lf 114362497499206) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 119861129461846) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769369) (lf 9371954907919625748556) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708437720) (lf 104463000387596) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1297089471455625232) (lf 102263507337270) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 1116987273641574444) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 9372026979807314968678) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 91269397528596) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3277145) (lf 7674737335355692335136) (lf 188423)) (node (lf 12550758539) (lf 1144034160575987719) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 8855274923874838855732) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 10738229280) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 95666571689989) (lf 11812012080) (lf 1171471)) (node (lf 11215841098488869093392) (lf 112162266251316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973368853) (lf 1117018059967332406) (lf 5973368853) (lf 5973368853)) (node (lf 679987) (lf 15235317828) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 1008900880973791237) (lf 1802344) (lf 1677910037)) (node (lf 94300641405253634983526424) (lf 136354475212896) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232909905947) (lf 1035947767908483150) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720444884563509310) (lf 666610817155891214) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11208532131) (lf 139646903238710) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9371972904725949218860) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 124803965845516) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244331) (lf 84672461881366) (lf 3244331) (lf 3244331)))) (node (node (node (lf 598033) (lf 3424613) (lf 792723698129174564) (lf 598033)) (node (lf 90673421238059478307602444) (lf 1035953267681312868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784527) (lf 8855419039062914973748) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 1022424878693253158) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 1105974) (lf 14898937912) (lf 5435957261)) (node (lf 3959857203) (lf 15301640246) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 9150548933142830039098) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114357) (lf 124809066119256) (lf 16712114357) (lf 16712114357))) (node (node (lf 972865490711134356) (lf 918829990421299246) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 8486285994806401679404) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 8412724221582542372950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 96766553096206) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 1008918473160097797) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 981880382318624814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134705543946405) (lf 9530269710) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408183) (lf 990896381692985366) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 118757591285786) (lf 286739)) (node (lf 1035923583082487942) (lf 136348368306254) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 8043744282121173909550) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642343) (lf 120956346195990) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3457393) (lf 972868784883204134) (lf 1138699)) (node (lf 25841409253391) (lf 98967589650476) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901283135817486237712) (lf 963882476215304246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 107758783856696) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570256915) (lf 15435874311) (lf 972881980096708670) (lf 5570256915)) (node (lf 99517816152213) (lf 126457528238156) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 8486466156383682871372) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723990) (lf 87970325725196) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10805747853) (lf 1008905281503756340) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044462) (lf 918828887218683948) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862871) (lf 9150666044325327929434) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277077) (lf 84672327663636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 87967910002720) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144031961552699399) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 9150611976940543574062) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892971) (lf 1022408385615937568) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3391869) (lf 11140923430) (lf 1155085)) (node (lf 7010555477762724118670) (lf 112161863598126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1144031961552699446) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 15234564156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810731505810817156) (lf 94567060127788) (lf 14765572166) (lf 810731505810817156)) (node (lf 30239992635415) (lf 131955757547606) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 9371972922318135263308) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056411) (lf 107761535320076) (lf 2056411) (lf 2056411))) (node (node (lf 1297089471455625232) (lf 117656670355510) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5167947843) (lf 8412679162496524402732) (lf 5167947843) (lf 5167947843)) (node (lf 123710025212113) (lf 1022401787203895308) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 120956211626004) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3473755) (lf 8191291205416773091360) (lf 1237127)) (node (lf 26941055131661) (lf 1035951068523839584) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 1022413883442593828) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 11543085061) (lf 936853181466918968) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (node (lf 186922882973716) (lf 1144050653250650166) (lf 186922882973716) (lf 186922882973716)) (node (lf 2007267) (lf 124807858159686) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 1035922481221517356) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399027) (lf 136354743648356) (lf 34638710399027) (lf 34638710399027)) (node (lf 1558297154224209946) (lf 1117015860944044110) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203773386943) (lf 7674521152677973508110) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013854883) (lf 963872580610506759) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 9372062976718496792620) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1022399588314824718) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 90170020102166) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1106053) (lf 3408231) (lf 936838887815708708) (lf 1106053)) (node (lf 97318390243469) (lf 1117018060839911524) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 8855446060660679245876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 1022435873809694758) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 12483354682) (lf 12751192124) (lf 9731956877)) (node (lf 3959840787) (lf 17046683702) (lf 3959840787) (lf 3959840787)) (node (lf 122610110882003) (lf 8486511182484352008250) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 1859804) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270046982567772170) (lf 1008901982968873006) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1126002723126591642) (lf 6862999537914772619308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 8486529212276024311894) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 9529950222) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 1026932874152804428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 7527109347266800336942) (lf 5973286983) (lf 5973286983)) (node (lf 1099004218327990436) (lf 1022407285298987028) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227961) (lf 7969885235038023893014) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 738678303845810208) (lf 1335429)) (node (lf 3288670247) (lf 139647037456462) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 8412697177994545545262) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 10067140630) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812062219) (lf 3424627) (lf 104464745218086) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 11543363628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 1035940071326974006) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 124809065988152) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 16643981317) (lf 12751536190) (lf 14161191059)) (node (lf 134152566751380) (lf 14362001486) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348809) (lf 8412697194487219961932) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264484952) (lf 7969741114352389636108) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 87971266199692) (lf 1035926879268028468) (lf 87971266199692) (lf 87971266199692)) (node (lf 1556640) (lf 8412634126500250615852) (lf 1556640) (lf 1556640)) (node (lf 139653010940118) (lf 9371972933313251541088) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211543) (lf 7305631310497920057364) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3490133) (lf 936836688792485920) (lf 303109)) (node (lf 90067113590792198824411146) (lf 1026940570734198874) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 9372026949020989390894) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 124805307662368) (lf 811083) (lf 811083))) (node (node (lf 9887797121270329483268) (lf 3506557) (lf 104465416306736) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 123156980039726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1144034160575987766) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 972881979761164350) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777027746147745798) (lf 918828890909671468) (lf 999920077514719312) (lf 10256777027746147745798)) (node (lf 93696104703966975552176150) (lf 125358956118106) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930329) (lf 9150666036628746534988) (lf 136904298930329) (lf 136904298930329)) (node (lf 3113020) (lf 972854492306014220) (lf 3113020) (lf 3113020))) (node (node (lf 15100813457) (lf 123154228576310) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 8265123224305089069100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1022413881831981068) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 104463537258516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204807) (lf 3318163) (lf 999920074293493792) (lf 204807)) (node (lf 26941055082509) (lf 1080987064931844192) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 981883680853704756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 1022431475628900388) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 95667109314694) (lf 11678048302) (lf 972886377069330488) (lf 95667109314694)) (node (lf 11879686313) (lf 136351522422836) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 981886979388588090) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 124809335406672) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 1116987274514333740) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 139653412798566) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1144040757645852750) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148555359906676926) (lf 720654009463209998) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528894341157) (lf 1026922978548154426) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 8043591159733843034158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 1022413881966198798) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 891795194289520662) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646727) (lf 3228009) (lf 11006345252) (lf 1646727)) (node (lf 792728653582860428) (lf 1144039658738401380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523156041) (lf 9150611980239078457396) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676909) (lf 124806381371440) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 1105998) (lf 120960775290940) (lf 10805715085)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 8486529196882861523002) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 5903597691702104670220) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 1080959577006932014) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 8043591158634331406380) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 9150621006130030886998) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 990900779202691086) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1117004866700378188) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 7896125293534955274286) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 1022431474555158548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 118757322850326) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 747685506053357600) (lf 1335431)) (node (lf 3825541157) (lf 1026938369496236039) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 9371927869829187059758) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642313) (lf 1022408385213284378) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3375481) (lf 7969885243834116915238) (lf 11476770955)) (node (lf 105015240155303) (lf 125355869110316) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353737) (lf 125351037091894) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 104460248924220) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 17046683653) (lf 114362363281476) (lf 12013756563)) (node (lf 34638441930803) (lf 15435874382) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 8412724216084984234060) (lf 8120967257) (lf 8120967257)) (node (lf 1693419987324829752) (lf 972854491232010252) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 120956615032972) (lf 1116991672695062580) (lf 120956615032972) (lf 120956615032972)) (node (lf 4765294659) (lf 981879282807193644) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 9150666047623862812768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 7231862348601457147924) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3490135) (lf 7969876233336327274528) (lf 1351813)) (node (lf 11611234443) (lf 1080983766262743130) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 1144013269854765108) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 1022435873407041568) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 3408255) (lf 114361021104176) (lf 11611021453)) (node (lf 62125695688749) (lf 136351119769646) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 1117015860944044086) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 16845881406) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 94567060324396) (lf 14765719640) (lf 963853893275631750)) (node (lf 66524279136297) (lf 139652607492186) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117012018962432152) (lf 1026938369496236110) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089087) (lf 14765096972) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 126452763508790) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 8486511174787770613804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 1022425976460066828) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 118757188632596) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204805) (lf 3490145) (lf 747687702123823140) (lf 204805)) (node (lf 90671650296583557193433100) (lf 1144037459580928096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139599) (lf 8855401024664405458996) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 11006664740) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 12080701492) (lf 13959299128) (lf 3288473615)) (node (lf 16174686353) (lf 639030) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1144016568389845050) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 15235416144) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 14563877015) (lf 14563877015)) (node (lf 11584825526706189451290) (lf 6641611587432091074604) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675210) (lf 8412697199984778100822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 738668411193950222) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499043) (lf 1144016568860000314) (lf 99517413499043) (lf 99517413499043)) (node (lf 963880284776317062) (lf 9371756733043346669614) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731139018789) (lf 1022431474152505358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 10066788374) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3359083) (lf 118758262374436) (lf 1646725)) (node (lf 1062944631225090188) (lf 1117019160485757030) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 9371981916323250487348) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 1022435874480783408) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 14630821978) (lf 852028) (lf 14027071633)) (node (lf 31339638579221) (lf 131953878499386) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 981896874993238092) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868939) (lf 98964972421172) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576148527) (lf 981879282806997036) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 8855446081551400173658) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 118756785979406) (lf 3162383) (lf 3162383))) (node (node (lf 56628540203047) (lf 119855827861582) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 8855355985369596788782) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 15234924564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 87971265249306) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac3c547778eee46a41654b8986ea2e2295ecb7b06ea2e3295dd2a10ed94ae63d681aea56f041409b4d41a56e15d42bb85791a814ade95b8d510b0235b295bc5830b0a34f295acd430b0e35726a5cd650af6352a69dc57d0afe34ea959c15f02791f6e3f787daa38f471c3bb52b189420232957c8c10fd322943f44897914a225c3644845913a2112956c7a9255722a43bf52a9834e4a9e42292a5913a1eb2951c8730ff920a641492a191561dda94fc16501fa023294ec37706ea24aa94dc0ff01194a660d1839a8dab1b543668722a52f1ddc4558796a52b15e46af5293947228dc04652919062133a947c76f113a20aa3dcc89d0f7129de53a8a7701194a3616f82dd01190d76119837706b94a2e16792898d2e0ad2943d23922ad4a1693485650cae130425f823f250708ec017528185f20bdc90752218e5a1a74910527f8e5a1c2434c8752a4fb0e04425436986d21d4a41ec8a5107949ee080808c8fff20243ff4873912221ca8f2c38123c922ee45d87f70e8a1b041ac527990b6169a93bd18b1159190e17486450c8618fc8ac835902d20df42b386d90eb149d625b85750a9549ce458885aa4e305ec925526f82f64602936c8ad104322f441051eb8b9e47aa935c6f70d0e1d0a934c6510dba1592904c3cf0bed1da63b49208a4cf03cc069526588ea1ac28a7c731229e0dbc8a882f705f24852931c7a90f4322a43d052618f5e1dc63b8806ca29f1cc432a8245048e453a92fc7ad0fdf22743f7525d8cba1aaa3f9c8570fe5496e25b84e8a4b319c435843698db60da292bc6810e85495634b86b6910b221431e52538d2a1d42928c70b0ea1484639886e105ee0be490885668ec71d8c457524f88f61aaa926c66923f1492e3988243070e0db2924c2430cad491e3b491f7241149163988243071a1a741b486db0eb1490633c9240a48708f4920c0c304f947de8fb8848a47f22f442452098a9e15343199208a3071cc40bf841f230648f6398824702fe0dba91dc68d0e91217e34a875690971bec3a34769917622fc3b48763115a212c91d47678ece217a91dc54f247318b439952378232050a91ac6810df61d0a919c66b22bd48c6856832b1ff548be28884e8a45b0aec1c9522b8cd614f639c87428a7314e4044853c8a1719a491345058a161b6428252298d1e1bec1c28744a44f1ccc3b292258dee1a1c3a245fb8b9e17ea911c6690e791ce63b28738a4430e343a9521f845217aa90ec5d70bb6082a43fc76910fe18f2440c63d052a220445887d290a31d9c428521b8cd248662c28733115a1da442488bb22ed485e458884aa42b107c9085213815605f4908c41d005d483e20d8417005d12a6254884aa41b182c2fc520b90e22302904c6bf0e85481e2ec85db005d481637c85870e85480e45a881f9122207a900c6a723ff22bc458888ca3fb454c44551fb8cf246ba8fcc8bb23ef1da44568732a3eb1a043a251f38baa19dc8d747f9857e1aaa3b2d1d9117511ae2e787f90ffa1d8c3b287d310de221414b85fb08d618f28f8c7d510e3229443851ef846a0a528f6c231057e0a52325c64f0c960da28add15b0c7947ae1e785faa3d31d2c8ead1d50529479e061827ea3cb0ba41ac51e38c5e18ec355828708e5478611a91df85d20d828eec54b085e212445e881aa3b721248ecc8bd11591f5e44887d6a3af08d41c182970e9647563eb88911185474e104869b04194746088812ea39f0d2403687f10ee322243b851cd87420f8218ec03f0452071c0f8431386261b4c18e51cb80a208ac14f8208a393053c083812703521e2c8e3c8ab0f55471625c8560a387038c0d24117822e045437151c180ca018404980b0a37f0bc41b451bd8802129a8ddc6db0dc2140a8dcc1210ab6130a8dbc5d70bfa195a8dac1c703dd46ce02991b2a3630ddc8b35051a35e195c3978180a08708ac1148278a07b46c482183f320a140ee81d83ed07d640f281dd04707e640ea824d1b520920fac82151b587e20fdc81d51b3874e0f7a8d8c3fb07ee40f28a5d14b07ca0ffc2008452a35f1cc411e86569f2b06247ca40018016000410f81d8a35b08e433c91ab8832195a8d1d1a3058d46a645587d8a34f100425551a58bae1cb438486e2a3471f643dbc8ab0f6d4676028919ca34308a402881c70419467e14f919aa33b083400b808ca3370144115820e902322a440851998e5a1c0c8c85197892a02328cac769232722b439d51918d3a0e2c3a9518fa31e1cec45687690fee224c1ac86390d91463e315862f0d920d6444b88a50ff54636040853aa31722f43fb518985d21bec1b091710e89461e8ba85a489531d8c45f44a389460214254518588f2103421751838dc2159a8a6d14d0acd4606398823d06d945a62e6866722d145fe178831aa2fb14442d2517b8baa17a28bcc72f083215928bbc68d08221d0c35f854aa2eb454c42c5173877200ba8b6c66b06f21cd28b3d16d0ed222b48b387f90ec622fc3a486290e6945c645f916f91621fe28b6c7f711760d6c3608746a2d70b9c1ac516983ae17928b3c35d0c5e1cd28b2c73106d1458e424884b0ed21d8c45688bf22c31ccc3148742a2bf1a3c118874522bb18f445f915b916222028acc2e906bd455e259854aa2ab0e841ff86e50781454e45e88baa2a31594370836ea29f15948a6c4bf098200ba8a5c3a707cd) (ReplayFast.packedGroup 6 0x22243ee478591121e12416c8891059205644488148ebf22743af4809913a21da3e0c89d0f811e6644e87988f1b22743c647e590121f923e7c8090f9d20fe430883e906f218441b487d9122221243dc891111d219e45288a28fc722943f14833914a20ca407c8a510cd201e403880e90af201c43e4819900e2062405c85710f51f7e42b87de8f8b215c3e247bd90ae1ef23aec8ab0eb92006455880a8f8f22ac40047a391561e8a3adc8a90eb51efe45487be8d93226c36447b591321b223bac8930d9118f6443863c8ee7220c31e42378f8e08da0e2c7b5038901b63ba806c8edb1dcc036476b8eda01b23b0c76b00d900463b080108ebf1d7c008475d8eba004298cc3b50cca10c4057827f03a61792906c67f0b9e48322f1c5cd0bc517962e685e4874f014c1d352f1809a4bc27cbc5d91f2d4ace02792b2a5f31cb497c52d18e5a4b42933c04d24cd4b3e2eb92cea48719e492152f58ce24bd2945c2392515217e396885ea4a71cb492952518e5a49428e9c05123a5487e2ea921ea3a300f48e851cd80a6473291bc04f246d48163469204a38b1cbc8e251bf8e6246fa8dac22923694646396919084130144104420b80a2082a106c05104190846028821087c7014c1f143e780a60f9a1f0c05307c10f7e02983de87cb014c1f247558e5a1d523a9c72d0ea51d5e39687568ea31cb43a847598e5a1d62107c051041d07be01f81ee8ac71cbc2b145618e5e15821b8c73106e1159e39785668abf1cbc2af45658e5e15920e8c5db03a10eae2ec83aa81af013406b46098bae182209fc04f027d050e02781428283013c0a040d5809a0352068c04d01a1034e02680d2818b00ec062412f807a04ba09ec04f027917ae2ea85ea8bdf17542f746078bae181a302c5d70c09180e2eb86028c03175c30041ed807e07b20fac03f03e907c601f81f083e700fc0f943bf80820efa1dec04107790f0e02083c2878301041e043c580820f121b5c73106d50db6398836c86df1cc41b745ed8baa17b22f8c5d50be14c060269300a62f19bc2f452dd8ce64b72934c72f24d14876028921ca2ab01048aa531584b20954789475b8eb60042053c0d1014a029c32b531380da049c3c5876ca62314647fb530f8ca6091c12286e3261b12ec25e802ea61740e487a85a321f14c263298651015a481a983c1a10336027406253058d0e17e2980c0f525e10e9e1d383e0a5ff1b3c36b8720a5e3029c06952db809a014415952c18dca1c82951c66703ae0982939c40d08f211ca7cccf710516425a395c23d030a09f2394c7290d961caa7cbc403080e0eaa7a2c535258124ae7cc8f4508c63e5a037d2cd007a00fc189806e921324b4493837f126111ae2e7868b0dfe4c1a15ec94f125a249c49885cf0d161bfc0ff8235254501be36a8909008217a4495806f25f20af44af89931302268433182350fed0af636a806f25f2242449580410bd211ac33582bd12e6275c53a82310fef0e0c3fb42bd8daa2424495806f08d6235436a92f924e60af44755273807e075c83c446b807600fc2359308915f49cc457446ba5f2242497f9305057b0e0c490406f921224ac02085e900de005c03e837d057a082497792db12be264c4c089970cc608d4174835903fe1bfc345846b13114b6e037807d002e242449582bd04124bbc1be80410bd24c0433592db12e6275c532823122d607fc37f868b08d6281a96dc90912560af498082e506fa4b6c9788964a5b7242449582bd2602005c335806f00fa08241be92db232a45aa96dc1d725de00fc96d89d8a6134b8c493530783fe17e2982c03b007e4b8c498492b807600fc971929d13020de449842bd921224ac15e897e8fef1a3c45d42bd8cd60df402085e900621c444d389bb1196258c11a82e722d617340eb87f7117a218c3e487e10bc617941308309061a08941fb82bd260705448e752f184664bc41ac492b807600fc98092e312554c061be92ff921200ec01f92e3008217a44938931129a45ac978c663232947c636884f10e4924269788908921b47c414a4909807e00ec97d88e3121223441bc88da921301042f4890900fa005c037803f00764bec10492ef11a2236c0eb890ca327198c8c9490d807e235448681ff20bd4bf63318734a5df175c97752fb85b608f413d52f98e064b427e6d06d1f9a0cac82f47cd91221f3297bd0771f6a0c1486652f58076010424c845ca5e710448ab52f1807a00fc373917ea2d708d48b552ef8e0a4b3a976c1f725d70aec14a52e983ae41da8ecc6930d6522ee39a91d9117520964488824a5cf00f401d8015002606840cb8557030146568ca87f685f70bec37152e5846a0dfc1ac52e385b60a02970c03d007e0c4a96fc03d007e45fa96ec03b007e0b3c11c827aa5b707fc83247cb90ce22943e552d98fc20c22951c5f925460d6296bc64f0d6d1ff63eb87fc8fa322f43e852d5842a39c295dd2bb00d94b4e03692bb016d4b4634a8752a59f1a4c3014849909222f442c85a4a59b1a5c16a86b28bd3175437285e890d32244434477f808a22a43bf80cca5971ebc0d6482f8d0e17da3b7c89d0ede01b23d9c82f034e201c3d952c989224a3e947806ca58f219c45288b2a58b0a7c10552a7835a4a9c29452c390821e564548794a58314dc04648959162225436452bf9c360cac73a52a5834e46a695287988f17)) (q (ReplayFast.packedGroup 6 0x19c03581d90f7a1e443be946d824e0024058546b89f204faa34c4ff07bd519e3de8790a8cb0cac0df8202a8bf0244a2f4781a5421e02a14c127285204daa31c70b0ea5033e04880cea8bf0334a2f8780a8c3042c0b881370f321e92a2fd2a10165517604d80ef01a5516e35e86c528b31d148b88358a8af08b40f85201a4021ccaa2ac1492882042c3c18799026d4b261fc85a301d64b22a29c09b018951462b7937aa89f12e4283544d8b064e4aa25c6290e8951263ba889ea88f0ba48c75445a58e1782a21c10b0269510604b80cc9f3f00d401c80371f3d50fe1fc8eda9cdf3b2c73785f51dcd50f63b6880b0c4d50ee9a68736905f1bdc912920b105d50e62b78452a2ef0ffc8bb5437837e0762a1ac26f03dd4a566b992951acd2ebe331866b175d50ce37d93faa86312c4267542f82ba0502a16c0f101a950ae09394298f161e5aa13c7e30615509617293d2a8470e24a10c36b06da1b6c3278752a83f1994a01541d8ef61e3aa0dc40f08614ede1c693b6816b039c24988290169506608c813ea82f1afc319854aa82b1d243148732a8271bbc9fd51e98d1e47a2a08c1d70bc5503e1728896a81b12cc9c9540b86ea45aaa04c68f0e91501e3788896a80b038c05b4b998cd22e625e2c6630cd62f122a6c4b30a99500e1da85e4a80307ac18d53ff85e24c3c8df53fd83fe422a9fdc7330eca1d1a9fcd30f06dd48c691890e68eaf14b49f1464b8eaa1d5c36d864aa7ef1c3437153f58cea4fce374917aa70f1b949c353f18c6e152a9f7c7030ea94fb604d802ea75f1a749d753eb8cd61cca9f4c38922c61d5a9f3c387279d4f961c382cd07314f8e38393dca7c31c0c9ee53df8a2a13a29eec6e70e49458e32791be9aeb1bfc3808d748ed3458c3b453db82b604f29ecc1eb0bd52e663358b98a7af1c3430153d58df64e229e9c5cf0dfe225a9e8c2f106d5475e34891d6a79f090c8df53cd90ce1c6a9e5c0c30cf208e4166827ca79318ac39953c790061e3409353c58eea22b2930d26103494f0e04580870a854f060ff9096a45f12c491753bf8dce0c5a9dec65504f94eee0af8140a7731b2c369864b0ea54ede34e824306d11f6e1a287db05954ed604084aca7670bc418b53b182ba04f29d7c38b0eb14eb63c5876aa75707ac9d4c6770be14e9e33a83c0a74b4c848ed8908a74710649bd53a182f64e6a9cfc4b109994e7611e9164a73710642b68564a7330bc43715397915e169a17fc83310ce225c26782ff0e354e561fd8227251e123a9c9c6ef26ed4e463b18732a71f198c399538d847a46fa9c5c1df04f14e262599376a5f7106497d53878e0a487a9c2c6f90a224e0e9bc85a6a7030e941de537f8e121a643a8537d870e4d129bdc679018611629bbd33722c6152c45f9376a6f3216c42c876322a645829bbc6330e8520e61da84b1099a20c441c936b89ce0f1c300521f8c02181c31f869b243e4dac10453758a1e1c5a9b9c69b0c014dc60e581eca6df05ec8a7536d906e22da9b5c1c70bd54da61d083dea6374c8423c931b116d0d6e39a927706b54d9e25b8515256d4d9634c8709080618029b1c6990e1218029b0c66324314d7e1c5927ea6bb414c82584631eb94d6e45b8732a6b306e42e448b191621c5c9abc86d113d4d5682a904b09be3f2a9a9c1b90b950eee33a83bb22f54d4642886c8a56f0ed495b534f814603429a6c76311414d2e3068718a69308f41b75279a66e49e28abc4b70a2a455c9a3c4e7107a21329a2c24322c91f7e82e90550e2a40c2164c76d0fbe0b229a1c60d23c719948f152b7a56e24229a0c8bf242e24228c4d18922914cfe8ed873aa67b19ac39d533b8ade172a99cc56d08a54cde90b8763250d4cd609c87950ec14cce2998728a663028c933532f8146034a996c69d26571c0c3a8532985a60b4404653278d3a4942992c38b26471a743ab486b906e21aa990c6690e654c163859190a3ef19a48fb9304a63f03d406a531d8a3e169298dc7670b494c1625b840f0a954bee2b4855ea5c708b40fa52d38822152a962c2d905ae023295bc4cd10662132942c02b0279482608c813ca3e3147c38b51ed8eda1f7c16544bd8a0a140c25e813ca3cf162c25c855ea3c70ed42f04823904620f427351e181e603528ebc23110f946e685485f5225546268738715228145de1d083e2a2b7456c43751518a2a1c5a484c40f22ad0af648482bca29b00cc969514b8e5e4a127cac69123c5029e02680a6917b1cbc8a648b18dfa48221b4c72d06d122ae34791d69153014c8a548a58e624542451c58522ed22761c091889137173c98248998db247c2449c047256d20be2e7882e912319cc971488f8ce64bea444c0512589221e34291ec910b19e48f3488386fe478243cc1851f2921de27791b88bc317342f04127806a049a2fbc5cf0bed076e01b81da83b300dc0ec43b780720eda05ac033016902c601980b0816700cc05940b7806602da09cc047027104de02381368277011c09d4135808e04d2065c0450195033e02280ce819b011406642038092080a100c0490401077601b81dc840b012410243d380960f4a1eac04b07a90f4602583d087af012c1eb45f98b9e17e2432c8b110c91dd645e877490db22f44364839917a20e2008c88900212036444880c8f8722243e147bb91121eea3bdc8890ef5218644488788fbb) (ReplayFast.packedGroup 6 0x21262598848aac3168c74b4e8b9bde394474583071be5557e13f954b04f955763518e3caab737b40a98e3eaab3109c07380b6aaaf0c0c0a88126aaab051c0828134aa93175caa483b51a6e34ce3058d32aa93185430683b51a613b162ea85d718ef31cc63b860f18e93b0e7618ec507e63b6a96ad54925aa3972a9ec157029e37e2821d043041903be077953caaa700fc01d827eaaa31dc438a87f10695553e071954d812602c2aa5c5d50bb6515a6fac1630a8532066408c7c9bdf552c6fa83011bdd552e18183051ca55526110821b1c993b0e1fd83f71d85551e0a992baaa8b038c0758dc0a8db1dbc3b587790f1651b2aa1c44d0785550676d85a31dcd54fe02480451ba954f604d80d0aa7754ec74182171ce154ee112821b1cc55476201951c9bef37e42d18df6aa731e6c09b551baa361eaa640c60b190154de63a860d18f554d60718093016254ce8e381a6a92352443d45531aa5e364c30a8d98aa5f18343078d949c73177c71c552d829204daa95c04b008e3822a94c0e923d9549e36b86dd0bae17641f085089d3b3bd477587151d39549676b85a31dc5548e31d8550aa433b1c2658eeaaa3f17542ec83c0aa3b175c2ec84f307c5546e95080b0aa33110420283bea90f0cac70054699cba37f41828e98a7b3101407d844309593a4672885df1d214ad607d94869dcb03ec2524ecd8e7e350495a4e139d9a3b9426f8e12a54f04042554f7582f205d40174a718d021bbc3a24a1f8dd24f6202ac04700aa3d424cac31d2a2e19dc8bd45ff82be13e42f3c4030a7d015602a804b1ef217fc27c8f7f132a287c7a48a711eea45541d0899d0dd2179c7c34a71943e3d240258f790bfe13e42658f7e949703fc2524a1f932a012c7bc85ff09f23dfc02a91d106221b9c3748f611ed626747ba8f870e2a177c538499d87420f024cac04b1ef217fc27c8f7f09fe3e1402a80491eca0f6c20083ff23423e1c7be8f751ec216742ef84cb1e923e0c8e881910dd2172452545ff8bfe02240a045ff8bfe3dfc0258f791f0e265409f815b1e92132c9b48f74932b015401581111e92287c2f386e9078226522f3c0551ed61c544ce84cb060a3dd47b085e70781287e0258f7922aa26562658f748bff012c7bc80491eca3e1c02a815f080604fc29f81110dce45543728f491eea3dac18e8f61060a177c4ca405580923d940258f791bd637a402a815f09f2100c09f802b293617fc1f140559bd237ac0258f7900aa3d740ae8a1f00aa50bc7ae4a1f8a020166a4d813c80ab015402c45fd810e04f202ac4d51efe17f47c380550e2a3daa0d6c1ad0f56015e3c5812680ab015402b805b254d01667bf80491eca012c7bc8a1f0be617fc02c8f86a5731fbc95c40599bd237aca4d85fd00963de402a805700b601647b58715027e02240ad8f49035a132c3d68f7510120e8431285dd0781287e7bf80491eca012c7bc91771eea1ca48d08f610bde3e1c2ef8a1f0a2a29c22fec0491eca012c7bc8deb1bd2166c2d1859f1efa3e14200946909fe46cc1f2802b005a17f409f8087010208248d384a50ce21acc14c950ca3a3056c8e85517838e07b2303c22b0c0d459617b824522c9545633a83b90be1544e33c827ea9e31c0ca78551182f615b48a751758a3e1bbc8ba85a6aa1f03c49a7550d8d5e1ab432b550b956215fc55b550990161e42908c6e12421541e32a8245048e22f2a82c38910bd4dde259858526ed540e16d86b2aa031bec3a254ff8832157aa5cc6630c1a52e293cc51f24f153f637c84b726ed53eea7d87290a6a14dc35dd28d0d731aec31f86b8a9f716cc39454f98ce2126435854f782ba04faa7ad1db0aa153ce39991db25a553c61c487529093212496954ef8e664d3438b54ed85ca1c043ba535b90a219749ad54eb8b221d62458c6830b9e183c45854e990da22b2a73c8b510f61a92a72c38927dd538e2878506a423159c20f9210a9c312e428154df8ab6453aa6ec76f2571536e33b827ca9b3103423754d78c2a1c5aa6ac58b2389534e2c592faa9a352c438b53578e2e4d5c2fb54cf85ea045c18d54cd8e8a18d41ac54cb8fc6219c44b830b098e1c6aa64c70d0c01531e34986b0a98b1a5492854c390fa1ed2a60c58d0ea152fe1728774a97b08cc1ac54bb838e0822a5cc8c310d2178c0e98314a96f1b6c18a54a9a952230aa5ac1eb0cee09e2432c865111952ce30a85e0a963219445054afa2a61d12a56c2f502560c5aa55c28104fa077c11f802ea95321ec35354a786ea1cd28bad1750e8552968fe8742a94717d48a354a189724e6a9ecc67727b14ffe39893fea93f03740d2549d860a0762a4dc11d02361b8aa4cc3d10f0f20643c354978482081c34d82b0a8d7057ca35445d8c7e193422b445588ba191422a47b381d61ecc246549585ee09141b75493824e0d143f98790a9231e5409a548f8c8e195422c548d8dd217c23cfc8190f3d522e34c8758a913168c8a051b9820212b28a1d1b92285521e22384aca90b03ec2555483826a52060078200a8ff0c0c563547d8ada4e8aa3dc63f0c9a1162a3cc08b010612aa3bfc0970efd480632e9200a8ef0fc43b754758c8a195413c54738872112432b434782a6041426f813880cb06fc03180650f8a1fcc3de8203068e18340ed547188821292a29c0ef28a551be08f86e28efb16e429d406b80d2))) (q (q (ReplayFast.packedGroup 6 0x45cc2f5568b83c600ba1d1c3a307790ffe2f585ef07fe0e8433a83bcad131bcc28a871aa1c7058c09750e180a60f7401750d78bce1802436c86d1115434e0af813e9fb7438c7ed84e321ad3ebe8708faf0996434ab43c4b30aa15a16ae1917aad070ac493382b8ad0346ec959850cacff07b42f5483f896622521b8d50724220dc2276c7010b9e0f3cace86c9066220fc276517383c645cab3ec2db2c3d4bb634986b525da4b3ab25d07904b63c9aa5bc6cb296d4e2e11d938aa953592ca54567b8d36180ab3cc14102b60c5a993c58f264d59de34b82cf0ce61acab3ac6350e8959ce33185e2a42b1b8417a92150acd59c62b5966facda3dd42b085630982107c017566d897e10742af566b8832030c33c845aacd30ea49b1519785e24d2224dc49b232d599e20e841f1eea00bc095819aaccb0c4ca3a827703121592b26c673047a09e2486c1ff121a5932b31d495269207baa54c6810cb629c430a94a8acc31c0c3a9565f8c1a11aab2ec2390ce6195ab2dc56b26dd596630a9648a9a712e4a6954578cf2544ca2b827cacaf18fc3658752acab15cc3a856538cce1854b2494b128211f3e1bc8231057e45b495187cf1171594639c8744a563127c958564fa94e49dca05564d8c1611aaa5ec2e706e652f2b25c2bb0729592619e86f50e3156762e7959ca7f31cc49fc56158cba5852abec21b2af900160258004a9270544a4952c982ae4b228abc6f322ad4c3e398930ea3bb103c8ee562387fa588aadac0e32b6951560859454a54b042c95254df8dde14f2a4fc155293d154e2a994dea8b718c4a2d51c9806a4722b1fc2e92c7d54063409500a537013c94d426782a2099aac8c0e12b21565e0709596ab130534ac45647829254d2a2fc0db28bd527610f949ca6971bc49a541c58ba60712b22c4070a7d56960b295a4817b106c05e55a982b656a2accc5b32b31292e2df8a4aa86f0854a1b54b38cb652caaafc6412abd590e33794c6819f036c0675435845a50d25ccc65d17312f1632e8bc491371bdc44d4893828e224a444c22b111121de1d28876a97708a4a5d4055808a01524cec3ff13395906203951ea9171c24a4553ab8dd24eaa1d3c401074d47361ff91cca36b00fc8da563f84660e041ac5615a3f25402941c2f52c294a06907928102e60dba8a5c0c30baa10648a5845b0cae05d40bc83b9250558f63ff88b90e6d54563819252847f1ba40f588852a2a08fc11d802f05ea04ac18d563bab861802b1cc23d2c6f0e241b454598c5218bca2c5635845a07b2b19c3f901da1d82b18c4090a7d58be045808504de50d401280c4ac5b022c0448209005204fab15c047029a1dba9f9c1ed27e607bab14c6e50bd5589e07a932eac4b14b42825623844e58860ac876eac3f19cc35a561da38e470ab0dc28b2ad1586631f864f04f11f763ee87aeabbb1c1c28640ab81f65772054c0ab0152195ab0bc0ff09595856179802eac2719c432b48bd917a05f401756118cd2103c215529b82ba4a6ab07c70b25a14e663989398ac1b4d248d7960b82ee05cc9035609ab16029e07980a6ac0f103421556058a3e1c6c35f84cc9133141438388990a05580e20083e0ac032ccc5928581167d57fe396869d0ea21b5c32b42b7a5561e54066800902690abe15b864f055d57f634e8699181557ee2e7867f10fd57e658d858f162d57de2b185650972165aafac2f1277d57ce9d38458abe322d443485e4abdf03c499755ed897216442af528985aa4a22458c6fd0a2a22c2af5c65d294d02f605e823f015957a611a889cabcf1a4c30055e58d261ad2af1c0eb29b9578695095baabbf19bc2f555dd88860312a37c12128dd576e04880db016509b61368656abb30e7cadc55d780720fcc3b85455812e03740a4945528c215dc9525533aa6602caaeac4030119564604b9590ab3f00cc07581492b3d54bea978b52aba7012ca6e55d1884202caae7c69f0945572601595c8ab9b024cade55cb8126039c95d95bc85031e443f9834a84ef09dc3238280ab9313e41ef55c788020f7aa48d491034956b6ad68126ab8b03c406955c387420ffc1de55c188861292adfc4070a7556f60738427016556ee04980b2ab730fb41e852a582924a9409b55b7826a0d243f9879cab6b119ca2f55b38122036c06655b18cde1acaad7c1a524be0d22ad6c78b0f560692ad5c40307bd56a6088813eab4f2494490808cab4b10242df8540a8ef012ca3b55a3802a007404655a18026006c046559f808e4982525c4091495567644a886f0bf5028604f80a10cad566e27b9418ab3310240af84f70a75565e23380ccab2b03ac0708f56aa2f08a4a8b55938f5a0692ac8c4630199563e041808b018a009c1de541982be5062ac6c3a50785562e14e82a90cad562626f8136ab0f03ec21c80a10189099e0838305024d097e12f862f04cd56160af84f7027d560e02495818eda55fe3f98344aafb01241f885f50eda1f14101557b810e022c1e0802b025d55e60168029078202240975577805a07c227ec14902164a9409a411d89fa047409f557582324aca8c6c0852319076e10a81bf03b5001640a8771000a0f42ab9c0e929b955c625584a52adf19c422d536987fe4da2ab6c02501a155ae2028441077955a604b80caaacf137c70a55659b82168c6e155638146481a712ce270b463892aafc6532abd) (ReplayFast.packedGroup 6 0x14543ba9290ae3f1994b8f56f79ace5bdc6c957d98c2a173437788c3118221a443396fd112d5866332940303a658643595695876a0afcb4a4863a316218abebd4eb0c9a57b2beac691081a21fa1aec37706ba4cf2be9c84f2bf71044afd57d18b261d52be7c2db07315f3616a82ae827746a409d57cb894611ec88557c9844e4982be3c64f04f953fe2b694feaf8b19bc8bd544ba8961ccabe1c2ff11655f0628a9110af7f0ee41d543438a460d0c38d57bd82f2107c2b3489b8c1a226abddc22729255ee6339827caf6f452c16d97b58c9e4902bd9c60d28215ec634385fa8fef0ddc119866b0fed5ebe30a8d92af5b4dac4598732af574da49b1536b8de61454258883d26d55ea60c38b450cba1ccc5a2865d116a21ec5a1922d8c1e48b435357a78ada59aabd2c377267945ae1ba916aa2af0f3c8ab57a3a3b61532bd0c10729255e7eb4496dd1ad15e7632e87331166219cb6e8b42af3708ac1704bc5978a1cca908c6cf0baa46d418a49919322313c63892111a3f19a4bc44d0182f64d22458cd0b1a4634044588d2090d7342c68f8d230a2a21aabccd5ed0c9a5d42bcbd0f921fe1c5486657958cca5e0abc9c64d2f0d5e462c894c4af1f1c2c371435da4ee0d72bc6cb95178619a4a09578b808200f47d7568bae7a5a2abc4c57327f55e1e25c85910acd5e1632a8564a20f00fc01e831aa1db1c4429c8bad17422f0428a847b220d43ae388853921da43ac28a8d6b08f634f2a75c70b29d55e0e1da880f1066500c8f181d30e2a0c4c09284d2af031b6c3ac577f916e4c82bbed6f3116558ee349963aaef7173c34581ff110158eeb1d917aaef30f1420286b0aeef3f0489f84cb22415dd62c292f2aee7225c90b93f0aee3160c9c4576f8d1e1d12604c68f181152bea5788acaedb1cbc34b91ac895312a496954cd8ff62304a66545b8c72516a604c68d181145aeb1e916aaed72d2459a85851635492634b9248a81b33a467a940d0b0a3362bb4d0f921e2132c7da540d99d2503467a565d8d2e5972bb3c4070a8512ee283850509760f82bb2c0c303395d8e52f8a3314065d863779376aebf02a40c0575d8c1e31b2badc17b27a15d6638585910ea95d5e2b9937eaeab532c45957538a2a2eb2ba8c59124a15d3e11f8d7cae9b0b3c11c9240ac1b0bc411e960d110a077c940574b880a0f12ba4c0af04ed5d1e399938f0cd2347a91cc4b3242e1d8c91c8550adc704140a396e2865f0cbc44b5745a1c218029a2d6b708b50e361c69344a97f1bd4a5f57438d321802a24c6f328924542435c6150cb60c544358316ae83101c1e2573f8ae6522ab9ec041007e17c2435c12503a6133c43585e2ad175a2c2f5573b8aee4bcab9cc83310ce1c6c35f96c6ae6f09dc0ca8312a56f12cc95b573589824e6ab60c4b12d8140ce7849037084e40cab99c4b127bd5cc60e3827aae5f15a4b96c41908b1098e13188b4ae5705ec0ce545188325142b94c5cf0d12104443e54078b9e501ab93c5152d8f5c2c266548d83d65234b6394008e2720cc2e691e3076a225c38984cc8fcb1f9445c56b388b25acc22d5721a3165c8290ad2152e4b194437156ff85d25bfa987c7070dce0bc49879710a42b0bcc90a572389625b12b90c6390d8a0d62b7fc4b12dfd5c7e0e99402ae3b14b4383944eae37022425357198b024bcab8bc2072cf55c562ef83b6833300ec01e8198ae270feca6e571185e20dbab87c3fb0edd5c361da9606ae170eb48bd570982d25ae2b83c7050c015c160a884ceae071b4c36d8726ae03103443e55fb8d2221f21abd23f0cba5ae420883572bf5442623d9108adff1c048c756fd8e2e1314a5956fb80a2014c30456f98caa09ea3e1c2010f861e6ab4ec67f2d395bde3079150a88f1bd4a2356f5ade622cc39b56b989665ae2b79c6f505ca532a443c1ff110d20a6414848cade3071c10556ef8cfe183c37885f8addb1c2ca7056eb8cee17b2b74c56b02f65352b73c56b02f645cab72d2ad034d54ce04980e32a655b8ea158134adc3041c09341ad820e053c0d656df806a00e426856dd8c1e1bc438c56db8cea17b2b6cc6830d4d5b162e796c485f700ac01682faadaf11ecb0356d5815e065a350c3b50b9a103c32f8869103e21f48f186a108555b4e37483ba825704ac18956d1899a20dc36456cf8b9e1a2443e56cd89721b8ab65c3b922f55b261da94b2ad8f0eb409284d0a2a31bcc8a842638f9a098a432c6830c2a196c1da847b2966219435256c58dfa225a0f2c56f01865aec0f256c38d321c2430156c18a2a133ab5fc113025d5af620383bcad7706cc096969ead7310442a841e58cf2193ca3d95132aa6079424d56b78c8a195413f56b5807e00ec13b53df8de64f7ab48d2832d215ace24a83c0ad6300ac0c056afa8de0602a00c6e9280146ae33891aaa81f1bd4a0756adab8617b2b55c4c70ee95aa638692cead4f103421856a581f20312b51c18904fd19b6336887cad430794189569f8ade030c0d0524f8d06493ab4ec60f0d4d5a6e121836cad33541c908836ea2e715842b186e10caa0dba227c6e922e510f621e844f0cad5a5e259840f0aa15a5632d8615296621943534333896617341da8332a13b18fc7f5c64d08a50cce2078feb213a1544199832f26a15a4e20383c0ad23078c18a568f8e0a180ab46c1a101f24c1a8b9c67522f6)) (q (ReplayFast.packedGroup 6 0x492c32a8c090ace15cc3a18ce9917e1d8cba34ce385b6593266cc5152d8d32ee1668eba8e3b1c4429c86f519761854b648d0b1a421454b77910f064a1c72660c4b927ed32f619e838105d21bbca66945b2de532ee6ca8d2326863662658c38105d2157c2b2857302d25fac3a34ca9afb229c264ec2db2c31297625984b11ab9217eb4286048a171a3458d44ed8c1e1bd443888672dde0c9438c4357902256e20d5c50b15f213b452e8cc1196206ac65e865d0e6622b491f97ef19760d5c64e41ab9962217c93f960f0ae632ec6548c9d0822455a008c011035533062858af91982297427682e9166a2d14259865d0e6622cc45693d3247e5fbc5a14cc194ba13b442f8c6fac1e164a5e0c8b3115a225c91f93f094bb13b45e097f1196106ae3d781a98352018c0d544ed95ca297463784ec992722cc43388b510e635a46b596ef064a5e7a276c2e909da2ca42588c93116620f4433831f2d122d0c193948b0ae64f7a649cb451917197439944ed90be49fc2b98b4316522c6c258868909d929766378a5d195233041c18be9191622b48a99205193907a60f493f299175e949908b812796324a52ec71118de14e437a82e9070235b4258851514ba3684774865d112e512445986152f4a529c6cb8bc3143e31c252ec38106fe30a416a8a5d14c35e949908bc32796349a52ec69f0a2a12c41c08a6114ba0dfc17486f5116a22cc3e6883d10ce225cb4491510b9a18e43158e7d064e0d0419f833d1b2e13ac6388a1f0cde0fc43748bc3059217ac1bb80e503a60992637d75915ca2f061c08b48975b4c843b2920497431644a454a57a7222282285c50b15f11b26a2e962708b1142e3648bad19c61c44285853919b2295c88885151ad6293c6b64a5799de1c4429c94d12ea64442285cbad19c6322c37a850b174243bc1ba8bc1149e31bc6a68a570d1a52ba5e0cda11aa244542b697cb1a4d2e8628594d11782293c5e1450b8dea3af42858693174232e63399502974353445d0450ba9a212e4677850a99172eb467189b713723304a688b8121de0dd461d8c8b197a52a45388cb9117e08fc3b193211925322e67194d119de2e025d6cce319161c44bac8539222253446748515175a33be16d839499171c44bac8c8a977f08d4bea4ba197862efc99088ad22a61d143468ba0977f12e43978bc3172a2e849cd91ab0d1a05a4117889c8a172f0c5df850b0e5e2f0c4a58949177e2e543439225273622fc0b4817902ea45bc44e8883240e08bc5b18697235533a6a688a9d19de522c34c87090ae61644674856d09462d1432e8733116a22cc434936b1a1643acb6483751ace287c62e4ce98e22522c2c88539221a33a428a84a31ad6342c8848d3c99df534454e86f519de350c74f856d1d6e34846b4932109624f1275bceb70cba183c33f87332892480445a88b31a160aec434887310ce5b2423596492dee304462e8ebb847252d275bcd231ad64c8425896c511653a7e3888539221a14546b58d690c1e444a677c4b929d61644beb864d0cfa5ea42b34ce9af5659aa671c6c705c60ba41738c3b19c65d6466090ef06ee2e046748cbd295229c465c88c10cee20cca464ce985d243bc1a9900b06ee2e04be781872229338e1748cd98e22322e29c97c1195129462c896ec8d935fcc64586f50d9233a42598a5119ea3aecbf14a5189661bd493f8cef280e2134528960f19c65c6466c4d438e2214e42e78eb70a2a35a2364cebb19161bd4bf994d10d92350c259918f2fc60dd452f8c71281a2f0a6a1c6c91916360c74f8d7f149f1a04b0a46c9afe6534475d8c8b0dea350c25986c9112e214445992870ae6217c527977c9a87322c5db8d432ff319cc16d97f78d2a1aca645d7f3191632c425989b9136e3aec88a94d10ae22e048778375187608fc65c938f1166225ca0386ef197649fc66057f3afe6322c88a90ef06a6402cbfac187072d548ea918360afb706740b4889cae9f49f4bed88c10c62225aa06d7e3112e298c459938f2642365c11f8d269d3f503437a8ce91b0653445db974f18c60cf41ba94cd1d3e5bcaba7c67305b65d3c39988b5115a21a440f91530e8a18cc3478c15279608e468a94b5263235f2ba7ca33146a19a4331974f1a295036174940caefb12cc8c7837518de197439988b3115a501c91f97ef18d929462598cf10cba1ccc45988ad112e501c91f863719de5cfc2a54a4f89665344bbe865d0e6622cc4568897280e48fc2e68eb92fde15c46c98bbf149e294411f577d89662f0452b88b3115a501c91f97ef1b31295e52a8a57271e4c846ca823f1a45350ebf986f519d235fc32e8d4318c60cf41ba94a71d3e5df26a1d4d1176e35fc32e8a33146a1ccc45a88b310d2219cbfa88971a865bf46be823f1a2a15c42519108adfb1854b7e57f59d725fd42b854d184660ddcbd2927706b152ce30a94d129655fd65198a350b9a3a7c6be8377047e2edabf9c2e915f15fc666086ef26ee3272bf7c4b3291615cc9698b1aafdb08cc336c40d0cd95fae8b88360afd355d428657e78c6a0d82bf2c1ff2ddd5f8e44a8897117e22cca25431f90ce5c8c18f9688afc345b4befd4bf11595f763779256906f1b242878837099d5f6e3a1977391825dcc45f5449896251223e5c7cb25455c9e2589726ae1720ccb8584d2ad8f1dd441896c6a4ab0b5492a52918962) (q (ReplayFast.packedGroup 6 0x5cd241cd3210eca353218fc31f0e3a19cc16d88b12fee06ac1be88391ada31c467a83752dfd20e641c8af891635e4438e82db0ce60c7c0d5838f047209e40e98af905d220e45308c7111660cf41ba886b8fc60c2241ccacf0e570dd465e471d83560df415acaf9056a2a722fec6e919b1142e2b69764863f1bd40d5837d15f20ba4a688a9d06d22c2c99088ad22a60c7c59484b11492287c5a0431f86fa0c7c2858744863f0c7cbc882db0ce633d41c78d2714c208e450f88b504f2365c434971e863f15b418f436985b619cc92083338c9e1aca18fc4192e9a57b41c742b585d253420d5c1ab15c90ac631f871c835717f40d5831f273a1b6c968938d23020ac4a4587590c7e19f415a872b07250ad615d8b452f3a480419e975c856306ac18f938d0bfa4e7436d83330562459417c918102ee0ad410883690ae24454855832521c90da60d591812fea490c16c867901864e7436d92d106d2193438ed47b08b610142554369847a0da21c6c073025d0ad611e869926c6164cba284f3007e263c442833d0ae25e2a158c1ab063e46040bb83330bfa4e7417c823d22ca1a7416682b1056a51741c691a104ed0e3616696b50b2643849b14333835649bc18fc1ab063e21ac1b6864f0bfa0dac36d87590ae60b8c1c683330dea2e643998839065f12cc5e0431f835617f418f838d0ae20ccc1979245249615cc0b48b990e6622cc456923f0a9a318c5db833d18120de436196f2871b0cbc0d5838d0e3a21ac8b2836d06d6091c36982f919dd21ae0b48333065e17f441c84b3247221bc4358b450cba1ccc45988ad247e1534b4385730c6e522ca0797e518d921ae2598bd916c645b4bf088ad0c6e48fcb434839863e2cd238ec38d063e0ccc19781ab0bfa1bd438e836d06d6193c17186db1b261d642b984b317822f1238ec1690bfa20e42b9948b178a22d445988ad10e6219c91f871d09665a1c31b940f17b231b4b2f8c6a8e3b318c38e8d7e871b0c7c199832f035645942fe838d248a492c36982f90ae605a40bb8d69107335745e288b3115a219c91f854d18c61c76b2c8d7c863f0ccc19781ab0bfa05ec1b6836b0c8e193c36986e129d64e84251871d22f64da49b188b126420c7c87690eb06f22b3a38ec5fd035605ec1b586db06da193c3ac85730dc24e84a758333065e5d1c5a288b5116621a4439886710721c74b7b483990ce1bd49b588392cb2359a199c1ab0bfa5414b07942302f6164a197c1ab27a205a4637832f06662e6439988ad247e35aa199c1ab2eb62cd2197c33303565d6c9e8816918ba31bc178910702e646fc12385fd22ca21ac2598a5d246e0cbc0c593b2865f06ac17893e70bfa1bd464991a50422252c9f588b3063e0cba649c4c30042113a52ec2f1220e1c2c48293fe90d7441c51a844e866706acbad93d102d2317463781732766062c0c4812d027a29740d5816918ba0bc49f38c93096648e455b886f06662524435433383560bc488391bf048e194c32793e722ca17f4385974527324ffc108958d06662932649cd7f1cfa305252ec1ab02d231749d98125237e195432986470bfa523c22d8405075a0f041d293990e1629745e2936d09a10c7e4598c93063e2d0a6c9cd7f1b323052637c1ab2eb617f46379504865f3ae47f3832f21290cce199965f1a4131760d591bf0c9e4f9c2fe86cb0dd24b443ac857318ba364a73ec685176e35f4b4a8d1498bb357462e8d998d0a2edc6be82bf0c2a48026c9cc5d182935766bf8c5daf462f12627c08105c1308616d924298130de48b68eab2fbd29563868c4e8bfb17f45a44a498b9a4f149c74949a642476cb4b45fd8bfa30242a289490ae2317488a4949981235742fe8d93129206ac8b286f51b32365436982f923020db41238cee929330246ae85fd0dea06ac6ca8c212302263c4a48a552ca629226c9c6710bfa1514bb18c090dea06ac8b28c211b32365436982f906da5b2c1238905005d30868b284b30a8a4e242c18d9905c61b6c17c8d9506da193c1238c210b9a173c94a97451b253086bf18897070a22cc6104d9986d636560b48d42981335742fe84b30a8a1bd40d5916524964df40b4817702e61b4c1718c091ad215c47768897109a35aeb4b8b0a9ad34f2c6774c0983564df41718d5d0bfa15146b593cb181206ac9be86df22ca090c16a869725b635a26b5c4b32e8e22d44598b41161621a43894d6984861cc43389763250249226aec5fd03560bc41b5816927ce1bd46a1d239156e22fc6a6417d85f205f41b54cef8cea5cf4b3f96cb00ea00ba62ec385156d304612b8f3e98132d145a08a9d2ca62b3a2fecc5d166a06ac8b2975b02f60db41b5924b0c8e193c32a86d30db61b848bd93a12b86180417181ab23021bd42fe8c711786367419e916d06f2173cbaa45fd8dc2159c2b981ab05f21b6c36991810dea30442fe8c0898bb2cd40d5817b06d61b8437a8cef1691313e349866f0c02313c967485f8cde217a627d4bb2d59308ea1388b29297252c2274c21a71e3082608c6d32e7a0b8c0d591810dea317419e8c11070a35346a18c4e9823304461184b10b9e336262ecbd9070a2642627d78d11820de4b79483998ba31ac6278515107135361c2976e981330243a145fda2f6570c25c88c1117e1d8c69e833d2e72143c2f585090bfa07b269ed321189d33be0bd93a106da) (ReplayFast.packedGroup 6 0x12bc2b9857f22a6462c3a2863518ae2f141b043a58702453c1d293fb0afe312a1d2c0c308324e8cb358405078200b41d2914b28ad453e88993fb0afe315a568cc6306ea2b428a5c22f1961444e2bc93faa21f012402383388ebb174c2e8875d0f5606a472351098576493a876c7451a9a43ae3468c06a12b19a4b80472b8e56350e1c086f505d225c22a3d3fb264230242a388ad22a6462c6a1472b869a1caa7f5c37718c53f9e326845a9d7b1bd473e4ebb815e461275bceb70b493ae628f97830e353ade2bf8d449d3f0d0419f92609cfb0ba42bc84b32e9d379e2bf85a49b9315fc91d4da181d249826ccc4850b49364e346857f22e935f629f8d698ce212642038feb29f134569a0874a906f066c00885c5024a20da254c98f0b0a12a213cc23904f1330624c8d7c98c71bd44aa4c5b98b65aa46324bc582d2158252ac57f08fe16924c7c68d0b0a1d2a4b7c68d0b0e1d2a4aac2e90702516439a896f131d1cae39589eb18c60e0439f81b912aa293c6788cc092ab06e439f8cf11a420aec38881b90ad60ba41c094d10e7e0e5c1c782cd05a2345420c88b11b2615cc973927d118622fc43d8763178a25542e5853f00ee29524aac47509362554340925c978b10642b58073025a059c2d98a5594aa2f1268ac7110ad60e0437a8b991a2a5e246b64d1580f604b4b464c63837234546314d678372162c2b58d691acd365e322864d0d653656386967a9b2715a497d8d6d0b8a1b443708a629aff06e41cb4d7d8ce249526b6c5c52c62171a6b5c26904e2195a6b4c1010b8d359ea69858b0ad606e42e285c70a56129a6aec1832d4202326a8c38f0731350eb3a83609a7b0e3c1ca4d278d4e1a94b1987168e571cac57b4d2183720e6a654c39b23960e5a395c6f513d60ba41c08ca90e5653445bb8d2119de319a691c11321c5348616d8c570d1a1d1445f87632642313468fc4990d7118163498604995332a459d89eb0372345639f8cf09a1715bc67ac4990b8d33c61cd839719d30b541c74ca9870229c445f876326420ba4a688ca919d2345c50f8b9299df0e045274ce991fe240459b823f153533063958ad4997b17341da96d098e32e4450f8d0c98c715aca6a8c6318d71a043468b2098c705a41c086f50e8a227445f862f272130a634795e8984b191432a95530c9a0b34a3a92db03be599a60ac3c708dd0bae2e982eb0ee902ee05d841b08b12fee11e94da97871c342834b958cfe48b2531c163062d295637494ad0cea116422980bb07725a4401743538ec648e41a9873693d706ac57249e9af265d424c8c6e92d1520e643385cd1071263ea2c965092e312cc604496f915a18d48c591e492070494189485f846a18c241cd6fd112d1c762eb8cc08a931a6ca6442b58eca4e3a0d5c2b503560e245a4871d056a06ac1c386f506fa36542598c090a920b8c9a445498966350c9c48c090a922a743629233156d1c7641c890303560ad41c48b49056a06ac1c383890dea0df4527871c907306ac15a838707121bd44818839056a06ac1c383890dea05ec4b8898f12de298c52f8d971a4e453c9908191116a22cc456886710be31c419e82e50e363a6cb558fb092df06ac4b88391056a06ac1c386f506fa25bc4f48669132125be4b7833d05ca2fea4f4c17b2f1245ca4c8c9eb13d24dba4b8c2b503560e1c1c486f506fa263c4b88d971a4e30a499088b511661fa44338a5503560ad41c4838710bd25c615a81ab070e26440bd86f506fa2fec19e8b950736353416d88bf12e21d8cb888d3c931f0ad40bd81ab070e0e244c78d270cc64e3c45a88b310d24d0ca0f8d9d03a61a4c60a8c7103ae338c5e14c15876a1774b8897830c8e5de486a498f82f61bd40d5837d1322318cb88836f184a263a41ccd151b0620e460a4a5598e20cf417283352d1207fc6b68a551b39217e6148d2702f60bc48cb97110dd22f0c117864f062a52ec42f8d9d0b9e1a2c3368d50984b0cf45fdcc0909622e546a688c1117e1fa43b183352e8e4c840ff8d0b14aa34825cacbfb0cd2542c9fd496f92de353445f87632e8e34f49f59321184a2e524b7c17b17b225bcb88499182f61bd40d5837d05c634041b7897192de353445f876327d64c845ca496f92e225bc5fd8d1f2a0d0e3600e838c931f263c4c84c6382f6177437a81ab06fa318c6748d4c98c725c44b786632f12541a481c2b5166a240c4829510802317442e980111c812ede05d844e8c6346541ac431f8d2656c215acbb718d612cc6318af905d206ac18f86f506fa511c1ba82b50c6215c45a28c938cba1ccc637c8b318db3bb444b4631871629245a08421018631b415d839105b203545a2865d0e6622d44598bc110f6225c3188e471bce3724ada86aa98db030c13b81eb159d31ae18f8b3498c706ac5db837d0d2a32e415a4c2583d65cda604d7e30c5618c4a578732976f0c7c5a486f5166a5dac9c4494b876a52ca38ecda1184a20e4691431f863e06ac1be871d12960e2c57c82e9168a19746048a1f176d3176b9b966498131bd45b18b40976f2adcb278ace96c719743998a49116a22cc43488672df9298699092c72d912976bda914a92971c7418f81ab06fa0e3c11c93cb059a252c52e8da11a4e298445a88692d92365ca5a8c71094635441ba847b21e929765a281ab06fa293a4a5ccf5149e33c2458c143246e))))) (q (q (q (ReplayFast.packedGroup 6 0x13341a0833f067a19643168987075a0fdcb43816b06a2049c19c878f10c2188c0ff8b7122f61ba462c4b719a5e2f1c9e58c309483166c25980c9148218ac31b85d10ba61ccc45988ad106648fcb6f968702da05ac0dc8e4703521ea4491875a94831bd425982e91492032444b884d11664a1c39b932127d615cc1ba81b91a16315469789a3943e2e6a3c9c42b08ea17223b0c0c9167d15460648b3f09aa1bd417484b3134606ac28f8a410ec215c42108b710c5618dc2e88733116622b44198867247e133c26691f10e3615441fb83b706820cf40b588070f26049a5b8c2e90dea032428f8a41096620fc3ba88a1115a1c6c19e873327d61974409cb8f1b491d860d5851f09661bd438882e91dda44fc41f8775112e2284418884d23e21c6cb6f84cf099a5cec1a0833f067a261c1fb8ff902be17fc2a1912f0812012c1cf913907a2204c40888010ec2121c1db49a38966032437a82e916e215bc5db88b3115a20cc44b923f05d65b7c31b968702da05ac5ee8eb0866f1bd4024804713460cf419b475d8b361d725eec5d1019215bc5db88b30fd2166c37a82e906a2443c3af87ad17a706a40dc8e4696ef0ba4972435fa3160d7a5b8cb7105d212cc37a8b7696e312cc06486f505d22dc46378bb696e32dc425980c90dea0ba41ba837719262e3a5dbc7332642197469c4011a21e00425c7ca89150e320c11f8bcc96ef3aac3ba88ad0e6d2dc617486f501922d44520c4b3149127b62c794c4930f0414a144983846a0d624a2c65f249d24e611d82088ff311fc3fc4935adbe142a44ec47f0d551cae34086a48a8f5b54217444f81c6498220ec68d0cd90e9639785d70d3646b2087c47929b103260648c6306ea3fac39583810dea0ba41d28635021e15b45b8844f083a18a43348745127224d4462851f0ece2e3c2bf850a883b1ba42a38645083e1074b9e8bdc889f2ddc9fd87330afe22cc5c78ad11745043e1d2872b0b3615c437a838105d230240648c6306ea3fac39589830c5e196431486630e8a2274460810f13da2904374973d0a3e39f4b9c970b128a0d0409394ad0f12113c3d0808f02e1142e37a87170a161c6a1d2c0c918c60dd47f5872b07021bd44c38bb716e22f4c37483a50c8a107c20e973d17ba19a449d94ad2d152f7639793fb244e15fc2be893f174a4a0c38e8b9c97a7261c0648feb16ee03247f5872b07021bd49fd857f152d2dc65b8866927f615fc5b94bb7930e03247f5872b07021bd45db86691d7a2e4a5dbd11327f615fc5cf4b778cd2198c5cb49878dea261c20c83a587020ba41d2498781923fac39583810dea261c33a8b770dd25cf44c1862f0c5222743a281691182350c4a2851f2e160494a568bb7033d260e1c0898296ef318c1ba8feb14833af45bb498781923fac39589870cc627b675e8bb8930f1bd41c0872b1fd603244c1d11323f20e043a2868d173d151e60484af27f61ccc2b988ad0ace454c8c58d448a171c542d385a501d60fec74f43a5981212bc658855f0c5e5e22064cc6306ea1cac1c086f5074a287c064866927f615fc56440c98dea0e042858635074a19dc6778c6306ea3fac39585470ada314c4c189870a3e0b6c38d8341067e27b45e9868f046a35344628767189615fc2d280c908ea579462849ed8d2e587c23a8c4b0afe25869bc85a48c6b228444f876322a6512a2a3c2e907021bd42858c0919de318c1ba872b0b3615c49e580c30a8e1a3c11a8d4d1852230c46088c50fae1fa43b38d4318ce0b6c448851f09624904a5d864f18b6587c0ff8475052e0ce42d294550b55151e73e8bd68a170e9463183750e560e0437a82e90a1619a42a3932118124fec45684af0ae615fc8a9918b0e8a18d41b081690ac2287c62b450b874a287c2858c6306ea2b1a285c9ed074a33bc63183750dea287c20c80c312c208d46148cb102d213040cf850b02c204ba4b0d66b00824f2c397867717ba2584bdb49ed874a33bc63183750e56350c4f68a1f189927b633b80c313da1ba40f5973d1122290411f49ed81864f2c37a8c6717ae147c16d8d4d2482315c462948f0afe1d9c3eec4750b4911f63ee81a4874b1cac37a83a508fa198c4f6932111662b464338eb893db1bd41c0872b08fa198c88989ed271e4fec456857f22a62c141c0856d279643b24f6c47d0cc61cac1c086f505d22b444f68d030ae61ccc60488ad095e454c8c585611a8b1d140b497e69a071bd41c0847d178b198c9fd49ed8cc6444c4f64ad18cc60e0456893a32cd610141e097892cd92b469e583810cc62b448fc8d4c95a3444c9fd857f180d27b69fd857f19fd11f639583810dea11f433493fb115715fc58e447d9a8633bc39583810dea22ac56889f113da147c5e286290e8a230446288670ece340c38d857f1b260d0419f85a501d611f49304bc5a7f615fc6814ad18dea15b49e58d87182e147c16d8d4d2482231432787672c3e11d475b48ab9a861cac37a851f161a0ba41c08c09095e030c45593fb26f2169c317862903465f6a455c5730afe53fc6a240c9a4fa230c43987d707021bd40ff846b0c2622ac14a80c923d90e9663183750e560e0437a82e915a2198c88983a518124e3c9fd84af116a22b42b9857f10d2207c8a9918b0e8a18d43198c5706c215b40b485670c8a195498c8c4a874b0e0488982e9074a4c8460493fb115a) (ReplayFast.packedGroup 6 0x5ac2b586f505d231b231cc04b008e13aa0b6c29701922cca02bc1b9002215ac2cd8297019222c402b816b89622cca02bc29701921bd41748a49102622cc41988971c82383c0a48b3303521454b6081330f561d8402b401181920a5c243859b0dea0ba40dc8a4900222edc45a88b30f9a20cc43388972dbe18e4315816b148e35946c88d890a2a5b04b4491510c3e1d840928341067e31a450f8313177a074c1bb82612ae638d20b5c2e90dea03245db88b3112e18dc41996df115a48fc0dc859b2d0e05ac28a96c10ec24724723416b81922edc456923f0c6e5a1c0b5816d03720a5c517875c80231bd417480c9052e121c5248813116620cc0088d651b12145433a87612e4e21963748c6880230ba437a80c91492204c45988970c6e20ccb6f88ad247e1fa42b781b90b365a1c755816d02d60d4400848138e661cdc9f5865d06ea204a243c4b3096235921adc56f1dd90a5e14b835b2f22121a2e9c865271d121e1ad82970b224dfc5b081ab0a3e1d841ad82970dea0ba4492865d16c61ccc459886723e21c6c310861f0c1e0d042c8870b275e12e4bde94ff090e0dfc55d44878cba1ccc456918b11661fa441982e929a2443c5b382350d0a220c0b4978701ae128c205887f0d8617442e984cf099a5b7c08381270f121e3c3ad880d0ee2025c1db84871bb92d9e5b38bdb143e30aa492cb6103560d6c14b85910e164ebc492837f1579249628f876115aa0ba4a68829706b6164425c94ff0e164ebc37a892516d22d3450f8aa296d31bd4331938f126a22cc5688d30924b30cc5ff8b69124a287c6164b6186b60a5cba8864d0ad657b24d2c615106d0d6e1ad89a5052e162c0dc856b0b8a143c5b049a58356147c5b0435b86b60a5c064871105d20d344d2866f173606ac28f8a1f17522f1c5b894d106fe4b345604bc78ada5b4c2a1913e975306c467849a586b60d344d28b9b837233c25c7c3b50bfd2d860648b6094bb5ad4397856d14b92dc61ad866f0dd203245cd93210cd222d440f917b075a17fc5d44b618ec22b624d2c1ab01921bd44d293210cd222cc5688b50934b032458a81ab0a3e0a5c25c80c90ada45e4a7f81690ae62694553823306ee5e9493b9158934b15b412593a308ea169442d916f0ec6220c9c78b70934703243b08c54924b18349a194b123e121963068b8e8bff11e4b03435b86b606ac28f80c90dea1c441748bdd10ca0dfc560865d0ec22d8c3998ad916a222cc65d886709da2a9c38d8b5706ee0c9c2a490f90bfe3f8a432c86506b606ac5ee851f01921bd4174834d16c61d84a688bb7116622dc433876723e2183c49284a316a2268c24285ab2216068c1c78d95040e32a24d1c9a318a924966d18bcb143e31fa432c29701920ba41a6886529a22a9a432c56d27960e3c88a435b852e534c2c584b901925ef42b591e7238a59b432a864d17ba0d6c1be837f1242249458a8ac11eea4c84b4188b3040e13b45ab435b852e534c2b591e70b1647140b48bdd02ea59b40dc84b92f7a03241748bc70cba53441ad837518b231544d289a116f621949908f7518f222d45b08bde97f302042534bdf83c251d25e3c645052e032417494d117be032437a82e916c62edc5e388ad2316220a5efca1f12ba26425e3cc31184a2f1a5eec0c916b52d8643d9108907f49dc5bb48378d0611fc352455186fe2f7a14bc2e90aa21c2c41b82970d2a27b40d5851f0ec24b441be838b298a53442b98b6117ba15c489f84f326c62fe40ff883f215619bc8cf86b297f3346498d8d4697bb27b40d594c50ae61a543388bbb271e2f7454d82db018609dc0f58acc97bb5fe45dc4bbb8a3e22dc3b392650b492d86bfc8b60907f2cdc37a860d23e2229c434887323c6597c5fc42978aa220dc38584d50dea0ba441f81ab0a3e1d845ee865d16c61ccc45a88b3115a1f5c3f48867231647c438d860f068230a45dd86990c0607dc55a837f046a1a1444182970672025ca304bbb85d230646c28c6506fe287ca688bba9853197439988b70ece1c2c9d785730b4a11fc58c4bdd8aa220dc59d4b8fa69a47c249ad38f29d2597a41fc551106e1c2c37a82e90b1e4ebc9bf875506fa534459d865d16c61ccc45a88b310e6219c59c860f2fca592460b8b61143e2f5a02cc72d0e161b8c28691bb02be016241bc70b096620dc4f681ab0a3e4b441be94c50ae620fc31b8ee90a9613cc426923f1da220cc4338859009624d241fc6f50966147c174883f0eea1f9c42d88a11062443c49a483789661c2c37a82e9106e06ac28f8761148218ac31b85d10ba61ccc45988ad178220cc3f48867247e15cc2bb96df099e1c6cb4393af068205b40b58ab1024e0dfc3c4910f0eb5290652488970eea22cc418873327d6133432e83ad169a2b549d58aa2906f1bd425982e914921c2c2c781b926fe1d541be94d1288e0dd441b85cf16962a8450f8ad2906f166c25982e9107e225c3ba87e70ff621344598831221e548c39993212dbe05a40b6816b0cba20dc2b78b108ec31bd419e837528761c6a2a8c5510ec21a7c26a86f505d212cc52081ab0a3e29245c785cf0c5618dc39988b3115a20cc433923f099e13348f8871b2d0e0fdc1a0833f067a05ac3119509024d2e3e37a84b305d2292428f869f019220fc44b87750fce228442688b3106247c438d973b0e664c8439b93eb099e)) (q (ReplayFast.packedGroup 6 0x183c8a48bdd240207fc1428c9f10fa11a42fb4c638b4e16940aa80eb2b011d661c491bf0c9e1d62630c6d30da205ec1b786550acd0ffe2b780c307fd317e34a94c08ba31b44365858d0ba2530262dc69d0ea531669c4858519b5315e2b4917898ab313437493e718a32bec0088ae6989b1ba455c4c4b8ce219cc5cb4c3185aa1ad2614c6e90afe4f9c66d80c9193d30963748b4a9833330c5fcc01115f92fde378865d0c1e53ba5efccf9002233125eec65d2dde53a43994bdb81e203425e9c38927712f1e97d8b0e977b334c0088c94976f33240088cfa84c75e941bb8262872706e41c94bb58dca2eba5d9c2db0d712ec61288430975f1c0c3914bab8a3e1bbc9c14ba98e0e1c9a5cec2db2f712e6e1648223044a1c625c8c0a92d5d2dd62318ff496e3151426a859896d351747b74b6788f215ec8be4b618afa1be492b4ad188fe19742d288af0e65298e2c091f6948f1bbc3a14a418af24e2244ac2e5112928be2bc8a278e924cdc45f4a2388325e1a14cc22b039a0a641044a1b8cba295c8a847c18f321f04a414a198122032a4d1c141027a1c1ca4d496fa1823ea426590b88f27143c265879290d745b41bc81d710d622ca4a5c8512efd2496b3992c7271d0cde33883368ccf199cbd948b18dbe4842432c731249121861fb971490771cbc8d5481781be586a409c57929f9203633795e48ff71be44b7471d8e5e1c723f3c6f72f611ec62c5971c8ee7199ca084761806e560a3aec2cd073509e616682788ccb19c435946438cca2e3a31bd4c10db2157a315c58f24a117f69e987728bd70e6c16d93068ba315ac326855e8a1710242524487837215bc06186792d3e0674089975e87ff1264a3d94f8866f126435b4297837212645d48d7d0b9506ae2c694fe82db032456c401182da12c42438297159605b42588011052e1bd4388850b066e1a541ff81ab0a72147c89f90f90ada0ddc2e888b310ce1c6c2f58573177619cc5c8931b173917ae9bf92530d961b6cb3c8ff7065652dc8d090a88ba34c849c78c7087ff16342b581b9298235b42e286cb0db6298a19bc50b02da12c42578011052e1bd438882e90ba206ac29c851f227e43e42b6833706ee15cc1ff84a3226a287c5c88485176517462c6856b037253fc2e38d6d0aeb02245fc450b82da12c42598297164d121e0b686c3067a0dd4b7a43ff8a3e15d49908669263622cc5688d3e866f142c28f816d0962004414b86f5090e1ba42e89321116622b4433918b23e21c6c50f83371766183c5d886990e12180c90f93af29760ffa19bc2e904660ddca688643064a0cdc2f591a1211d174624386e90a1615b40b684b100220a5c37a8d110cba1ccc45988ad10ce462c8f88a1f0c1e2e44687823306ee190c19b44878a1615b40b684b100220a5c37a82e90aea4c8433488b310ce2b448f88d710c1e35bca45837d29a2121a2bacd1116c63432285c51f02da12c42598011052e1bd41748a1b1432358c32e8b630e66357c45988b710ce1d9c8f8860f143e35845d594d10a160df4b9f43418d2a59f219bc7092e864da48bd41e9845a0e6a0b6c2970dea1c4419b816d0c561ccc4598833107a219cb6f84cd0e361c5c1fb8341067e07a431c8ee91dda14e42dd85b90b3615d20f4c6f50c561ccc45988670e360cfc1a0871707ee173c00882970e223ba477685390b5a16ec2dc859b26fe391c76e8a232bc505b619b87610dea0ba45248011052e225c44a87750ff62174459883b114220c499093eb0e661c6c38b96df099e133431786590c5219741a0833f0ba206ac0b686390a1615cc52086950d66494c16d86cb19b22a7a0b6c89711661ccc32e865927d64c8452481e90d2a1acc16d8baf02da2dd22e8c3f7024a0ba40dc839706fa0e2c1b08169020e066c093856f0f1e21844068623076e0e7cace832b03fe13ac5fb45759c8e578c76e43378dea0ba400882970a3e14544f583371d361c5477944879656287c54c43379492225c45993210e6e4fac39983750cb219740f4869529f21acc16d8b9083d335c45148a271a222ecc11f8c5e82db19bc3ae416b8c1e183463a401181920a5c0b5833700221a7c14b80c90dea0ba4524816d0ec207a424385cf0c56174439988b3106620f443384cf099a1c6c38b83f7067e188c4058341102e1ec43c88127020a4f7c27583d30af62f4c4f544878dea032414b8011066e0ba4524816d0ec207a444b88b326421ccc69789a30cb217f20f4cd131ae63184990866f0dd222ccb858833024a133418983ad03c607ac0f4416d8a2a05b219bc0110ce20a5c06486f50e220ba402b816d090e166c29c88130ec20cdc2b68ee119b21ba456c43378ec2032419b862b0c6e1ccc45988ad106648fcb93927510c90cde06486f505d2225c44a929119b221743f388a1006a1ba419b857518d1204e06486f505d229245a845758aea142a243c2970dea1c4417489eb093215bc0dc913f22723bb482c8d690a7e03aca249291029e057c0d783fb006a43947fc87ad067e011c3b740578a1e147c4f584990ade4d4a008c0c9052e015c2588d7b090e00440d5851f0e2214e437a88131a26252c6b9876118c243e450f83771769204e2b6913e8ebb1ba428f96c680af1c4414b80110a7206ac06486f505d2015c44b88b31492204c5db40578a3e3ba2008c011052e032402b8bb71166) (q (ReplayFast.packedGroup 6 0x494c2b9885698b308d4afd4c5585b60e6a628d33f25e531361c492d09863126499d4c2989660ed42684c25820a051ca154c178ad6286e0dc85c68133026450d4b658c162d5204cc8ab01322d942bf85730dce1b4460b855f184a15ac6cf4c258da20b2c35094ff18331b9c5894c178dce106458982cb0dce1a845ac4b6585964e3c04c8b650d0222b48a987430df62ff260ac6e716012ff63738aec97bf1b3c3668b8318d1286e50d8bb98dce2cf25d5cb3129a62c4a350c65b076a1a849904b97917e1d8c2444b658dce2d6251cc6fb1cf928de37c9770943702641658663243222aa504c6fb095122be340874881330264455c6e71645026604c87f50dce2d644558b3d0dd21b9c36881ab168e0b2c331938f116a21ec41b860b16aa4d8c4ce869908fe1a0c35586cb115e2afc15f97a7154922be1c593af29d615cc4108b3091571b9c3fa86cb1156464455f48ab8dce0b2c33187d7271e08c411a88ad154a2c0491f9709232d215e25994f2904311fc39988af22f9207608084a68d43480cb6b40998d421fd416586e90dce02649c788b5103e21a42cd866309462c4c1da848523c62e3c88f860b133a4d8c6aa40998d420b2c33187f50dce026469283b51a9e5b5c341847b081a207440d880f1042478c30588ab1b3502663fa86a101320b2c33186e710ae352468d868308f610341da9607103a206c407882123c6182c6c588aba6fe4d8c2b98c1490af17443fa46a181320b2c33187f50dce34dc6c78489116a207c6ac8b8f0ba2367a244d38f059502663738b5909660b2c33186e71236245c58983b512924e3c45a88b310d2207c3508833283e478cb08941b0132134426686190c2e1224128954701611fd63738b5c8fb35e8c39943118da20c449cd47d78b9a57ec24ac8b5271d121e0838415829e56b2165c2cb0dd21b9c5a743618df62552188c56d018651f4bd3840506c20684188812d258a09da1b0c1b1036a35721a9c38b25a10b2e3748361090e27ac28f82cb0cba1ccc45b876714aa2c72165c2cb06c21bbc24389eb1482147c37487d726424fac1a98c1717fa2d94a3e841508ea25821a9c361090e27ac3eb87330cb20d4c37482cb092a1a4c61486ef0a3e4de42d2847518611f5e3eb87d88fb7089c28f85a507f6318a3ecc2cb18991f5e1b086ef090e27ac28f88b310ce1c6c8f88227106611a445b8767115a454c1a986e90be630a45d587430b4a055434680eb07f6188c42b8a0900d9125661693e717bd0b2e1b0848713d61a3c37784950e8a22fc3b187330cba1964317873727d64c84462876711861f5c28f86350e3647c411383530dd20bf436582cb00221f646958c7518f11f6697692cf08ea07dc2d5829502aa03a43ed42cb844e1ba417e86cb169a4bb4967847503ee16ac14a80e905961f643e3837a892b0d84347848713d6147c37783530be60bf41c2849517561d0c9bc88c1117e1694433876323e21c6c399822707f6055432e8623068a215c3fa449586c2121c4f586e91155121e1b086e9090e22b48a98c5524522b9a243d32106a61ba43658487092a286c3748afb0dd25e9454f4495961a5144bd38495133a0f0401081e50c01121e50d83610dde1ba42438c1919d65e945dc448794360d8499086ef0dd22e5c3748a391a2e079436786cd090d286e1b093210dde1ba43698a1b1a022e5c51b8a391a2e2e0e33c8b8294371ba41b093210dde30649f58a1b177130669bb93eb17452ef61be91be86c31ba46288bd318fd0bbe28f88b3115a20cc433918b06c21b1c36082ef099e47c4bdd871a976f06e436886cf0d9a0794b5d969f090e0c44a288c5d05ae126a5cbd37716392e0e0f2960c94371b4c3688b96937b0df4bad44158da215cca7f8b0c86af15cca7f41fb8d161bc42e784b30cba183c5ee8bf70e66480450d804903f6148c45a88b3050a21cc43d95fb10fa20cc43385f70d4a1054b6f83571a4d11a601a803909a50d4e62a86e906a62e0c1be84690dde1a3c3a288bf0ec626f491c93eb02d2465c54f49bd88d2315434786ef17060df43a288bf0ec64c841a986e9176e26ec4de8c952a2232ca5dbc46918aa1a3c3778b8306fa1d1445f87632642230c43983530dd22ef4bf28bb71a56361c5368a692a212ef65338a651a5254446c24bb788d2315434786ef17060df43a288bf0ec64fac2348c550d1e1bbc5c1837d0e8a22fc3b1932106a61ba436986d1176e2e5e68093a1172d2ede68b8c21177111a62348c7e970711a43748b5118aa0a0c1a99165042230945c186e915cd0d4e3748c1906a61ba457d4b83870a4f021a9c6e906a611a45db435398aa0044378835318de1ba417e8383244a230445f88670ec64c84bd28b8313d6147c8f88bf70e36089c63a839518f234ac16d8b96970706e44dd89bd17062ef41cc82d72d76126ca3e43538dd2319423486e918b21ba462a846906a62edc1c18c6686a712cc6d18cf70dde1a3c1c18c0906a61d1263fc6e916a131e65d183691aa531d634786ef0e8a23143b3851f0afe364c2d2815501d631c61a287ef2b2531be62a846905060e3a634c1e5090d319e3788971244a0d4e1a988be98b333ec67586ef18b111a637486cb08d21d4c1c48c5098cb32cc0088cea88d3193c234874f237e1ba462844698dd21a5433e8c5527d22f7c60c865d0e6622d443985cf0de2) (ReplayFast.packedGroup 6 0x18ee666801119f918ce0be80990596185436586330c021a4c5ad463381320b2c30a817d0c662d6a31acbb7272e1cca319c6e9133a1064338933908ea1264165866301321b444f58bb70e6622dc3b383570b4916262b591e68a070b2c331938f116a207cb8682cb076a1084374856b224226741e183c5225e009c042846301a63e0a275d34d0e6908de11b809915e2004456e44318a3e4e3c459883308d222dc3b38867116a21a433191f10bc259cc38f86bf0dea0ecc10f84cf18c6001ca49442b871249fa15ac6150d0a0afc9004237846e05f458a4237859608dc1c4948b0ae64e3c456923f056a153211bc389046d0b1627583c726c508de34c823701320b2c365948b0ae64e3c459936b2eb634242c78bb70ae244342799362856b05a49e8423786fa26f493f817d1a3a2ef40be82cb0cc608bc1218c030fae341a04ac81f10d2198c2e683b5081a42548f1941f0862070431d861d012a07643dc823682fb0b142158741013205f40648adf0132032415a82c50ae60b2c2e686d10afe27ac97d8add2642298445a8aeb10d25fb462e8a9082fb0b2c33182c50856140c15a85730132173436886cb02fa16249f38af30afe27ac97d8af1076a4c8453088b515fe21a4a0f8c5d17622a4a0bec37d0ae60e144718adb230646fc0be91650c9e5d14570858715bd16261628503056a15cc04c82cb0da2162455792fb2a15162633185cd076a4c8453088b5157a21a440f8693283e074c52c8a8d17622ac2215c6e7056a0b1404c86ef05961fd4331884b08562edc399863511661c6cbca8b048857198c26a85450dde166c2c48b0510aa0ed49908a61105a22d44568869103e454c8f187450c3618cc218842b01ce1242425c2cb01321bbc3468c688feb0b142b986d129fe0ad2373c2b5058a15cc36886e70fea53fc58347f58dce02643779321115a454c3a2868f19051b9e15a82c50ae6026416586d10afa161c4f592fb19262c12281c2b5058a026416586d10a061b9c2b986ef0fea183491288c3118221a4433934322a247c44258b068feb15cc44d46e78da20b2c04c82c50ae60ad428186e70fe9226e59685150afa31fc5e389ea8feb1bbc44d46e78ae603241c287f50a2a15f463f89eb25f62abc9f38af08a070ad4162857301321bbc16586d10a06226c06486e691372ba49c7860d116a22cc4348867268647c456e884ba5f627aa373c2b50a8a212c3738adb27ce2aaa373c6e701320b2c9c788b5116621cc433889b064a4d2a281c2b5058a15cc04c850315d203246308afc8a070b142b980990596183437786d10d96140a649c51518fd0ad6162809905960ad42c2938f115a454c56f80c924521f6a641cae101921fd215acae30596320c55a82b52451320e9f38af7013203245714c7f876a4c849b6939e98f318349ab4c75984e0d12637d2c7264131a615a874498cf0e145274c65a2a648a2281c82f244a0f1c460850310ce4dd2130c26501ca0982613c61d043e59ca60ad57f0f392ff689d85bf20b52f161d69438976f147c4f546298da218a25d5c2b524d52e5e34994f8858b0b2c15a82c490970df41c28adb2eb62b8a162c0990dde0b143a1868d0d1e1f6a3facaf527ce2aca373cafd27ce2aea314c56b02f65e14b8842c58132032416282cb0cc6537c3468ade869f05540d7925f06890c460dc8d50858b0264064834d062227ac37782cb27120ddc373837d07060d3c54882c50c52306459d4629837231542b582cb0c520e4c1668abd155e1a8455846e781321bbc5e282ca8c531ba433c80c32f4e1064b59804100422eda14bc6e729a60a5a162d7d92fb90b0e16282c32b010c465cb862901321bbc18846298c5202643778b970e8648a434687db95624f9c5794629972e026437780c906231d0c314873301320bf445b87671166219c37788e111ca147c8f887db0e35026618887f50596026497e88ad22a62eac60a86e716024f3c576837d10952eae3738baa86230c443fa86e717720b2c3fa809925fa22b48a9927d17f92eae5d58b008133026460ac2cb0cc61fd439988ad22a61b9c52d4bb98afe2c8a04ccbb9182a0ddc3738aa501320b2c3318733116a207c43486e70d9e1b34339974d2cba08e4205931916252ee616586630fea1ccc45691530dce4f9c52d4bab8fea0c4437385730af2318459e4a5b957e48a45764a5985b6587c4488475015e10ca455c51128611fd65dc87f4892b1b449cd43118dce0c445dc8b5c87ff0ddc4aa4311892a1b9c5cb831107fe353c3738b97092a0c441ff868d115632fc37d874b070a0e0461393e719e522ae3738b97092a0c441ff86d10ae61614a7f8d8087ff22ac52c87fb08421b9c5d5809919821a3416586630b9a1b9c0dc8d0b0ae61d2c37d8a5b170a2fac1ff92f294b71b9c65a4a5998ca296452d4c65813215a436894d317721b9c9d0829694b702643738cc1183a0e1465a4a59a6c20b2a1ffc2312fa50c4624a831107fe0262188c6e714b2296c24a82cb0cc60c446c092191a9d30660dc8c54892b0b2c24a8c1918ca0b2c33183b510d2507c2e68bb111553196165809910d231743738aa49763207c2068bb1083931763398c9c8c7718ec5d84bb981321b2c968837d17721a54ba88c650dce2cc457696ff06ee5fe45524bb998ba2ee2632c0990d96313460a4c5d91560b2c33180990d96)))) (q (q (ReplayFast.packedGroup 6 0x2640e082eb000e27b4365858f0eb24dfc1768a610da22bf40fd8935191206ac64242ed95d6004449a8afc85d7001c36582eb189a1b2404c42eb8132043417585e319550bae04c82cb0c2a140c04c82cb14c20d5c0e0800705fa1b440d582eb05d90d5e647801119a10bb66708011194d0bae342861509664e3c31a9201116a22cc45683b307620b04434887b1066219cb39835715c2185490086630b9a1bd40088a4905d6273c66a82ed08251b2657a801115c1070600380990d96070496886c90dce2f94008838917e11b9e00386cb24a6026416589ed176e27ac34a97510ae64e3c2e988b717761d9c33885a50ae211d489f86b909e647849b1912f1f06118c60546c9800e1b2c8c84251ae762b7a0e0c1c1000e02643658251182632ac91085e380223392128c00701320b2c365825113d6464460686e90ba6306c3648c3284a3001c04c82cb0da24c9c2c78c0d26fe30cc30682510dd22ffc0d58c1a8a4708dc64b424d95ee004457141c183820b2c04c8a610c2a196c12685e313d6148c9c745e3800e026436886cb2322178c0d5858d17c21d640088bee8bc7303c5f3858f00221d645f9424d83820b2c04c8a61000e093436886cb23221b9a126c0990596185428141c18596196c04c8615271e22d443485e310f6173417e87130d06104490086a510fa093410e848323460702389c0070d96026438989eb05964e3c45984b30e3e1d442c7919118091c7e433869d2bfa2f8ca038bdd06424d2a389c2cb271e22d443d88b30132185432d800705fa1b2c2e988372bfa595421846e9800e0b2c36586330ae6494c55e46e7980e06ac5fa42ef846a0bba2f0c3b30c361782364c6992ea119b634a92588c77174c58f4629846e2c3a218c51f096620cc26683b3099e4adc9c79279266e22b40a7885b247e4c742a680eb020e049c3c7882d091e18542184523a3fe20da262c679268912362e8800683871bcc1e7868918f105f60bd9422821b2f4c003405780220ddc5c3400785964e3c02b817d16b619b404c88b510f604341658663038620dc4f586a70d4a03b44349673043a001c37a86bf0c7617841d980371166219c8a888ad106605f42e682fd06ae248c3b687bd038221fc208862902fa534c65741c1843a09340e081d88387026400386f50d7e04344598867106622d443d886902fa0b2c17e8357142a198c35386a501da59cc10e85e1076600dc128876f1056123428f81c30e3d0d5e29197050e3d070e33186a70d4a03b4b39821d0e261782003c2cb0cc6043445a88690bc20ec41d99673006e0264459886710f622b4128817d0b9a0bf438b871923e2148c2628c271492070c1ab86c924021a9407680070dd21b9a003c6630d4a309c00382ed0e27575c3f88c748dd31c5c291892308271a9407680371a4e1db43ad87bd08260764126887e8dcf123450a928e86af015c1ab46c980ae0d5c336c68302fa2c9231dc2cb0cc6043445a88690bc20eccb3988b310ce21ec439825100ae05f404c82fd1a7208dc69a86f10cfe48349a5871710721a9c3528321042a148c07687608ba71bc42e9405780ae04340be82cb271e22d443491e3162909260e482488c6b198ca22938e8c67198c42b405780ae1954338810d01320b2c3318503271e126445a8869178a178202bc17d164a0b2c04c817d00ae1b4c59f938f082222b491f968702d20dbc2d3cb0300222bba02bc6cf021a0264165883b0d26015c281cbb713d6198c39988b5116621a441988672ce647c40e986bf1206133a02bc10d02fa026416594d3096a0eb433185e110d2229c8a88d790de2015c38b44b58ce21264232c4190ad2114a14bc4370d61094663791e2821b05f417e82cb013212d414b85a7046e198c30e861b0b9a12cc1da9321129222d445988ad10d2207c419923f283e1c4cb08941b18521334b6f8909021a039c04981530a06049c3c7877b142a02c423282510cd9169e30e860d0c360bf469a8a851502140e1da84b30cc64c844a488b5116621a440f88330e265844a0d8c29099a04340738153262512d614b82cb0cc60264306817d096a34d42818d9d0e6622d440f8b8f1aad140e16580990c1a05f425a8d5705960264306817d052e12d469a85031b1912d625a85a70c5305f459f45a78c520a5c11b817d0132140c66f80111949134e35886b30202129225ac297046e0264165866313d61ccc4598867076a20ccbca9604892b1954229435782fa2d6a14bc357052e05f459f82cb0cc605f404c89eb0e6622b491f973b16490d5e1ab8b9701320b2c30a817d150e2a2424a8bcd199a00445c18cfc892b05f404c82cb0c2a125461b823102fa02641658615092a30dc14b8d910cc61f5c6ad4495a7ce18ea1abc2cb013218340be8b56852f0264165860d0c2a05f436886331b4e0d5c2b493a1052d0d5e36894ff0596198c04c860d02fa18cc6ce8733116e1d9c459886710662edc1ab86151b4e19c45408a850832187430d82fd0ae6169423a80eb092a155c22983ad2c0a13342698155096a4c4a1abc2cb013218340be86330832198c36883570ace315c2b986351b390d5e04c82cb02fa183431986630da21b246ce8bb70e6622dc3b383570b4d1b2604c82cb0c2a05f430686331b4e19c420c86d129a612642b486c9115211646ab93a128a2061457e8bcb06ee3d6481b84632069) (ReplayFast.packedGroup 6 0x3ab46fd8c9526f60c5c2ea85db03e6396c1838b7398820ddc5b949a58ca2175432085d9134932562ea85d9078528562eb91cc904f3bd450a8ede8eff1dfc4134b7f8baa17642028b7e992334ec7664c8f9dbe3bc42ce8eea9913384c64484db09ba3822644cecb09c638323c0c7810161321e07192a4990b1b5c36e804f00a61422641cc65168d31fe02693ec98f30524085949097e31e545f84c75881237d2637c4090a8131a65aa8b31079e2c8a632c5d50bae54c2631c1112b09028e02680a2891b175c2ec848c98c32edc2944c5d84560a8490e4c57812603940584c49812202c261bc2a5269d30a62d9853a984f036c50c447d8dbe1b3c18b954a858f0554074847d058d308e06e80e91bad306e306860b16b1304e957833898230cf45c54c0f8662381a606c6d70d9e1c8a603c5d70bb608ac1064be597ca38ca051c03d0bb617640518113005d301617482330c61300e06e8bf301952fd606e956917e74aac5f8c7a903492fbe7028e150bea38225f3c377154d2f96a438e2e97bf2f7c7644bcf979e38ea5f1cbe307fa0fec76a4be3a87e3b9a5f0c5d50bb254625efcedb0bea39b25e9c5d50bb215b41e14bcf9c5e17d47224bc7978e3bd25e6c6632be24e3a5e5cec10bbe39525e3ce730bea3b4a5c6cef51d8e177c7304a8195023912524ca491cfd2a1632986df150915462a88c4880af2f3c02b8b8c90c71dcc43194bc978b0fe42494bbd8baa176c4e74bbba57a0de41bb8c48976336ec75084271d4926ce2ea85d92a3e0f0c2b789b2974354846ff44eb89d61c625cfc22b24392e3e10f82231c9d2e1e73285f51d252dfe22183be951339342ef8e66950b582c1b74a819c7238b2530c6df0d9e0c5a511c5db0bb2288a52cc3051cb129266f884cb1cf5291e7308e8704ae372a511cf7524d128563518e86939f08b40f749bd9c8a557471849b38ca2175432085d9080a269622c83c293230464ab14903881212aa199c647066522a6071814f0349229e20492b10a85228632e92188fcf49ac90587e6913740647878257204521564f58b469097416489c85a122891fd682c913f0b4644e23f2c03b007e420460890c28faf2edc38d47bd98461cea3b0c4b728991d66334860f29ce4c823a8d1371f02118c89647419efa11b48934735a27644c42318f848e3f1c1c2a1471380e601dc29d46e98e1612e431446e78d1a291a31dc07300ee14fa31cc6990e125bea31ac7e5061918b620195c928d518a602780530a19187636d96808bc7097405845d389b6137c7fd452382224f6a281c0532ba913a65768385157d139e111952889831b0cafd42ed8d160bb2246c40107c50b1637e82c489131cbcb92856688d3001c39784b90b221c2c90a9786813312fc2608645013110ce8b887fa88630524930442d8966225a20fc735116a22b4b908c58882710cc316842c8767319445643b1a6424b1ca0f435786ee58fa191c3812a010bbe32e873485db0dfc5bb81ff0ffa0a52175c65d2c9d0b2ea4a836b06da1b4c36d82f90c8e193c123917b0c020e8401742c58d1247aa11bc6952c6d07ee39796cc8383001c88341ab9a82352a086cadf00222bca04cc41f1321001e36582cb000e02640e086f3096214540868663271e292445a88b3115a21a4419883d10ce48fc2f084cd099e1c6c38b94d72e320ec408481510c1a06ac2b99253164106ae273925b07a60c8c3cf8134821b0bac04c81c1000e0b2c36882fd021a08dc0d589eb058a5d5c0fd42c5800e1b4411b81ab013227ac31d82ca846f02640e08515000e0b2c11b8c7f1a0a174c2e889ea846f02640e08515059631fc11b410d821a0b2c04c81c10a2a001c17584b10de6173424488b3107a219c44b8c9b0de61c6c19182c4821b2ce4086809913d6174c165410d85d6351c04c81c10de61454165860d0e2e22843b182eb059602640e0851518fe33fc4ff89fd021a2f7c66b97a5173d0bae16580990382145417e82b513d631fc0e180070da218a40d58b3924fe0e2412642b58af607ea128c6950b261d420fdc4b10de61454331938f149222d445988b710d220cc41e88670ece1784234863909d24544b44861d0646318a0e0c099059607ec9c788b310ce2edc0e086f529ae004417580070d9609442c887592f222bfa128c25101320b2c0fd938f1166219c5db81c10dea535c00386cb16763134126425181320b2c0fd89eb271e22cc0e08011115a48fc00382fd0d965cec21885730eb22bca0e0c2cb013207ec4f5938f116a21ec33182eb000e070412882b519125e4464389a515d50ad612882cb013207ec4f5938f116e1d9c5db82eb000e1b2c15a85730b22169464d847f189a2baa15ac0070d961d62128c1c1059602640fd89eb271e22b491f88b3000e0bf4365973b086215cc3ac8ada83830b2c04c81fb13d64e3c456923f04a20b2c04c81fb13d6174c175800703820df45718ba115d10706165809903f627ac2e9938f05d6070400382fd05de05a415a8c9b2f22288c5758a610a450ad617e809903f627ac165938f03820bbc0b4834d116a207c2e982eb000e190c2918a23049907ee00382eb0b1e4dfc365875913da070404c82cb0cc60bb41ab8011046a0ad40fd87d719410ad6246809906ae004416581c105d6001c4f686cb0b1e1d649bf82ed14c226c44d98c91056a2f7c5bf43578596)) (q (ReplayFast.packedGroup 6 0x644524448d932e07044d2848d1b96036c4c880d90dae175c3678727180e27045c389b31c1a38547038bef15112e1e36b86cf0e4e2e1c71949b3980e1b5c3678727134a12344d98e9d0baa175c6638ccb195a2f2c5d24b878bae38fc7228bcf15131c5466549b388fa301c36b86cf0e4e269424685d71d3a332c6568e6f09be32244d98dda9383301c5f289c11c320cac73949c1980e0e445d149a58dae1b7464b8508932f326c6e541c19b96039c76f8c6501b210240e084ab0c92190435941c1993a31946e580db1902265c6038bef038226946f28ddb0bea37520e0cc070dbe175401f803d038227045e58b871bde264a4e0c6df038200f401f8e7128d23a64195897e932f102436f85d50bae301c4e089a5007e00f453281c1137e265ca3480a3075a177c5448e910656380a4d2c04d02ca102494f89a528f1270605185d50bae373c6f28dd51bb20cac4e08cc3137e177c94f822d1ba532764c88e4898cb372c4c88c65193616fc2dc8e429937039c76f4c659b96039c36b86dd18ca14246408ede98cb372c4c88c651936327c6538c9d1c0216f47084ca79c7e16f47714c9f81460eb4328864108b616f47244c9d81ca036c4c880a30baa175c64e8dd11c6238ec62e84df179e343c1da8d6e993b16f47774c9b9b96039c4c880a3075a194432084571c7a382c76a8ed70b623b6426e80a30baa2cac1da8b06992f1004a934c658bae17641f34c2388060f824d9c04d007a028c1d686d70ca21b742db81912ae2288c20489b29323019c05180e301ba308c63295451b5231746e38db5190236fc1cf85f5132236b4b138daf0216325c64d83d50f3e54b264dcc811b7e135427184df1b8a370c2d9840902c614ea64bcc6501c626446d6954501ba36a46118c5d1b6a371c6408dbf0bea1b7c2eb86cf1b5611f46dc83191b660c141958c3c9323038c6328c232a8a371c06e8da918ba36d46408dbf0bea325c02689911935325e05185d50bae00fc64b8a64993731940718c2301ba36a462e8db52a8a371c6408dbf0bea194c36f85d71b5e36ec1b78afd06a236f4152931e992f177c6d94c6581ba31946f44987860e261a5e5c0a3075a2f2c2fa8a889903175c2ec960298cb026c9338c22986f0e7c1e847c38f8604d2611cc9f28ba308a5f0c3ed0ee12f7e1f8877097a70a9407740a39d8e59040514a598baa176ca9d943525a928560798c36936714242c9477fabc21daa18dc0ef059a514a051cec718ca17542ec877f01460c6caa18dc686373b1c632877f01461b5c367872706362f842ea85d9078611346e18dc11b721c542d1856f168d1dfe32985d50c82175c2ed82130efe089c110821b1ca2399482181ee8eff084c2eb85db1d3208641068e7081471dfc18d8c811d8e31945f08be301460c6c07180331d8e17544ce95d31d9d028e7638c6517c2028c3bf831b01c600cc6408be3142a574c74940a38efe0c6c07180330dae1b3c3938c811d8e31942ea85d9136629646fc83c3133a108476594770ef2028a52cc715168e3b1c2ea85d90ade0f0a4d9c77f063602bc36b86cf0e4e32047638c6517c22f8c50a8a590e2a26cc5a34a5994b23b2a3bfc31b19023b1c6328be117c61754aa08c971bee1dfc74b8a59133a3b2a52cc2270636038c0198ec7009651dc3bc80330ed61e2c2ea85db0bb2547c1e1808b084202cc8a680090496049c0f78a588eff0c6c7638c6517c2550407180330dae1b3c3938c8100821b742eb85a31d2a1c54113877f193a3b24a3b87790a22326ca8f8ddf00ee022c4c88bd30a122f7c6bb4c9d942a3b1a3bfc31b1d8e31945f080e30bae389464e8093006617542ec94770ef21dfa64bc31b01c600cc6408ec718ca2f842ea85d907862674210818b1c4a024c0598779192e51dc76585a31d91325e64b82272ac1028e05995db012637840518e26992f089c74a4a678baa175c30a860f14cd31967638c9718c9327e07480e31b6d32560ab81491c19319618d81a30b960c6ca9286490c823192647c04b009239a2632d2ff168e1ac46328ef49903055c63dc1551d2d303e109921d25a92f4e2eb85db04192e9677395671d9d2e8e7328c0f1d192dfe2eb8ec5174a306c30a8c7a8eff57441e1431b8636392476396411d8e2dfc6f48ba303721dfa5d2c5d719023b123bfc0f101aa4cbc36b877f232216525d1c1b90c82192435892ff1dea323c6414b7f992e3b1a4d2c04d25191dfe5e9926886370c6c763951f080a175c8e68ed308c63b7a247c147130d0efe2bf976a86373b1c2eb89a50636473471d431b9d8e17542ec831b080a2dfc1df8421142a517c6df431b9d8e327c32986df0baa175c50a8ecf0636325421081850186388c751836f0efe123c57e837717491dfe5d1837719b5123e1fd80e10c161dfc247431b942a3b3c18d8c94994b1dec058431b993e0fec070831a993f175c64ed1cd1d91269676389a5192e3b7a64dc5d50bb20f0c76b8421089a576c6e04c97880a547a620c3ef2c41269672489a51d8d134625884d0934b11d41f680e10baa176462083c3063726940c381912c821084a8f808b192e0c6ca2f8daa992f1b7c36783172abd0c6e01a80450baa176c0f7831b1c4236ec7548eaf1ca6025c059815304424aea18dc6cf0dbe0c6c329836f16e60c1ca2f8db29883194432986df0d9e06140c9818f06de) (q (ReplayFast.packedGroup 6 0x22cc45687e30992270a1adc66b0e4e234447f80190d0219ac1bc853d11a2270400c9377096645b4459803113560b941ad88968e4f234400c898b24322622018c01900621c9c9ea872700624e944d4472b8cd24cfc484472791a226c4468803100321bec3958a3f0ccf495c04ac765191500c601888d113820062018c01900621a7c2b988d1012a01e403f8727094e14b49ac403191a200640188a3f0b0a2832018c0950032010496e931714661cac25985850b06277c4d580190df6199c01882e522da22cc4108a06806300c404a87e5130227543ab89cc8fcb234400c93e714051cae96e8041012a4c5c51988d1003201ec03c807d00fe27944d889432526199c1da89d10bc24f9c4c5403191a200642cd80310e5615e451f87e50b4a15c23f2c03111a228fc96e82d50fca250a395c59b11a201e403f872b0ae2232c25288572271232e39588d113fa4e944f048578062234423c89e50c66272a395c03111a210844e586630b4a28fc42b8a0c8b4b255404a40318032166c468865d191622b491f9153138248d44c38a81006211fc4c940318032166c46889c10032197464588b510f61cac34086ab044a22dc3b388ad22a600c491a85a50b520ff429080e911964982540c8d1249605a42a689b094d300f401d81b90ad606824e4c9b7090a26a2468c98724e2272446849dd876a17824e5c0951396276653489f50be31b942f849cb812a010498b806f0ce227ba4e4c8eb00320ffc4714993803224f44e5866713552556338806e929f001c39143ff8df60ffa2f8c03f008219d42f848398d021a9a264c6fb05ca1dd4264830c8e3300fc02089d88ccf0e041bb8c048bc345b4963916889970e1c1cc43438e0a1c82161c95325de253a04ac4cb13ba19ac00c89550dde0a0c01880951196199c4d3837704665e9445a88b3115a21a43e6886722a617841a18993135220e44e186810c2a535c38c920102b20b0a4c9c5cd083a26aa41cc04113564d844e389b1096a27aa1a1c5e110ce08cc37782e703ae4a8c1a1883904c22e6a333c0950996277400c89550dde090c9f3897f22da075c45a83b110d226a43338773137e18542eb869b138620ec5444095899617344ee801912aa1bbc4c988db12aa006406484cb0dde001c9f3910705c602545b189da812b255400c80c9139600644aa86ef13ba132c2e6899301920a0c346936113a22a044e49321012a22d2540c03b008210642b6956e932745b41bc833d05ca5d52265c9dd003225543778041150222cc4338a83099626ec4c9833d06f20c2c38d44cb8032255426580c911c52a264d893771355132e541803f008217bc36988db150222cc433801912aa1bbc544871b067a132a544c9dd06f22a04459801912aa1bbc020830b09974df44d3430b8fc60cf417294cb0616132c7474a8392aa00fc020800727ce17bc4dd801113ad2a069f589dc948b19bc2f649dd930e23424aac955130e255a4aac019148a271437d895513ba2a049388a429503271400c86fb26ee283a522c37906ee266c9f389dc945701ec03f8543176e43e250cc047266924960eb892493bf4b7449e49c78afe1b9a4d9c57f0d1a14f24d0c60f14c913ae183830509d520862e6889687c74054183902480330f8c8cc801886bf197442b41998cba208200cd2e113420f8c4e38a1914ea006452289b30ad60d7c0dc819886bf0de40b4817b13be0b9c119835f232526ce0eb866b06f201e401d804100fe1cec45a8869280627e42b684192ae2115200cc9c703ae19ac1bc873b116a22b4434923f22d21dcca0189f90032297cb9d8a12803300f400c803f00fe15bc97a8fa31366132c34d87050c0241f429683de943300fc02086e50bdd276637293a8938f261c4ad43e3938e0f8c50c49af82aa3eb248cc70b289d0f8e4e3891907c601ec03f89eb264e14fc475801100f6005409f803d008226bc25886f30a2a3efc7fb8ee92eee15bc4d4932111660bfcb7143e380f6006403f859b0a860f8c51584d507be276400889ab15024d7c4df4a818a3e29224ecc07f003213541ef851f13960e2c93f89d914930f3c8954a2b94564c144e64a2b8022238a1f1c9c500f601e400a801900fa01fc1c5919124fe1c2c8ce8a7d07c604fc5158511141e0f3c84f8fef0662440a410c57b1041271e9db89c69467198c335894c938f271c54593e713420cf403d803d0076010403f8a331f5e06840dc85429467492c1c397f49433271c545801113bd1e0604880db0f0228624e0c9c1146615fc4fe43e187c21432501c9890b0a262a4e0c5790b0a280a4d9ca870c162a0a3e5c77306e61f2a4d2cbb717ed265e1da9168930f0b34b5a48fb91fa161c47b482991ee1614480472791fe160c47d448dabb6118c41442c981e65e6a0e0c6a307f60b22031c9910382018c70081931c21018e0e080631322063c7244063838226440318185031a390a031c1c11322018c05183ad0dba1b7c2ea85db02461c9c2468ded1ba2041406f8e31286a301c7168a811c5e38dc183812728ce076a246c6dd0dbe048c24681c100c617542ed81650326265c07080df1dae16fc204853b09aa3a04a1a8dfb1d5a261c72d499783261c9c6f1448d8382265c0c98ee3091a37ea4cbc9911c7e12346f647278076176c2ec8c7e891b132c05141c19322028c1d68dcb01ca07042468e311d02) (ReplayFast.packedGroup 6 0x2cfa24dc4e3254911c6019877e88b71e1440a80cd001a0f421adc1bf03b61834101431581c603ac79a430b8b0e2c9a161c0e32b750af61f983fb223501fe206868308dd01f6003831480f72d24572838115f101e65db88550a22339a020c14d026d00fe13b827d039207c201ec01309364dea01dd0291eae118c81340318cde58a200cc3272aa9005e99f9686802b19c434984970d61004e970807b0062236c00c803d007e0af403f927f002e0054009896712ea197401d89790de23f142759082802f00fc02085ef2cae17b2009c01700fa0064018807f24fe082c0099117052642ba00ac03100fe49fc15e807b002a215c03c803b14fa182c537403b80fe00c400a803a80f327cc30589ee80270064009807901a2236c01e803f1ebe3d1c1838f6c80ff00c41c488eb057a19743f288e300de236a01dc0790076010403f93ef2cc218fc326845d08b616bc255407b91ea006446a807b057b0054489407b8cbe1ccc23d865f0d22103403c807f002a1084253803100260064068801700fa22d4456882510f61aac03d84711bba0f1cbea9363050a082c7b1407b88f6197c00c801700fa0a1c14597d5041239aa018c0150062006403c807f12fa2a1c50986850cba01ec52f84ab08fe0af44fc9321116a21ec16186aa857b00c432e801912fa1a1401d803f0082322c45a887b0d560aec15f895b0cf20d6a03dc031002a2a1c509830b116a21ec15e84b5151601ec29e856f13f114f6018801912fa251435082bf14ea1c644ad407b806200545438a1300f201fc03d89f9094e11ec89c407b806200545438a13061622d443d82bd096a2a2c03d8079007e010403e807f0be229dc89085df210112d6018801912fa00fc020861514ea1c9c2f689f90cee251415f895a857b00c400c897d0d0a0af4900430b806200546458a86858700c400c897d057b0aec15f96b512b5099632e806f86fe593a00ac01511b601bc31f803b007e2244132803106160de449894f112b50996037867100824c5c01d803f1122006400b807d04124bbc15e8963125a26ec4d489bf04621a2c13242bd85ca01f400c801704124bbc037863f00824c5c01d803f11221a7c01884b512b6249c161894d29e207fc15e905f0bbe423225ac07d0032005c104806f0c7e010498b803100f601e401d803f00fe12d453b853d12e653c40ff89d71e2a417c12b82ec896b00fc9744015807600fc448801900f6005400b807d0eae266c4ab83790412271425a8a6f03ae04f47e647578eae236a44bc1d71f991d5e44b88af0eae28aa457c03d007600540098a6903720e5c0cb83890301225e01889208f9f0cf486647578f9e1d5a176c23505d9215e42b89a0911f07fc16248578c2a183453c4821a0d63c6c12d90b48f9f00f401f830106063e923abc03d007e41cc1838fb0852f0a5c2694727807e0104b6d435badf2115a018c75700322354393882106b6223c01f804100625b6c3e7403180621c9c410835b111e1a041bc885712fd223e01886810032249c4968857870a58523e7c031267a22b48a9922912fe1f3c4dd4821807600fc11e95128e4f1f94393838511c51c9e410888f10ae1d5c39380311916293c45689b722a622bc2b996e6911f00c490d8a4f1355215e01886812c2a26c2410c0310d0258544d447e5803223523abc01911aa00c43ab8c67134d1d5e018865d0706593c9708031149e25fa393c031012a006446a80310d02166c914865d007600fc4d489c9264222d443d86ab05760afc13b892c8cb3121489c44c98df21322132c3790cd217340eb865922d245b445a87cd04ca21f232cc80f116645b2132c42504c9178634997068b4b0ddc45d44c98afa1d0a018c03111c512d633785a48063006402084c9006225dc25a8b59019248a44ed88bf06b61d8c4cc932122da27d4bd38952896b00640188977245222fc3b19321271e2762185c03d007e0c4c94e403180321bec01884b512f203244b2801912f200ec01f8041111e249c1ad895f22da0de419e88b306164f322d2c03f008217b225ac07d0032005c1048041262e4bbc4b989750cc601bc32386710ce6259c49383b507fe489c2f0896506fa46fc4af4031899248a445f876326421694018806f0ce24b844c240318992169491488bf0ec64c8446287670076010401889851336106433884b508ae21545db898908ea379a018d3eb0061169691488bf0ec64c8437d804122da19642d289f72f4e255a32cd229117e1d8c990916d00de19c433989368b4b2304433803d00820cf438d850f176e15ac7d744c9803200ec01f92e10992169432c896d1316290c91480c9117e27443b1888f22da250a32cc6fb00324ddc4b486fb27120e144b882e51405132697086fb003225dc51f84c91331169638892e100fa006400b820925de01bc32c872709661ccc45691532452257c17285a48e4f00644b68a3b070a489a2d2c07d0032005c10486fb11662f049e988210b0a2834507853d80824c5c9778a6489930e14172897086b7001c96f4031800e00f401d803f006203248bf89311122276a018c03b007e2d64448895680334b8446880190062261c1ad894326ee24f21adc9870062006437d892c8063234400c866b0e4e00c437d89b100321bec8b688ad247e5dd44d540318cd61c9c1bc80310b4a108400c835b139617342f081d722da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac06e8ef89a0b05245094d0382aa05247c54cff81ba3df267ec60f2f5d33ee19595808cf719ec4fb4b83808a3d3212bc257170533e601180c499ef041409c4cf384b231225f9c3fd225503365f980cc97bf012c5ef4cf187fa5542677c0fb0959050e27f814299d723fc09e4ce789be289225ac1652b7d0efe2cd83bf096a2c92672c3f32b953386320865108ad337e14582590f01336e13796a499b301240228f54842f085c10c82270446421210bd08b042e42ca66bc21b044e406a66ad01f043240ba669c1c723953346816821920393336181837a999751cc0624cc982be140a663c2272e1d331620086008f3f137cac4879f07ad330e1508cbf8456082265dc2f90c3932d656e8385155d32ce18189cc866b0cf40ff833485970dac1b682cb0db6193cb7d40cb8516032a40ac46d102932c689c8f3f084e4482657c73508ce11847bc4cad9e92118c7dd48219042254e98a8952910f221c57e4cab8cd608c42088691195621f445a93ea99571b0ca79446f88fe1a0c208846f24da322a653c6db193f1b4c391473d880a12b220ec57f0d1a19a41bb823324561cf435e841d116912de25b93472e31258e4b191fa993b175433b8656993715348ed933c8b4b08cc2d246378caa193c2c68636902b036c40a4c97839207b2648c10b07f228ce5db8a3298ff054c0ab81591f25319601180d098af00d4a364c4f81f61014ae04c4b820a54b2620c1650a7530de575833d16b130160438c4e839f073c1064bef8b4640325f2c0f3011922be0aa88ae877f166c1df4be18466477a5e8c6850d0619fc6054bcba91244ea5d1d2b906952e1e12d8b838bbe2a7a15cc20d05712d8e042808b05c12d8626e8a329517401480686a3202506ae0d5857d0af22c9a544c5a10b3e44d2543c5a11fe92a16561838515512a0e1c08ac095030e0c1bf8aee866b1bec19a48638c16218a53ec2352d9d29e62dc850a94eb350453a43bf877e15e458c4a778116021c29d4a75992206ac6c14a6f8bbe0fdca1e42ab85564c0432b4a6986fa0e623fdc37506c11c5e17981ee837706ec39485350b7e1aea2fbc4b90ff5135e379887110ce501c2fb84d70e2d29960f481ee8e370cf437a871a94bf02249da4a5daf8a46d2521c149034915462a88381070a2f4249cc239127128fe03e82f3041128ee08295569467053429492c3008128ae07395ba8e4f03ac38d87170e4e4e52501c10b02e10dc60bd83708f8701440e389a88e93175437286e28e8f15e450187470e922144a0b47838cee58a20e0c2250381032e10b87c10f06032c004800b0f85288e0b195be9427036cb728c26941f0e54506c22d00f9281e38289d89407231445b8579282927f620794f5264127e611496f093ef028406249f5a32e08f417894010cee07acb5143bb82020eec25549f381865adc9bd49ef882e0eaa4f2c32b18f1278601980391e5a3c7438a8f2a93bf0e248b194f093a726341ba89d28e73197439c8b608bcb00dc01c86630bc9276e07d84a693af15d42e1491f81f20b82268c91713ae134448f8703120e2766372872291e7045c87144d191e6275c268890691f312cc9a892f289a3245c47c9205118220cc26842c5870a0b1247cc8f90a5a1c1c96044d1807200d426849d7806e00e45e649d5806600e4b53483589665b7c41a881f006600e4334941a93a3042c0b749cd86565b8a4e5c0e5042e4aec62b49c9842e0cac411c30329251bf637e83cf0d12160420884b7104611ba009c013150927160098a22914f004c45342cb80260b2a234c01308d1140e009850286e3004c1b846bb80261aea4e1c013170517ae00985ea9383004cba249bf80265a624ddc013261d26de00996709363004c87049ab80265a324d4c0132cdd269e009965a9343004c958499b80264a6a4ccc013250108fe009823e9327004c94148bd802622f24c5c01326dd26260099510930f004c7ba4985802653ea4c0c0132955154e009855292ff004c9fc497d80264c324bcc013265125de009930692eb004c984497380264b124b6c0131e8925a6009929e92cf004c94649658026484a4b1c013241d257e0099206805f004c017408d802602324adc0070306255e9df86db0e450b160ff82c492ab096412a8f1092a73c9412b9076913f5924a5f889e8ff71cb4bc742c5858a482c3fd494d8026102493d4135829604d242bc04b10ad250e0258c408c3b1b8430e41ab8b3606aa03fc47b00fd1f2e11987ca877f1cfc1df493d8afa4e12452c147114924de083955692630fac61b492d85e201f2164c2a1059124662c88918924f19bc6254921800e4eca489c00727312436003957a91ff001ca5646eb800e1baa374c5910dd123d60b1872891d7001ca5c48e38cea2972158c64d0561236e33f890c862f001c18b48d58cde58ea468d5490145232e00394ce87430e84ae348bbab2e1684b7248af844655ca452c105024d215e0758be09053109c1614815828e0414271845b2a711f961d993208eff05ec45247578e1a5bea393c15702aa1c6a38cc053009e12e4aee46f190524512350caa1152e0f3c54c460d99161d945b04319800e0c622f8c4f72775161e9548c608a7b2edc5a385111661005633885e125de175c36a91d9298e005414c91b32a1913ae12c8c5681a74c0406a80d30956129405286972c2512d61df976b0aee) (ReplayFast.packedGroup 6 0x1e3c3b8848301c22dcc7ac401d8a6a14dc04e8181003a0e6c4b989aa8ceb045c2da8389072d157608b855b8b6a16b40d045578146537443c83eb1d91045e08b869f0987463448144959e0a0cac78c430f81ba038c77e423bacd2130a08bc09f061e063411d8117231a29dc34f859328fa364c6c5423b822e1d3c8c68a770e264664187809f013a1c0c3968d451b3a361c2c9855b0aba05d44e28d771ac209b410783ab005e08ec64f81d0822f045c1cb430f8b26027c08b85570341045e04f8185022e061c25a8454822f027c0c28703022e0df40c38391096a366c0bd91990e46001c32e8cb0822f027c38187530d3a49fcacd8a77041e0c3a04fc09f1a7616342da85b30b5a368c6d2874d0e9e12540b1872d0d3e021c04285e721ae14fc328840708aa030c6c986750dd6182447981171aa919d633a85ed27ea07b401490e28f4f2e0c15e87a724c1355686390ff210636548994495892a51740ce4495892a14d40b1936307be00ac486c94f025d12566b0839b057656a438884d10a6a058c2cd869f13b2067407c80c31796364c39182130da6001c486849506de1f2c6d58da68f4f03743d34d4b857a53746aa8d4a9b572e0c68789391b5333fca6e4da7a0623f2c19590209b4b34ec2da83969b4734ec2d685b50335218e54d8acd15ee2cdc4318b389a771a7c8c689030d3e14e48cc918d14ee34ec04f80c305c21c0c1cd853903261c8c36891790b25367e20c85929a77027c69d85929b1f051c0a88fde9a7715b469d4d89929e438a69dd17908aa5cb425f8407274d2a2e33c827c927305240aa8fde902f18fc7f3467b927252ec13d42b986620cac868420b9fd23f4c1928fde813f1a7c1058a5f0a72021c04285b50b5a066c0ce816328ba14fc9b284071b16363c1c682e11b265a9434e8025013e0ae21c6c26f2dd5082e396869f0e06082c2da85b30b5a066c0ce8d8b071a03e416b83970e4630343a786e50cf50e368cc869f1b1603e4170896d04de0e34653807c8f4f3d3c7b4832b1ec5082e8c6820b23324eec3af80d50a8a1a7c2568d490f4b414c8068ff51efa33fc0a4810b012e36240d2475f8d3e46648c684ad28461c0cbe885710e46001c69d420b8d3e46342568a77233231049b293bb041e082c1c8830f9a920c3a105d19918824d9453b93bb231a059428184b50d3e12b46cd854501aa01545458d49217e3fd48938f7d223e042c04b8039073e05c43d287a70ebe1e140de8817041642926cec40713b20f126cdc5711b15365612a86a081973dec85e80df0195364e1c582e09b230a948f04d8f8c12451a658ccb11b1d297e20485b30a83297c2a04d3b9a7644e26c7cac715e2593c5574d8d844649826c5d13921861a8c8a344ad881212b26c4d26302e134ee1be8d3a99df33bc89c49c9820a2722065cff321ba428c7bd814b0195361e04e80c48ca35904328441b88aa009c20d95f29a8b155c2b8430f9a8a360208bc117061e07bc371802d09853616328819519c1360e02394dc9b032b9456f819915c1073e8d081cf06311946320865108a51c5e18b8717062535f64c983169a9334346a4847b1635032e19580ca9707011c5c14d55857a3554a6e4d7b880e0e8a043c08b010d021604280810a7d021e043853e9af359b46a34d77a6ca4d8cb6183df005a08226b9d049229934d648184569a4f349c69a9067044242c2305cae90c162b9a6b8c6410ca609fa6b7c26b04e6195a6b2c6410ca609f26b1c645277934a631f97c69a0718543078d2898e74d946394cd79a06335a6b0c40307c931ce39696c326c646cc8db4275ab4656840c0426d84ea09b20b5c69f02d618546394d5f86ea2a4a6aec3751715356e56b8b0106e62a926acc14f24c135561fb83f12231353e6aa8d4f1f660c1483a4d57a09e3d6c23690469aab353c18183011f41354e0aa95ae9a9f41bc7d58307219135060128d409a9b00d401c80331dfd352e89283eb22392e0e0258b8299af335c7c4814b1f2535266868b0a9a4f34d46934d47804e5ac25b2c0a304ee36dc73c8e83170e393a304cb65169e183c5a544f389e618223e5cac315d22b6c5488ae70c161f2a6a2cd45219e3f9419590929a8b35147ec83251fa1351619383312111350e1938c7896cb18545b24d418052060269dcd3b16162b3c57c8ab71a7f197cb274d3b890a2abc578916b158d125632384948bb3025c06642fb8bb20bea1f1c18907c534e607580470292575c9654d1b808e346a692c0eb2e250af607581a70f5a1ebc3b78857057921e601c80eb1a490f8e1f188789a6f2fc4a964d03829e340a09dc1490276069269ac225043a088c4ca90709a63470c95695b29a5f00b41ef4d279a4e26561098995042d349e10f822720d134961f994dc9a3b05dc0174c3d8bea30f268dc049008a3d2a5e5c051045602321f1c3e306060c1480b487990f23e4c1808f9095132a245e54d198442086c8304d1781ce036c7be4cf1844e33c24d7cc7f135d344e07380eb1e1d33f667e8b4699ff03ac67f4cd782a2053c0a38fc899ab335c66a4d119e6a31247be4be5809a2f92684d0bf2b7a42e2067c7890f1e4aac3bd8d09019d2fb65418bec9a1f343c89e83f1224d343e1fd83ed2265342e11683129a1311ecaed4d079a0e342c6844d0d890a11fc5824d0b81ce038477b4d099e16036c7ad4d0781c6)) (q (ReplayFast.packedGroup 6 0x854a3245e9828e33da20bc4172f7d11a6374846886b7086c1ad447181c611c20e0c0ed0381174633f87588abb1c344e045578caa26621dfc3bf2ed515064ca8d26896b025c501403b9a0600ea246d1f523fa20e2228c15502923f7221fd4bb04220bcc03e438d86ca0e3a04fc22d013d09960f3878283eb00d49814121a94a1aaa08bcad9151e2b143fb8aa8813f1c5c0fa403b9a6634b200ec01d0076027c0b1963126fe045c2ab8d610a1e150208bc39b091a027e01d809f032a00749f7803b022e027c9bf932d265606241c482bb0c9a0df42878563175e001c37290e300565a4c09080c3213a11d443187cb071a1aa437e82310cc20b94132977b11b6104458e426595fa0dcc31841218d3e007401d8117013e4cac0c781890c9a158c2ad85c70ebd044e0909122813f007408b855700764cac9f7837d265a4dfc6b0869f022609942ad8389175e001c04f43e3952a2b745578b0f15e20ddc1764113822e0074381803b02c60f8c0ce811312190f8e1c893ee822f00ec08b826b831e0e6a08bc03b022e08260c8839a822f0e6c01d8183003a4cac326869f0ac6082408b4265832a15bc511826a80774eec2ae82650ade00ec2ae826508a21a7c33a801d087e1d0407c875284cb099434f803b0aba0f8c39a409f8bce027a132c01d265618fc99687110cea155c9bf8d6117061a7c01d855d07c603e40c682bb096a17442cd85370a6a13445e5942319ae099417082131a16563c2f487cb1b4e1e9c0338d4a84cb09bc4b9831304c9174600e869f007615741f186750aae063425a8d490ae215143d2455d8aba00ec33a84b5003a1a7c2e887d10b8e10e422480c30e821a723e8c55d0a711d06991829b2bfd1a766028d6c8ba3007433a855d096a1a7c2ad869c8abb00749bf869f0e82102433a92a70076156c22184750e064cac31f932d17a24fbc1be80f90576143c2ae81690712030c1708d0b0e4617a42e887cb071a1aa433087d10d551bf65698acb0dfa2b223e8c88d111645bc3e88be1110d1d0600e8741096a171c01d932d0cea03e434f875394ee030c1704741803a00ec33a84b50b8e35240cd809d19b6353c1898acf0cb22b1a39ac03b003a4dfc2878d6128ba15021c6c38d15611aa654c8aa1152e1bf454d469d8b8e14e22a0c5e70a8119d625a839a8abb12d40cd43e3888e0f8a25ac01d096a0e449f7848c896b123401d801d0d3e4cac2ae863f0c9a19d40c981b9096a114a33ac03b003a4cac34f855d0372061432681930ac6366a328c1071f8d179e65787410e69157620485bf2909040e1c4864a807700ec081811f0ab9157e07180b2871b2ad455d86fd1565040e9dd801d00764dfc6b081030d3e156c2ab937f0a1e0e322aec1a1007612360dc8538820700749bf8d61264a00ec287869f0a72021406a81030aba12341c6455d9ada5c6c2e34103807614e4ad281028ab7102440e45579b224c8c8f0438d871a32bc2a0cb2317ee2c7a261c0e501ce42fa246c4090b7215021c6cd0f1fea3cd47de9127227620547be403b80760bee0038bae84eb087c10c90648077007499593ef0e061a7c01d820904d60e240cb81a10ada351c13a426591de239c46b826511bd09d64ec969284d7193431f881708ae16e426142098c9a18fc104918d096a34d2104c5bb0b7e51ea01dc72d0e06123400e93ef07120bec6a6869f265a4cac31f826b071a0e44a0c8cd726fe467c50a83e31a0e35845c182bb02d22f441be809f007608242cd85350a6e15ac6a082750cba58d42f488631a965ae4427887b195e3464354427585b20b5c13a42098d3e00749f7932d04d60e341c8941919ae285424683e31a0e4dfc1be8d6107121cb438182fb013e00ec0d287ab254229dc8c68d4905c2092c688403b9256355c01d8d0d041211eca3f42fb880e4e04ba096bd0dca0bea00bc40f002d082681d8d0720660822246c01d27de0e3420dc39103410e361c6839a87c716e4251438d803a292c135932b0c9a1c0c39186d10372061c2af8d9a84d709ac0cb4273829e05547d8426b803a4cac3268baf0da2159c9f78391022d04862368f7a822f292c6cd81038b76362a04fcb0515622b2469f8af2803b027c00e81890206027c00e818b02c6048429f9631022d0486081809f003a062c0898163025e0484511853b08121152090c7030b1a16cc29a84550836194443b89130301040e00e809f02c6040c29f93650316021499785e70d3e297c09042099eb23c2424690348207027c00e870302263622060d0a50656437a00ec10328ba027c081818d003a1a7c06085b50412021c042826b1b260e5a135c0c10b66362a104c2090186040a104c09f0206027400e8209010a0312104c103018216cc6c5826b04e608246398d608413040c04f809d2b3603042c685b50b6600746c58cdb0e5a0f8c3a7838d2e823e7c375827300aa021c3a6859b07120e2c6a08b910412335c0318a590aae39221c6c26b193a35ec1c643e3818216cc00e927f1ac204867c19147227244bc2318c690c1e2c7a08fc56f0a71045e20384548207156c060c539003b027cacd872d0e06045c2cd858d0b6a16cc2d685350a6e157404e945d0cea351c0c095ab0052040c090811f17061d24b498cd711fe0074060969f04ea07cc1098f9f07c6120e6878da887c73e7c66b8b83207a3e741f1904d024e) (q (ReplayFast.packedGroup 6 0x7cc2a08849029a1dac5bf821d06ea24ca0a6cbe3181a17540a688490ed62344535495f8d622f22413c1950026166c413895f0baa176ca1a86df06322f84759495f8baa176ca1a80f917c602e4166895f181e2e7c6eb8c652a7e39246edc0a300722644a6e4d2b807634aa413cc0d0c92190435b88271d3a2d62644cc8913c508564c18dd11b8a38cc10a8e2c8bbf028c72985df1d5d37669308dd19ba2089c10d8e649ba33a6410c8e709b77028c7578dbb1c420fdc238482981463a946dd88291c4132be6b88955814617547598ef51b962e1c730421d8dbe175403e821d16ca474412b89550d462122647c0a3007249843e2c14f02aa37ca13dc6530c8209ec05183ad0baa1f1262ec991195d01160228c5d191d32be7128dd10126096c6574dd59ae2028c2ea8dd49ba339642d18e5684af028c2ea8dbb1ca6095c7574dcf80ee01c42524c95aaca36c2510c9911c7a03b471849e3814617544f183b514410fd61fa80a28ed7028c01c876b29ba4a8471e8e1d2b9a36c25c7ce3702ae3aa210ecdcf171e0874728414d992a053263dcdd118f638fa022c04b008a376a6ebd53d2ab52e8605183ad174137567168e371b622e1c7224dd38cd2457a6e8c15902ae38ca6e7cb8f1ced371e90d8b06829b38fc0a68e0084db01240238e04814309b40504dbd964636f456f4a4787fa58aa3e2cb8d148e2a7a10ace2f1c02018c05180392a561db43e28bcf042937166e28e33029638026e2c14902aa381a6a4c8631a91370e16e8b909b830c9c7fc4dbf829605547e54dbd95e603245924db98c9e191c4b386b1080a5f120e6c647039a08426dbc0fd05c1366e576851915c1286650c86f50df62d7250ccaed0dde2bba233c4671b3628625f7cbef201d0ae684b82b91fd136ce2238ee487eb0fac1fa8eca9b5f00b41de4d499a922d126d6ca93154e2a440648aa49b57518c2c94da994b2169c1c2838315b5141e28185069b4b086c5ef4da3843e089c8414d9d806a00e47dc4d9ba1a23656198908a97933bd47458b7e97170c3c69d8f0e88cf052c2334b6b970a2e2c5b582ed1791362e32392d6842347641084d89844e08848364d7b839a5cc24f0c50713c21b844bf49e18d961b442834467864e2862089c11308c2119c7bb44d193c2134263fc3f907e640fa34ec69d18fe40ac0a881551f3535de2998531011911be2bb846e9857183c30a8c2a99db54dc5ac403f8cf200fa318c60f191647fc31841c590a207123fcc6830ff132de377866693fb19bc358486d99da21b465b498f82d227f2427c2310822213c35f86c322ba263a427c41125a612a442786bd23ad116624c867108b135be34782418df2160c68a42078482081a60fc97307351d963b2873696ef1bbcbb7486d96ee307a26bc86d2d390c86b6e832109ad3586bb9874a8ee718543b94d5f881a456a6abc69705aa56c26aac94d0d61353e6a384529a9b1a5c167961e85ef091417b81d09a8f191432686b092af001c4ab4d418da21b643914cfd968e33f4a974d3f806a4eb449b4d3b861e036c7ae4d0d95ee0dd45664ce181460eb46704cf7811233da431cd0d10c5296652c8abe82a7054c69d4bef97de3ffa0a9ca8902a534ee544905484b303941118258839307244e743a3880a0e8a1b1c093012e3bf2091d49506c6091c091802e8eef1ddc8084d37a6021abc35696088eef43147a08fc321fa34dc873425984b21ddc2754d37926e50742754d35854a0e3a0a9d05b0b3a414a093c153024d34ce66d826f004a58d2541c6ad150534b607c8d6f13ed349e1bc8d5e9a3308f45ce4d1185aa132a687c37715392f164168bc49a07136c1f7852897134ab4a204b7995f22d2454e87f7156d0f161e2837917110f16622837716f10f0e1e283c3011655da67bc081095533c606e8303090d2a0e35782db150532c60859588995f546c0d24c9fac3a501264ec0e301ba3bea641cc7316b50eee1dd84a294bf297c5ad4c7395d60e0457f4c6986ee2c0a45dc8bb16b5297e52f8b5898973c7c781832b1e2d30fe865908f06563f82066c0dd01992fb65f68aac8aa32a142a88c3e8d931b245984c0b82b233c24b0cb632371090e1218387251121de377851f12c1092633588768143195c0508248840f081c1594bf78e8649ac346868f18152f865f08ac506f22a4a5f0c37506ee2a3a5e8c7632f492e4624e849701192e0e0e4822d27e529be1108a6e96e7416489f859f2289176606e85d8950703ec4fb4a5f95fe032457545a78b4e2d7252ccaab00222ab2501cc831de9276637791e8938b192432086b081a703d406949c181f6332a4d7cff11ffa17d47e949999ea20a2c7e9499588121ae24c1c0a307ee0fac767492b966e2b344ee8a9a921b44bca5190aa86b3260c1ac8233151922ee57f83831579222e39b88ad247e454c45148878e562c14586866318a121de3318a9e90c72c4423c8b209093028c1d68ec31c8a3b6c6e3959f1c2920e6978958a87c3180c1f04815855247823e8c3271f611f2e06e8c788f4f197492347a58e161d523c1c675070a2ab2144cf9905120a347b243d5873e0fac1ea475fa352312a3acc5a1034d1d4e2bb8848876f18641db47418292042c69b4735821654b237ecadf0afe2bba374c0dd034d1aa607588ba8d3b053c4d7467586fe2a0a318c65d106d0c2e2c2830a842b) (ReplayFast.packedGroup 6 0x91e51b8669243625249908169116a22b4925887b22a62864123833595d648a455e4247a92a47d41be84e906da0dac5ca864f048e0be41fa8ab10aba0e14650421d8ade087419a85471622228458245478a8e17443948a5e8ba3228499088ad22a60c8c56f454795fe22845794335843a1ca42d3429797321cca10ec56f0e520cd414b821d1622151c2b99359143211d432e847d1915151e4b1924b02d21e9a10ec21d15d6252c3f28abc843b197c10e857326b2286423a932108fb1a0445a88ad10f6454c35591f5057629a214bd3e712ea12cc14b821d27262d6214bc585052e1f9456f43358ade2c5439483350ade11f45ad840f0cbe4e942b9935908ea174499089490e1a22d40b489e1103e148c2a3494b870e0e5a23ec4b316ba11f456c8a1926423ba4be143358ade2c545ad856b0e52252c19a870d000e0bc435f897f095e263a4baccb51622293c56e4963996a12cc4b18aeb17fe314c37d82e50d1e35824b1ccb512bf1a045134955870a34524a5d601274924ceb81937c9227103cbbd48ff990e3c6a479caf115ba004458948d18b0a2c12465c585152d18f62e7868b0c7922c65f586fb09d2300468a8c1c91132c8c2c08b308f27207c3c94865994633741ff8ba6855b0c2c58c42aba63e0ab4155484fa66648222e8cb1516ba17445ab4013802634b2424c0131a6d20ee0098a828143004c050483980262702414c01312c5209e0098cca8557004c15545f7802617da3e2c01313ed1e7e00988f2887b004c21e476b802635aa069c01301a507ee00981fa8dc7004c4d140598026016236fc01310c91b76009976c8153004c05446d7802620ea367c0132cb9029e00980a68d7f004c48946b78026562a35ac01328dd19fe009950c8caf004ca4d46538026232a324c01328e5190600991ae8c77004c82846298026195a2fcc0130dc5177e6e38b168bb719ac42745d7849a2cf22eacadf05ca2b22190c321164116965ac8761165d1526323864f0d610c8658f8b23162e0c8456f4541964e2b8c59c8b3b06422cf2241c483155d12de57a80c915c1122611a82311525120e55a91f7156511f628a8b32886b2b8c1c28ab487eb2b841c28ab28643322c45988670cfe183c1908bdc878b2cf465b8b3e83fb07f42fc43a3802603cc41c43358b4e2bbc5ab833527ce07fc560433596ba2f745ab42c78e1a5c5c4d88548852f1f6c56f80c9164509f634095010e8a1be4570426d95b22d7419e8aee84d32c041c08aec842332fc108414d85ca05320e6c299039909660578d3a840f1a6c1034257886a0e8a0e4c269039108769269257081e1afc4a5854a842f015424142158066272a104c645052d05361c2833481f700d467240d5806e29ba01ec56f007902d611182c681470fbc3cf40638b0212da022c66b0b49004e7778013008a303403980770a86004c642805300a2013c2eb8eeb1c322f1c6738ed2808b004c029804f181a1b5c36e856f008a18a431d8c88808b15bc606801300a6013c2ea85ad0b5e2714642804513c62e9453388d114e501166428c0d00a6013c2ea85d7145229b453d8c1b1749004e0228013032202d4606806318ea303405140638026065403140a39d3a03ec5a340638dbe1b3c36e80450dae004c0c58489016a33842b840138026028c03140138ca61b7c2ea8641014609f412c8b650632095c0098be08147064c06a8063014503ee7788e490b3e3baa06ac045016a1b5c36e86df0d9e063424480d5088e15c206ac0a3138a17542ed94350a81028e02280b50c92190405186b30a8209646b280fb088e12b45d040a38c92190435b8c0d14063bc476f85a11c91011610480450322064c031c47d195d011610480a3008a06540c58caf2a962ef447f82cd263e25d2022c20908fa2984051826d0bb6175c1cb88891ba211f47458a611902260c0228c0d0c92063422380630bbe2dfc65c96a50046561474e8c7d043a2f3a051c209181a192436f86410146064423e814c8147082410a81950316028caa58bbd11fe0b6416680d512e9028e05183ad016a082400982151b0a062c0ca8c0d1d8600e46ea8991042e547429c804509ee37146038dd8842f35c46ea86df00fa0f147578d89042d0f1663d83c518ba325210ac47d14c20fd2031c063191e08522efceaf1c8a3a6472e8dfd1c5226443e2821f1a7d150677a8c0d01460eb436f85d50bae2e3418c8e8b18ed0fd660686490c82257a136d55f12a90826104826d073509ee0a88d3e84db194c320819304fa09ec12cc6df0baa176c18b81f2843b264464740b5816a08742dc85bd0b36175c2ed8c7b072e22246e88e4919020fd40228dda843b02d42de839a816b02d46708649181a028c2ea86410bae1ac477a8edf1b9623442138d2a816b06543208649181a1b7c2ea85db016a50d40a6c31912bd02d605a85bb073502d60dc856f17c6166c60680a30baa175c4138ba10316053410e8e3d1b62375470e8e45084e2ef4049803b049602d210ec99118f62f8c2cd8523180e3744136876a842f375405183ad0baa2ec45c785df13e236ea0a6cba10026062c413856f0b3605346d88e371c3a26f471882591c65053663d86530c8209f45108be3035e1eac9508829029a22c410b876b009236d473184eb1c3d053663d86410c921ad4329827d14422f8c60680a3075a17542ed86cf23a2)))) (q (q (ReplayFast.packedGroup 6 0x2bf419e82db0716029c1fa96c2814f2b145f087ce81430cf416d869507160e241c8872d05760df42f9919f16022ab447488ed09122a4c0ff868b097a19ac848902121161f54bbd8be102aa0cfc438840b000e597c2358afb0c2619bcaef9261014e0284187433d87160e241c8833c886308bc2e2433d96022bfc32e833d272222321fac22b07e90cf615d8aad0cba135c57e937f23c21a1447688e90d4e1aac310861f26c65b0c1158ca9297628fc0148ac502860cf47ef90312b2a10c226bc4d72fc9160e0a988548a9b48dc0cd4547871223bc1c5839106fa151c4738639057615341ba83770b0608d40088a7f133e256462a8b5911b6287c5394583802225ea2a6c3750e061c8c00388de8a8f0e2c15d88e711ae18e417689108a8347bc3fe940a87970f2c309882e899708bc2e144bd872e0e6c1be92ea885700749f041fb8e0e07ea207c24324aa4c0436f401380260b740cb88f51aaa1ca21fad4bb147d0d0e14490b686830dd4af582e70c690c86341887e86170c2c60d8c330c2a30d2185cc2f185630b214bc0070e0e1c8a134c4df09ba4362123c52b0a5e259a11bc11f045e14bc2958268823f08bc2d68063021a0a5c081811f0ad6252c11b830b0c7a0c845278247196908de11b8b3e864310d4527430b8b4a2cea14bc10d045e018c2b586c9052e169c51b85d6852f15ac2d6937f003a15342a0427d872e28541cd410d845e16e4031856b021a344413e811f0d720b6c1cb837d0bfa0a5c3b085de852f13a42c28b3c84fb16b4a828b3f023e08de11d8236821b018c11785ad0b7215ac13e82970b4e175c34a937f0682043408f89fd08550a5e99285a684fb1cfc031827d1b5208bc2b5811f0d9229642eb8d6f11e509f611785b90979018e185821d0a5a15ac14b865d003a018c29b85350a1e0d0c1fa856f04fa2cfc58a8b33158212cc20787010d0a151c56c82e5197a2d441cd8973154e08c419084ca8a8f09f45608397183e0bc41cd95f506fa2a9c03e82bb031608c411696632ef6132e5038b5687eb0d0c14b830b043a14b400e8aee86870c2c10e852d0ad60a5c29b85350c7a1bec6458a4f115a0df41c291530732495c4bc8ab50b060fd214bc56b061608742d6806329ca14dc29a852d15d609f42b78b5b165e0a5c59d8b110a8e2af214bc583167509f64bc84ca80c715ac185821d0a5a16b4287827d26fe00745758d7516762cbc590806316a509f62b5856f0616087429b85350a5a0d0c2ed827d154e2bbc5818b3306ee197cb7f427d852e22b48a9827d0c7a0e0457a8a3715ed18f65718a3715c1176e1858b5b06162bac10e85350a6e0d0c57f83ff15450d0e3ae89731aa10ab65f68a811605018e1e780628477580411d82ac861708bc29b853504d316e435d423bac020c2c2c18b16846f4e9458a422f845e0874134823724fe4dfc2d785730e1215bc00388d5068627b4396856b06820e2412485db0476469417185d70d9218f43798701274a326231ec4b317821cca2edc02914ca194a11bc22f043a09a411b85af24a61b6c24f8d210d820c5a241c6730c810c660ff90a8846f176c134821d0b9215cc11789ed0ad615bc1a08237063231348c8864b08550c661a085730d2a27b42b5856f0db61d341cc82d513fa0c64215c2490856120a18cd423237e062c0e48318885723cc3648489081e2424428863d16aa4d9c5a5423784d208742ed85c90ad608dc62685d6846f0d042b989ed0ad615bc3a6839905aa10ac2418b3916322c245938ae315361a44118888f0b9e357a117c21d04d2176c4f6856f0f2608dc23a85af2a0a4dfc992822f021b22243648581021908be25988f314b2103c33489090e5647744288be1015e2e74117863d0f7b2ba45fc8b54846f4d641a085730c9608dc5f088868f2715ac2b787930b5e54142eb47938682192c3c942378d2a08dc32386b08f2724ac584464b8d2a27f22edc21d04d22614a8a45478df61a3c4aa426984d22bbc2b78269162a176c10e872904d2169c5ae864b0a8e1b1624f89211a421b0609689668c97344462a8b250dea2a9c334840f09662b0456c826d0d2208c4172837922da1ef4a618c51116a3a9c2b987928a8f151c9ac45db8ad62cfc134c729043a09a462a856f043a34442b5864b0bb6197e1be83968bb7344425985850dde4e4c254897111a2232c55886c5081e374a2c2c4b316461a342c284a911621bec2ed8b848c9715ac21a856f0ad617f62158b3d0dde1ccc456915316ee43ac3a24269843a3154394856b0bae17f413497611b7917f6259864b0bfa36f2325c4b30c961bbc2548dbc8c9721945048c8c8bfb161425493930d821beca688b848ba335343679301251512f616a86b8885719ac3348b928643173c2fe421d864208742b5856f097a1ca42eb842b0a810c8610e8729064215365758b590a9a15d60088afe8a9b15bc1c4864b0ae64e945884321843a15bc19084bd8b1e1c2c9bf85c90aea12ee25e84012c064a1425d43218e5208742b7854d11e61b242e88a6306411746bab93a48abb0044561454d8712508c32581690ae64d6c2a645478ae64e921e2c1731a39087610e856b1676151c10e856b0ade0f145848af7264222b48a9847d86462b8a1e2c5470cba08742b5855d19160f1459e85730dde172423a847c8abb2b8c52789330869151e10e856b167d) (ReplayFast.packedGroup 6 0x462c3a5886d18a2285a0a0cd1f093215bc2e585370a6a259a094d3a10b31006e38287030e0e25044ae892f12a2006c49d8671127e0b1492a8928803701c400d8421018a1c144a8892f0e0e25040108077077a4c5c54f83b502520f3c49f412980a601440268f7321323ca40ff8780814f46840e391d32e0d02861a889d0810f025c0b740858d36473202cc547010a0b6416b808709ae0df40508059010a021c38182db014e2cbcb7f83750153253c56a40a78912021e042805901420e2c1c4837d010e296416d82bb0182029c1ae8709015207dc205801d00222d62054d37f14b21a4411a82bb052a1f4c90b916f110605a40088b59003a27a42c785d72e762152053c691046a0ba42e786ff03fe0a543ea87d310e245bc44788830d9205a44f4842d0bad021e050838b0712296411a808500b20ba42a3839105760df40438129233e0d7437f868b03fe0a543ea87d310e202a490b85fb10aa0f1c0a980a70ae614f452880c125e6175a094c38b0712296402c80a105760df4b6181f707ea0304348854100222b5a060c0111645021e16d82bb010e0304b61835c8183296411a82e90dfe1a2c0ff82950faa1f4c3f48871242e0ce42fd8131078e03041e786c90e16246428285090bae15cc25792d281832c84b778b22815310c42c797230d91021e396919b29760a6434c870904a2331440e408580b202841c58389072203041ac8a59010a14f429c80870152029c8cd8ca90e12579c01695c681530d640428855018214e429e838b0712296402c80a1072202a2086c0111ab5021e1ac808510aa030429c853d07160e2452c805901420e4404380a9a616029c1fa8be0814f5b0c18c835c810f03041c58c0502822d8c0438359010a14e429e838914b201640508101256a25846c98bcb18961104222822d2d8630fc2f6835d03fe418c8538b872135021e1ac808510aa030429c853d07160e2402c80a10a8e0e445b987f50e9e1d340808087180a2d8c6c991a71796181c8a1835c810f215429c87f516e614f439686af010e02a46cf867f0b2607340538c3f02ce04b45f040a98112134a043c967080244a487b936306ee1a82042c0a107160e241ac8a59046a030402c854707220aec1be80a9010e02141708695021a04a40b196310a7e35b44fe93651ad21634124835d07c6244c2eb41298a8e0e2c1ac80c10152021404382e10722043434a94f90bd502a602c80c107120d6436487010142151c1c583910e5a10c411785730e9e16342e585d702020bb416e89a10d5e12643e285eb033a04a4054818085db040452c82e9057630145b18bcb2d860d742e782ed06ee23e454b435980b202841c5838906fa0ba45da82fb17c20d643ff88b925fa534454f40c180b202842a3838b07120df406082df05ba5314bc8857309ae175c174801109662c8c55292d310a61ffc1bb835881830164050854707160e241c882bb0182163c9bf84310a5a29641ae82ed06ee0044552435d80222d52060c38b014201641be80c10ae61644174835d2c7a0d621aec37715462a5c1af8a9a81830e2c5b192a7180a0164050838907221cb415d937f24a2467c1ae841f17c2001c3718d0f1b4e48c454385a10181107e20f84bba1ea43f42d0903886bb21542a1835c868300d401b834111b111ae7b2832b1ea1107e55b82ed16850d76385874f0d321a5425d8152867b2d8c40e40a78a465e642a6405981420e2c1be8059014e0aec5768aab15c645ac56183f5067a0b6c57586852402183cb618ae8867b2aac54883770cd6107c56f427f8cae4aca128c67904fd029e050854707160df4053825115d62b94279872884ff192413f425185b60b7c16e8bb505f60cf41248c3b2c9e2fa2053c70300b2166c053848904a22baa053c59b0142151c1c5839123c20d745758729014e14cc2988973254e11ac25ec377152111ae87a8f6f219a40e4804847f02aa17621aec2df05ba135a053c16900b219745718adf0aee1f6202cc0a10a8e0e441be846b26fe0164381951526562bac0538729003a14cc298979913d212e44278973254e05a4286818d239a11741ae886315220ddc87a435d86ba2e0202cc46b0a8e0e4402c84bd2f22359c57244bd95ca10c408f801d0b8e2bac0808499093e0b6c4b3816312ed01662cd846b26fe0e4402c8153097a1c2cbc884bb99ee12ea25ecaed23122b842bd8ade80b312f4003859b0a7211ac9bf82bb2f225d4425c805915d618fc33e91cd22f6182c90044bd871611ac9bf80a107120e441be84bd0b0a5e445758aed15be18c457445858b3614e225ec59b26fe0aec5b98153097a2bac16d8ac305ce0dd4a68979716d512f634f856d094511ae2c6859108d63604575446b871602841be82db08d62ed417d82491556593c561446b8b1a2b94050858d05b616445488d9b06ee14e487c40a789e6163421840a187122b6c1c583890142029c23584bd0b0a1ca42798afe8b0b2d8c9538aff15f22f8487a847f15e513ce296801c897b029c050854707120b5c16c84bd09af35dc39444bd95fe122600e872888d70bec050440ba6fe1a6427940a781421c0c4a780a6867b25b439440a785b6151c0508bb525c60e241c880a7233e0b7416f833d0e52028219ecd7727762a4c57d8ac517c2225a053c2dd05be1a54b4785e10e5232a42018d771a5d02861c48b010142)) (q (ReplayFast.packedGroup 6 0x14c7bc8f7d07da0144027846b11923d442718f8509be3dfc7b282190296015442b87711eba16d44dc848113590a0661285e8839b0c1c45240d5862e1b6c1fa9373039d02f62cd839f0072012c110806d1032201c430848508f20354adc871109aa14e2043d299204602f47ea808721820a0426f90bb09aa07349b4896e850307347d49299204602f47ea88930f2e430c3c58187200a42d449b90b2839b4a640e69022810f42cc8619299204602f47ea81911f5242d418189cd210e014404380ff08120a02043d0c32532408c0c98f1b030e401404981911f5242d485989370f1e1dec05e8fd50606123c26a80870e22273484387910fe6052c85f84c32b7a28acaa690b908420d2c41095c30426029a043d2992046059404397672b4a3422140d299204605940468213017a3f5404381470a861c448598303050228ea149c40901a505162238145256909a6a4c944084bf2fc44494235865606ce0a49442817b08d485981cd017a42fc0d98409080a25ba0d9d00503661e2440880bd217e03fc0ae804f010e3a24046825f217209a453b84d509f213dc85d90c5126211b40698f6684d3097c0e6896e84bf057405e90bf2186110494283bc84b31c1c3929155113106ce0e68fa9126e42d205ec1cd1f5242cc85a8235200a24dca1781b309ee430427f90bb07de0544861804b009e057409e802b004635f43c7877b03263c6c0738093016234fc12580bc8367431402781cd02ba3ea485990b5046a401449b813d0056008c6be942f09aa1e3c3bd878910220c0c0438acf0b3a430c860819309f23c6c85d8a2b08c2576421081b284a30a4c5564235830e430a0e6c191218506ceb5e90b8835b03745c486e8810f430c04382588353089c5ef4087810e40140d181a91faa4824027815f045d021e0e6859b010e54d478d8235039a166c04395351e3606547d490b501ba06b418190b2810f06a47ea81b30ade092c12881cd0b36021c0d6425181c6037478d94531ecd021e083824b034e1ea43d082511e36514c85a8f6706e6021a128c12502d2068cb6a41a98372430c12890bf0b7243042d790c509ba408c2cd81a90316065447f900484a3094486181951e3609440dc902301d60524861859b034e1ea43d58795254209a4ade80b321721084ae190bb052a431424d825e852b430c0c585ad200a32c48604269a186024c12fc18b200909460dc902301d6430c0a4859b1d0a3ea408282511e36069c3d487ab0f5e4aac3ca92a10f162004416952d2aaa2294258870105ca22543ba87b5111a20c412f8f67009a08bc28784cd07e6109c69c95bd2ab21ecc249800d0cc20edcb6c425fabb6309cad98091084610a48eb80b084a33ea40dc902301d6430c2cd8e8504a243042d690c504be06b495284fd09c2139417287751062133469c833b2165097e12f90c284a306e481190c30b36094412fc18d2009094628780eb254a135426f825112dd06a60d4875f1f5109660dc902284a34da485d4235a8ba3d9a0f0c5af080a034a0e6c149029e3f540d9c5231f51051607793010d9e514a05ec219044e368ca8b90ae816f09a47ed403d805a00f48b28989036600f4012823d292a060433c80bd0c76030c4c4802d016e459492181450722068421d843706fa499c44281c7039a0e241df81e1166a2d244af8c2116890786aba8a88839b490c1c880c30842092c66c8f9d1e1e4114810905320620fcc10c81510399051601e80bd004a08f4a4a81810cf218ec01680b722ca490c0618145086e106a0a2c03d005a02dc8b292430186106c0a28679007a5254012924324ce08f444281c71a36262405e81810c7600b405b91650186108412581870876341c66b83890b2a0efc8278f0d208233441f9914c828b262401e802d016e068c66b814522c906ce1c48594828b030c21081a304960e242ca83bf036502dea4a9243047a22140f080c30302062c09795790112115468c92a6805b00f4012823d292a060433c80bd0c76490c9338885038e07840de802d018610842b781b92d3e4744097957921c6115404480b707be4f5c1d340b7828a346c2cd824b09a202dc7878c9d035e1eb411a8f3d2c463c8211acc4b1e6e3cc4abe8f16816f096405b92a10f5606bc66a8d72839b345c8a640bd847a221401e81e1005a030c33c864d017a15bcb5940bd8c9a00f4a4a9165047a22140f0802d1312030c05e937b08ba061cb4983890b2a1ca42c140bda486262406184210302092c08086ad07120e442ca82b119ee240c8d3818b027a1a74282823b036500f692180c30cf2060411e94570aae00f405e8c2105b205dc01783b908ae073436891a7082d07361dc86790776115a0d9d05b193e3d0205ed24303020b3461080c3047a515c01e882923020e440cb812f19ee11741dc802f23c202f20c0c2f902e64d2201ec55723e608f44429243045a030c01e856f0366205c0ce83b90789059e37d9112828316b411741298a5a1ca2018c2c511ad006e00d8d1f072235fa00dcd1f0932351c2b784590ce2114c33685c70b9614b40a080212d261b94018826f1a821c8c09488ef02ce0ddc00d4167893215bc2e581410a5a19b433886b11a3e351c22c80750d2e114c0109693006209bc00f81ed0b8e350409489570312159437287230dda0e5c1be81d30ae602bc33e82bb003619ac12f87c922a6) (q (ReplayFast.packedGroup 6 0x10cc47b404f80422452021c021003e01d448a88ef11ce08e40294021803e01d40f586f900420e9c23a8051009a1a043a188bf22de197402182bb055e0e1c02788ef11ce014e1ab88d2809f0e9c34f801f00e201dc0fe40438d020482018c2431229007e47b8073074e007c24c88f10cd200c4021802100ea504c48e404380ea235c1c288e68063007c03a81eb00a61784018401f922a01d40f586f9004201cc1d3847500a6013402786810cba495c461887b0d561a94112801f01be09fc4b588c7008616cc5fe8ffb2262290c0a48bdf0f5d010e0f580730372166c0298043009e4d5416794dd07922fca167c14902ae3fda13fc04d003e07ac0108073074e014c028804f13320a2c85690a10b66137c85441fda796129a010c021081501ce010807503fa004c1b981eb04fe01d400981fd00e60e9c1678475147a49ac462876722f909fe0f580750df2290400941fd8026008403a873f0e2607f42be8597082d07f603983a7059e008403a847500e2014c0288043009a013c03b88cd144a1a1c37b84a513f615b42bf801f24d64de41f185a921563fe489788c30a42147406e85f510e604ec0fe926080e701cc03a873f0042165a039c85500ea07ac2be807283d7008447e4073804221541ac8073074e31bc8a0402184fe0e9c0f5804f0042014c28285b90de201d213fc1eb009e00841d380530a0a589403a807100ee5ba4a6988ef123a09fc25341eb80a6013c010850500e601dc1ae8013074e01c403b84ab00ea07ac1db885b10b2485c8a9926b07761a4c3ab43bb947a228c50543b7874e01d40f58053009e0084282850f0fb907ae2bc890080430e9c0388077083612ac20d83b7083e01d439f859502d215cc03a802100ee05ec47783bb2362459c469837505b6030cbd3827711be07ac1e043bb80ea0df41c183ba876f106c1db441f883601d439f83b72942165220dc58b11ee240403a83a7243623c424c88a11229105e029804f2282174c898440b91f601d21f1d1870e850dce2be857914390b3e038805300ee0dca11cc239059e1a5c96d43738bc212aa03ac373078a01d2176c56b05d90f1669080591afd0dce1d3807100ee01d41e284a50ada11041b9890100e201dc25593170d2a4cac2b983e311ee01c403b84ab262e5cec42888b7271e242a1f1ca05146a18cc526437380e20e9c03b84a509560f142b68db30c7211d403988550a860dcc1f18071074e01dc2528421009a007c23a83590ea6517c79c43e380a628f450e89ff0a2229221b9c07300ee150c029804f0e1653142848573095e24041f183731422216c98e43e3a5a648fc42c931d12390f7e02c960e878b18e40298051121a24421dbcdcf074f23dc1e283b7009a007c02983a70656239a1e2c04d003e014c0278b751fe10eee1b188d68063244401888e6876f013400f805300a2428423190a482731e543df948102710e9e86f846321b50dce99b89fe86c7014402697cc86bb1c642a1407580e601c403a80772b4d0d665db851114590ce6341889c863315dc969411382261d42187c19d1a46068217dc83f0e6d0bd600389930bf10bb62c685630ac2193436c94c0858b1a5436b42b18d06103423d8472852319a4346857f264222d4456881f104a454c8c2927324761d0c3c082910d7a5f5214ac523033d0a061bb8b6c807f51f4bd38405018651e495388e3007d09fe06488e7048e14bc29586bb1b2e16e48f3426584fe13ec9dd42418e0e09945d992c10a662e42009c01315f221540f6919916922b9412083ff1539090642a81ed2332004c03d8ae51692293cb3b8b4483db09040f68ab710aa004c57c8281159e593c3318bb516810a060f682fb10a9090655b801315f20dfc57241ed96922adc0098b7903da2d1416d8d3c83db004c57c8383149e2b9200bc50f1751004e14a8b4900260a045a240139692241400b81ed1616004c91188ad22a6492c5728ab70df60e14347874b0ae626fcbb5401383da005c5a4885500262a746539348802721549258ab70d1e2b941c28b0b0e6224141bc8acf2bea5c444dd86470c9e19545948241166a262c0c88013073507b65a480170ce2525448285570dbe2adc4c48b3509660ac4572401782f62cd40b481ed002e2c2c6108a9d2ed6326a00bc669002d07b65a4817b166a12cc1628b0b03da21341768acf06f22a7416d867315ca4764a128b4285db07b4426883310aa05ec59a84b32bea0494267850f0e510b160bd8b3518422a741bc8acf27ce2b9455b82b18df60e142548b1a852b21541c489df27de49fca108acf0ae62d0c0bd8b1b15ca0b942e786ff11f22cd2140c73f15ca2d2437d8a4f19160e144568ab722a649c4bb5925683db05a40bd96971669046608c93b081430bd418b401f9ed601440278f5108d60a5400f80a105023d22050c01f052a0144027846b1eca08647a8814b0142063c0c48f5d1ea6305439a401f803e01d417e82b11ec207b4162826f1ede0c0c1358f48858b02847a483031edd028677e829500a2013c2358f5102960b147ae81831ede3d4c1b1810b02721e5c95087a309d6028404383911ee10b1614a8051009e11ac7a8830f02750ac61808f6e852b013c7a880531ef201cc03b84d509be138c7bf8f851852013c7a880531ef2137c7bf84d500a211ac7b28219029601cc03b82950fe214fc3888348852b) (ReplayFast.packedGroup 6 0x172427c90f321ea166c26a83ed033e01b481c80b321fa0c843d987a908422044aec95b921e20e74b5e425980da02cc20d84d509f216e48798523045201b481c85231f6a053c145859b033e069cb1387af1ede115422d421580da40e40aa90cc833f067c03682150166106a0cfc52304ce096410a80b321fa13e42dc90f308da3dbca2e9627033d099e12c821500da02cc87e90f50b92118427c90f284b3085403680b321fa106c8698259005643d4ad5846121e50966291806d042a50642dc819a845301b40cd4215842a148c0369039016643f400985a10b3e43d487d90f9081236cca0c8196842b01b481c80b321fa085487c859f0025085605990fd1d6a13e4879846108da43d41498f6e82bb03ac0ab83f90b0d01b622981b900da0574059942f21f243d487e859d2ed207ce12c885482bb43ec0368191276200acab59768824b1014bb44111aed203a6202947080db06e40ae8eb5277613e427d84f121e6012c08c900900da102407f899b04264ec401580290046046c088801f060a3ed48788d9d07d643340a880e90722021c092826720ee08a42a190fb21221d240c981f31e4a092c10a4125810e0fac025878f0ee2049406f8b6881d343bc1ca90f31a162f2c0288607219a43fc84892f7064a30f2036c0b321fa4eec27c90f321ea11841f68119009613c427d84d502ba3ad495985230056046c7da803501d20e4404380ed060a43c44988819219a11cc0a8806c860b101cb4987490a8503a687e90f321ea118487787a506d603a403d411d83263c92074c6fd164a0e0457940b38be20c6c074815d023a3ad405983a31e4a036c07380e51ede43d485a9301102a16dc18283910aca36ac2ca40b381663c941d1c3a301d102ce05990f309fe11220acd3692ed102ce18d9009012600cc86690f902b203a402583ef08e6250c3b8876d0ef21e3c405954d0166092c21085231f6a5da413396e121f641dc17e85b10786545c5db90ff0bba42442fa86248747064c87d431b81d2061c87d40e98872433481c83a30b3617c498590f921f60a740ab80e9051656a47da8197006a517422380551b1a0c6c85a443981d248da1d1c3a321e603a421c8449a6d256a4bb44439874643cc074815f2b5600ac09f43a38746566c8048c631f6a40e40a7803502be03a414581a70f521ebc955959921ea43fcac888571b4a08947b78213212242d45f282a12c590e8e07495a921f20fbc81c804b05163ed401a903921f2055c0a0c47329b903a681c828b09ee13fc87c90f300960fbc2918fb5006a43340a08f2501d222bc85a90fb1f6a00d402590f920721ca442a821d0b5e1a7c0cb90f526623dbc2318473259103a687c83ef009640e40ab859b261643ec074831b03c31104bb440e9a1f64c2c75a80e903c25da218dd0cd1f6a00d408090ff2f2e089c3b6880b2ed25d2c39e85dd0d3e189a0a0c52309ee05042cd930b189e5da20a0d0fb0e52050442a42a9831a43ea145c0e301ba2da479240e99ede40e48668091015e021c0aa80e9034a300c3d5828305164a8484880b12976208214ec3fd21fd04968668f250066021c07281a921fd02d610e85c4813703a406e90b51ede0c6c06e8f6f013603a485a80eb21ea036475a843908920e8a00cc125219a055475a82fd25ee02d487780190f2a1ea452191c301b203ac07480dd1e4a43d485a8f6f04de0274154829d104d02d61418155016a424419582190f821eb452180e901ba42d450a8f6e816b0a0ca8b829f049602d2240c1c72a2e52ec8e5824b050602d605a808688e7433411390fe88b34da4879445787f643fa22ac3f121fd114e0c890fa888b061c804443babde3dba0f4c1e900f910ce950887480a308b40284431881216fc62043a38d6e0342194c71f0a750c860758758861b10243be43059092128c98f8445074500160758461000901ae0858b608017011c10f830518ae2294035878f00163292130cd1f0ade12640dc85cb19ea091c2cc41f588220c820ebc65b0e7622cc3f188b50f9a21a417381d70466249443594d10ee6098418686170c320ca40fa4429965e2d3459d93671621109e2bc8012884716c40a043638a3215ec98d417f8afa5eb205cc17f0471023653a85390a7a4502013c027004602e4046416b82d62b5a01fc69f007d01e62cd807885eb03ac20a4099823e172a03bd23d097e026403b8238805b0d8c01640218b1e1c2c010401f803e0bd201fc01f007d090600f8240805b007c0164141803e050220fc01f0995106e00f8430807b007c01e4237803e08da123c01f048d08be00f822e843b007c10e4417803e1b1208fc01f023d018e00f80628817007c6dc43e3803e370a1e4c01f1aed0f0600f89e08247007c09143bb803e2e421dbc01f1af906ee00f81ba86e3007c1b843a7803e25321b9c01f114d026600f809886c7007c4e1435d803e238a1acc01f137d0d5e00f89b683cb007c0f242cf803e26a2157c01f134d09fe00f89a08487007c2ab423f803e08fa11cc01f117907f600f898a83d7007c4c44121803e261a046c01f130101de00f855280eb007c4be4073803e25e2038c01f12e5014e00f896c80a3007c4b4404f803e259a026c01f12c900be00f802e8087007c04640319fee3f2c2d18ff480430e243aa401f8086008400f804d0061010e00f81eb00ea013c1b1837d0086))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1451584792b6501b6028859b003243e4015806d00a2166c00c802b2ed2101462790fb0882129407f8d45032d01b687e859f207243ec07f811080d7014400c90f90a3a014400c806b21e601b487a930b003243e40028fe309be50b414180051fc600ac7da8105028e00d402390ff038242d415282a108e6119c877406d8032166c0158eb5024a034a035c0510b360064015806b261603d420084a503c243ea035c0f12b8a4bc4a1680a51d6a43ec03580850c52112cae1406b803200acbb44051803243e40028fe300563ed40828147006a3ac402884c700da43cc1f7806b0f1a1e64422962b024e0d1c29482e5113e52fc19f822125b101ae0158fb5000a3f8c0a387ad105601ac0d3903880d7006487c806d21e60fbc0158fb500a243ec0028fe3020a01ac87a85bd146501ae87d8445003243e402890fb000a3f8c03585b1192101ae00c90f900da43cc1f7802b000a3f8c7da810521fa118403584910146183c87f406d803243e40158fb500a243ecbb480051fc6570c2108441089a43d479283f90126026c804806d0ef2576c21d406d803243e40028fe300563ed40a380350f322114b1585e900da14a204dc1052b764a5c020409380560064bb490f921f6570c22090f5207215bc0ae406d867e4332028c01921f200147f184df21e613540158158803300147f1802b1f6a051c75880190b36014481c828b00da069c3d487ab0f2a1e2c4499555114a12c4172833b29da1f84184822121fd01b600c806d08ae43d42dc90fa80db006402890390516166c0028fe300563ed40a380351b0501460dc801980da43d40028fe300563ed40a380470032022c1f48407080643c487990ff21f6024c44984d50a72014404d81872012064c79280fb0442086c83b80a72121026e036903921fe43cc87890f5000a3f8c0158fb5028e00d4023809b2122029c83b8221017a352a04dc035008e086c6ac4093a1fe43d40028fe300563ed40a380350f3601440d490cc80a303ac073811d2071006603690f5000a3f8c0158fb5020a051c00c8c4109aa04dc3cd848f000a3f8c0158fb5028e00d402390cd25ee014404380ed0446115c3b840198126402403690f5207203ac00c4093a07201b487a80eb000a3f8c63c80051fc640e40158fb521ea03ac8668d4321de0cac848848705fa120497b406d8056102403690fb0126068c6d98196812700147f1840900da40240158fb5207210c426a848f21f6064c7928093020a051c09b87970f4605bc173879d0fe651840b285430e2203fc021821308ea143c75880130b56433442e8349065a10b2036c06d030a3c9404d84d5000a3f8c0158fb5020a051c5258421026e1e5c95095db2c4e3dba036c09b09aa40e403682a91e49026e21890390516006686680051fc600ac7da8105082a290c97b80190f521e54aaa832b29764242036c0051fc600ac7da81052a5a1e543d488a88057114c036802b084643ea015d0390056402487d80051fc6065479280e30e8240e40368573013600ac80490fb032a3c9405990f926160a740028fe30292011c26f90f3080204fc08084a5219a43fc210822708e104fe79280e3006600147f18149008e021c6c690cc8167024c0718033000a3f8c08590f90292011ca999647190e13f40d384d90a2602cc3d494dd21e21e8421283af02e205bc3ad854b04660ba40fc81d5038902ce87c80051fc6135426f8458813701b404d85ad21f5026e87d90390516058c0028fe30292011c04d853b14460fa487890ff00725f24866409ba07200147f1818b2012052426a87350f2e06549508f2501260b0ca3084210a8a15c2036d039000a3f8c87e806d0b3616842cf90f521f643e4204818b02c614ec80484d528aa1cd40ca8f6f0f2e3c9407a92a10586108453c406d802601b426a90fd000a3f8c27190f3016640e40a4828b008e026c0a040b3807200cc8788f25074206542e3409ba1fe0fdc1fd90f1074243d2036c0051fc640e414592a5201200ae0c590fa801b0a2c81c4005801a01b481c80b321fa00142d0859f21ea43ec87c815f06190016006819f00da40e400290f902be00ac8c68a770a763324203840921e643c487a90ff009600e4a0c813f042a402401482bd035a089410d8f6f216a330c848402b800a43e4316806d20720a2c00290f902be00340cf90f30096026c87a83ed2b5204fc10a8fb50056069c3d980350f521ebc21094dd102220b4b5e849121e20e7c0a283d28137001487c85b9000a43e400695a9283208a2002c06d0166143c20d806d2072055c287800d033e02cc87e89eb2b525da487d936921e60fbc26d8d031082211c408882d07ae0f441ce956b000a43d2006c06d207202cc87e8259013643e42cf800d21e614040f989eb2ed247449ee8b4683e702cc87e806d2072026c87c859f04b207ca006c06d2072026c87c8157016643f42cf825909aa067c1f78c611082210c40892a112620f44878839d001a099c87a8405077a40e421084430abe3c92133c4d5033e026c87c83ef00da40e40ab8259016643f42cf8c61108220441eb8847105a001607580050922051630890fe813709640369039016643f413385a121ea102487d84f921e613540cf8eb50a4655d49599009005655ac87f90f107e2065c1cf8145013609a47b742678026096603690390a463ed40a780b304b2) (ReplayFast.packedGroup 6 0x1fd42e5801281730dd4002407b802a0e6c06d895b00e20a0c1c782f106660dba038c695002a199402980150d72292c394406b897e0eaa029c39b002b005402c92f8802b0b5400a838f01b5005616e82d500e203b400a820f00f6002c16f80530b2e01ac05c801309761ca49dd856d14ea439c8568ffb19663f0a05ec105104502e603580b900f6062c073406b8daa03b403882dd002a01ec1dd8441086e125c0358d410e5219fc1f2815f13de02f406d40ed80f601c416f82dd00a615c406d8ce901d305ec074406b91ea01aa074c59706b1039e47a8549025e04541b740b980f60b744ab812d0316036c0358ce90a925c4203bc6e100ed02de09880b6809b013405c40db80320e5205ec3670245029e3268208814311ac7b5407b80e2002c39480a705be0b7418780a10bd60b6c029859700f6027c98b8443017901ee00582df05ba014c0388729014e0c3c050819b072e0b541c785eb0b2e0d9c1c682db00f61b540e882430cfe02f6425801281430b7c16d816321c6028467c40a780160e5c16f82dd0e52014c03882d5000e255cad481631446013c035850301424c5c39185491a8e52dcb17819d04fa0e3c2cb877f14ea415c2288f811e76044c69840a18ce20b74027806b080e353a03dccbf2336009400a80c480a7014c394402f82ee00ba038c2df05ba0f24394406d82f6165200cc397001701b40d8807b00e2006400580d480db01c4036801900160e4403c9165284258d40c18185030e029a03cc0a106f20dd45be40718032002c05e8093036201c403681b907224594a10817d00f205cc0bb939d2c7200bc36d86e10c9a3e5cbe883d90a1102f600582db15d60e44036927f0372001c5d78ae9134a2bb2053c09b1e7e420412d8b6c80db0064005839100da029c5618379152246040c181870135029e03d8161124101b6036801900160e4405380bd059a035625e8ada817b0bf400c83f5017a034e1568adb07062aaa05ed0d11fd2425c0a58219068a1fac3f687950f1628ec7db81832886402a053c0190016024e0498ac281430a0461c409386ea2b6a03dc007072245949f3938d237e0bc4507807d1b6e102c4e7406d80da01ec0538119003201e4005839105760b3416d806d0496028445d809301672b641ba8b028127028404983751916197445a887b06722bca053c1b9002502868689115201606440c98fb71e4e24dc18197a10f1e1dec8e0409b9f820c0c8724093958a0e0c554407b80322f8403cc39100f5002e1c8800b0322148c88a8dc121c901ae1d38728801702841c8807900d624848b2807b003243446c78fe905720a6465f82a101460db47b89079030a3c9cb2580db001501ee08c809280d7026c03d81b100e60b4403c80a101fa0e4400c90d102a20c0c059806b15ae01b47f48a3b0f221fcc88b8227069501ae8688ebf0dca1ca413284070a0601ac05385ee8167006403d82d1059a1c5c5f0409b80f606c403982d100f2028407e83910136101c28183a721a2442c880910502a20cfc0259115030e064c80580fb1e4d01ee03c839121a2001403c80a1072201ec05e8303158901ee050830302a201ec03c83910166034c06a94bb197e41e401481bd043e4ec47f48a3b0f1e1e443dd87f3293a0d2c12580c9177503561818151212e01ac10c8119201624dc3c887f302da0d2a069d27f2336425c0ff8ad2816701e41c880bc80f701e4050839100f6001405980bd87ea01b403540b386062aa203dc0790722434203cc0fd072201e403d80b3000a02f408c93b10046046c068836b2116401c7b5835104a102f61c8807900f602cc6ca8fde816732fc8cd916524fe02963c182ac80f7001416682d505a201e405081b90722029417e806d062e248438b86db18b6034c03d8c831fbe0cc484582a3039e281c5808b030cba05fc24740a5859a01e405080a5060e41cc0519635211600a419893b11fbd02961668391014a1cfc0598a8f22ca492cb1a818520e6096c79140a5859a2b649db9199021a2b1203cc0a107220c9c05282cd000a0c0c05e8079124245949259635030a2a3c7e7825b1e0901e605280a1000a0c0c05e82cd05aa0c9c0dc8079260a46648c886db062e2b5c0868c45188e310c00e931080f302940508005060602f416682d1064e06e403d80b3062e0c4c38b81cb01a6035436d82d10722082c151820d140e06c486b80791fed0356052800501420c0c05982d106260c5c0e580bd064e0e44105820d036201cc1ed80d481a70e045f340bd823250bc036924b260a02ce562838115b1029605080a506060012052c325064e0e44052892122ca2a1465f8ad9284204647e940a5872202cc1bf867524fe2aa48cd80a481670e4456283f5014b01b410540a1814202941928fb081433e9c1c88fb7014201b40518019014204647c783511f620e4414c836d06263e941808ac4814b0e447db40a3a9760b34a8b40a187223edc3e88f8c80d701ac7f4409ba1a2444438a911681270dac17c93b0810b1b8436d85070c3901b629180a1276101ae195909680a3030c13b89f3098a1014038404195e20a44579402b97c20012006c1632c890016002800d0033001406c8019005643ecbb481931e4a039c87a85bd01d1001600c90f9000a3f8c0158fb5020a01440358f6f00da43d498590fb0a22061c0c990091e4a01043cb879b2542)) (q (ReplayFast.packedGroup 6 0x16a411283fd0a363682028c65d0e660e240168b47116a22b443d923f164601440bd973b167901460168b472302492c0458aa4805b01440168ad7016a2d749f384e9149e2bb2028c0b516ba19740288b3d24322c8a028cb01016a2d740168ad7000a0ddc552805116264c8407fc8ad22a60c8c576402d805a02e4580402d816a2d740028379154a00b40dc93e516262bb43f28abe816b02d45918573023a0d7c59e40b59646047459e869f082206e405a801d0c564c9c259864f157e197407f873302d253d207fc4b326fe2d542e7865d0e6622d44598c5916022bb4b8880fe823b1a7c2c6937f16aa15ac17697992cda05d400e8b3116460f9c05a83cf225644c4a7b84dd1fe101462b581fd0e5e10649e581e52d760c443b58050823716b410e411984de247a088c1b9016903fea128ad6815b02b414a40f78b1615aca6a80ed0ad6162c1ab96e901061ec460b979914be127c25091e70b1659b425c81110a5e09fc32686551b2e2f2c11683e10db60742041c58b0ad6286c07b869f0b16534c04181b70b7e46f428240838b124c042c580f70ad6095c32686550c8a59b41ab96e90f621a7ca69859b01fe14ac2ad89db094e5d440438083023229646d4838f057e0d0c33d8dac82330a0c15982070f8635ec2f68dad0c12226c7a18f871a0a3ff2088c58b2cda12e45e185052c06170207fc58b09722f0c2829603083d03de34f856b0b16534ca6a81192aea275c90440ed823255d420d40b7816e3f6c7ee84db1fad037e1fc962a819709bc1169587123e20ec33f86af08862e0a062c1871af1026e0a78bf12aa902362ba8aea8117198455f87f9164502162f2890680a7014c01c86b880a72484096892105e201f416f805327ce00e4003808506de4d3c00f818b0b961fd442a408588160722036c0df19e501765538a91070a2a3201cc41700ba00e402f80e880c304b4021405d882e00e402f859900ba023202fc38901b500e601c870b189900e601c805d010a017c07f84a1093a0bc41b7885502f616542b88b7280bf0bc4042836f00be01840f4405f80be0bc4042836f241200e413f8043080201b4282408580be0bc4003823d048a0ccc506840b03de01f2030c183062d017e096892080bb1ca401cc2f1062e0bc40b1805d00720dcc178816300ba0ccc178836f030607a202eca0d074d00e6178833306de060c0294035806a00cc01c8d9d1e02018401a803700723e946ce805d00663c04699805f189e1ae2030c44d1f81017e4f38035007200cc7808d9d14a64f647de847b1401017601c895710a900e6019805d00be001c01c8f2f025a022c42a405f80be26344a383790009017e019805d1e4600dc7898085059a52ec29184951369017602e898d032a00144e9837903fa251c51880c3106a279a02ec00705fa00e40c7812d10aa1c4404590d5208a017402f80611745022e3948723080e0ca2042c26b006604441cd406b9096171c009404f916623048b0403b906220cc8a988b322c100be017823d0076013c0c2970306dd013e01d802f047a06040dc818503264ec41b6836f06b20e2436d8855078206ac8a2403b805e00ec0b280f7047a06040dc818525660dbc9e180850a7100ee017823d194e06141b7402f847a2a2c027808b005e0e6c2dd8570805f00ec027830f01b60e1c13b8bfb00760c740278165005e026c0da823d2f722a2c2568181027a329c1b7950f00d5026e01d804f03720c3a045c17b06b101d62dd8062809f0e6c017823d15162fec13b970306de060c0c3892107865dda01dc39b005e57d40c19196805f00ec490823d005e1b6c03a403b847a00bc36d836f007608f401786db26fa09dc5fd831d06de013c1cd81192a1e0014043809b02f606e41df8fc301163fea04dc0051e46422c66f8f6a81172724856402f805e026c1cd8191228d01d61b7803b83060e6a017cd2917f609dc398803b0c06180418e81c7000e465c35f86b5075200ba01dc04f047a5ee45458d6317f609dc01d80c5232e077c35f808b02ee01d411d860901d9022e8c182390ab259b201dc23d2f7209dc5fd8a8b01360bf418e839b01b6060c1c39495061607c40458191037233f4b0b80cb0cb200ea04dcbfb04ee248418e839b0302026c9d880051ffa021c87490af13923f1204dc18104ee2fec694823d2f72248418e86030736068c0278a8b018a06e49d8800519fa036c04383870616032c01d86a32642026c45b81870ece4d241ac87770b561b84a718a7481972bac61b93fd16a5013e6948389009d03160b58cec815b046429181a080d73524065404faf024e7200fc16305ba0e9c03580c5002a14e4027800b1a8e0f7c29c88551096058c27a84ef0b2a3e5c39795f702f2007cb5f406b80d6058c0ca804f080e0b741d3867108ba1ac2035c163009e00540628539080e0b741d382df0a060b6c0ca857109721cbc0c581630a92351c056806b0ace13d400f812f0f3e00a43759635148903160058247023e091c16e8163074e013c6b480c501b6002c16d82df1b0e171c16a80590b325cac1c740c582c6013c6b482dd074e0b7c2a482d505b6046c0628023025e5c4406d83c5071d046e005819c822b4f1c1bd4113845e172a088c1911e7d043638786be81fb230445f88670ec64c8439340fb8ad218da07ac5b90b7a0872078c00b0d7103b62148b5881cf) (q (ReplayFast.packedGroup 6 0x8b43c580af0026106c07680fb017601ac08184d5023d03b60028fb106f22292051c005001640c40718137035e1eac950812904b641cc12587af00660164291814112420e1c0519635211600a4a4a814301da07b20a1c14321b636948744141826e0e3c69a828314263daa09bc2730a4624e2094d54d0162401c0488127942a3daa08cc22d0231034e32e8aad06ea322c5ec8bd517ae050445640a5814a034a092c0490096248c3f3890e822309243994103a0620c548039031254a3f7a07bc43d2d4903c6577873915c102ee0c580fb00d50266818905518164172016c157034e2f143d740218072014c0058d8b2e22060c490400d8042006c016800d02224c84456915301322c9c05d80f116661a3437387450ae60df41b886c881e3017c36440bb8dda1bbc62f8b3281334c8445988330cde1bcc28a84b1175a5c9c365800701320bfc5668c5f15b1026677681271dd1008604c801b005a00345958bad16a204dc0104099801a00b40888c93164e0abc364402d801a044407b9321115a454c45a881f003610344f68669167e1bbc34686e70e8a15cc1be810303723bb42e385c52f9e425423a8247153610bc1278086801b04440068b0904c22c2424c866c801b003404c867109325cbc057802d19822b0468f82bb05b62a9c335823103d6098c5814099801a2c5402f88f2801b0034002809918322a5204cc377055e2bc2006c01b093219c4b97945d29a611949b4800d0d1a1bbc24c85e70ae61d0c4618869010a2304433883d0b362e5c04c91512e665a240a582270d72085c005935c81332cb45d58b2a801b0014338849908ca0ee4a69856901e2026400686b905b60abc05d83b717c1044659e800502220abc580411186ee306455240b5986208bc4d5407f800e00544ca839b02ca0ca43914075909e27a2026c47b081a22d4456881f104a21ec8a99607085e0ac403f8945247649ac1468c270f0e0f5200dc04d0036004c02f8b2515be1bec5208b19016a22b48a9922900e902d6026932103d62c1203ad271156101365798adf016a013459291990e062ac417d8375129e2b22026cadf15e61fec0268ac880c70e2c06d404d80c62c8439f8075069a36f4026801515620e6c6908697036a1ca40a286b880eb2b7c57987db245222fc3b193eb271e2a5c4fa8b1c80c72b7c37d873f0036004c092806d149e01341c087da809b01ec5908c6715bd006e56f801b116622b48a98063164204a41a6805f164a1beca80922924ae0df455885730fb601340368545096605b411d404d8ae6017c2ea81110a5a01d429b8535162e08ec03997232d3659b458f9497009904a60318b21003622b48c5915315be2bcc05a8323164a036c279919927c20df4558940b1591018e00d88ad22a622d443488b315be05c457980b505d204a40dd8b1700c612c43808c6c82e30d34398805f164a48a455887db070e330420785d115922c143378a97132e2c7200dd321160a322c590801b016a06e46108053152e45b4564416d869a22cc456915324522ac43ed838724964df4564916502e605dc65d942513622c7a0b5ca9715221bec9bb4161915a454c45a8825103e1cfc37e8adf15ba49ac34689c7021e190c5748aed078e4e1c573415d853e472ca4a838e82b31be42588c0882a3065c223819a81d703ac0d287ab2542024406684792bb5053e10c834e82932eec0648078828f2a8ca688afe828b19942854017802e29520a0d23f08220c642bb854f0d860d540fa413fa3c2517413b40d78432035a09bc05901b504c61da83b10826074cba441278b76047a05fc0bf173904962bc8666820706e411b40fb82c60e9a060d22915b502365488ac315ba2774573408381822b12016c0fb058900860938021005a2d62010c087024e020c092802102061b22010c08d024a4c9c9bf80210f7a03dc05a8a590cba09346458bdd116a0a14b94408d965e008404641258b3615cc2c6858f2bf22c9c1af8b2e810713540938083024a023400e81108107049c041851509aa0494046801d227d049e09381372a0a04c209bc695066e27b42b9858d084604dc58393a5164d04de28a913f0b661ae2098c1270d2a0cdc4f6937f0f7a1b244798c93264222d43598873264a19bc52c80b5111e2b9a093c695066e27b45988b13264222cc093937f2a0a2d54580972305d22bb2093c5730b1a47dc59e412587120e4a091cad906f22a9a08ed38f166d046e64588b510f6209432e857708fe53cc7ca84c081ff2cfc57b836115c5035e023814b19f503062ae8ad6816b2bcc0608ade810716c408d406d80da2cfc0418b1500a2169c32e8733116e1d9c0fe817b0ad60d640098bb70ae63662041c1eb0b4d01b6028865d0e6622b48a9806d016a36f4bee92050afe12dc0418012816b11f457b406d915a454c538837d2fba15cc4598371086a2b8cb4d84ed02ee05cc59c82c70475014632e805116ba1ccc456915300da2c0405a8b3d24e2296a05ac05116ba00b45a385791432199a036c05116ba197407f873280a30144580869f0cba00b45a38733116a22b440f887b247e02d43858b2308fe0ce441b973b044a2cf42c884b9275e5ef4a7f8abf01ae2c4c2518bbf0bfe46146ee85cd0b9e3ac41fb806d0866189205ac02d168e245c48d8b311646022e32e8733116e1d9c45a887b08fe15ec19c883715a2) (ReplayFast.packedGroup 6 0x2c011804500b2025c032806700d2000478783e91c96057caba807300a6414c1fd905c808b002c011805900d6025c032806700d2000478780f907d2392c02b80451b4e08ac14f8cbf0532083c0578bcb123e0094349905302c603dc63f40458016008c035800520320c04561800b004601f41798ca900ae369c02240578016008c035806500ce016c0029019060200dcad4905d01320fc427c904a8003406410f80050602096c00087ed068a0d2c3888107069a032402b40658016008c032807d06260bcc65480a30a46369a051c065008b008c0058005012e01f4178831320322a441798ca9204252dc035821f060201641be905d129e01141a285231b7d01160df87eb0fda1efc3db820304020d6c3458c8d008a333a032c06b000a002c01190190602025c02c806516da041c1a6814901761ca402c800b071e0b4c168829f07924eec6d3406580ca001400580232032096c787806b0602392c04b8bd31eba03848298be1070e028c0578da71585019600580232032001412d8f0f00d62f4c02a80052032087c12d8f0f20b206340ca8fff04f63e72011c06b000a008c18080b700ca087c0aa809700b20df415d81a50f561eb43db87ef068a0d2c3888ad9151e2f841c38aa9022a48a40ed88bf0bba1d8c08840b780fa0bc402c838f054a0154032806b0046087c01b8155062649841f4812d00e501966c88064815f561c11582990cfe247a032c0dd012e001402c8065071e03545f0829f02560c4c096813d014101960058b8b012e33fcac380dd1bd60364035800500460c0402c838701463d447c380af02ba3d4c7b280a1046a01943ce40af9bd60d9c1b2867f00fa2d8c6028ac317960282051c3872b0e148c0298367241219fc6024053801605440cd883b01ea2d8c95a40018f6e4a84180825b000202c2011c0af012e01ac002805906fa002c15d810304ea419401182d5070e0a940768f610212031c7e7815b016d008e081906500d609d40578097000a0164005838f01da008c02991e101463f3c19583791585028e0058053002a01ac04b80050a463e941818ad7014655d483f80b5176d008e1be82bb180a031c7b080f3142a0344800802313ca04f47e740c7818e04247e785232412028a084c04902aa0cac5758aef11c2354c33586ef02524982081c0af1cbe01ac0aa8097000a0df415d81f704560a7c65f8103292a28547b08109123e0b84789810101220974129907b019a300c348845f1101042614f83f503ee02bc035800500b20df400a810905760456136837915522ddc347811482070a7c1fa81f7015e01ac0aa8097000a01641be82bb177601e437d8103002a04240a48aad0d1e5dbc08ac23123a904261bc8ad6820708ac0fb82bb0592247c1708f611e260404048825320f6300c35491e88177357456b40af817608ac14f8a3f015e0d3404b802a81db03740768bd31ec102ee832806b012e2a441958fcf015e0d3404b80050a4602de1898be0815f025c035800500b202bc8328a9106563f3c05b83870a460c4c7d2830316dd02de548832b1f9e00141c7892d0a463e941818a8e815f08ac14f8a3f03ee01ac0aa8097000a01641be800b152232fc01480af1f4a02dc0819495142a02ec08f410398222dba05bc015180a04ba057c303022a2d7c5bd8105021248a437d8c12812f01ac002805900160aec12582cd05b6025c1a6823d02060154083811f02aa037405b8127197e057401480bb1f4a0c0c08a8ccd020a20143e388851f9e1dec3d592b3027a02bc0d7907f011206342cd85a319dd049e06e815500aa00141be827520ca049c1818fa50a463f3c1958d5315d62bbc47092610dde1974094c61f0919049e1a6824b000a0dec3e387ab293d02de00280370602087c1bd88030fde1ee43b7834b016e0774a1b861b037a32a4857411f800a3d84180837b10061ee405b9437037a32a47b24107800a4064180837b10061ee405b9437037a32a48104103859a04fa076d01901c63c4a05dc0dd031206948e380ae816f0c0410f81d8815f3d846248f12814740047b08cf11f49025e1668059071d01ae0358f2301f2002c818800500b204dc5e98f6b01ba06943d487ab0f2a1e843c580971fbe028c16d826f018602bc83981cd1f6206240ca900701ce1cd405d91bd016d028e04b8fdf001640c409b806b1e462f4c7b580dd034a1ea43d08795255603b487380a3200e1cd4a208581096903b604b8fdf001640c409b806b1e462f4c7b580dd034a1eac3c587a90f421e5400280590176401c0c48fb104be229426a8d2702f6166205dc73516e212d2057c0971fbe002c818813700d63c8c5e98f6b01ba06943d5878b0f524aac07c800505ae09bc83981cd1f6203ec0c4816321be401c281959121b5025e0059031026e01ac7918bd31ed603740d287a90f420164057900717ea025c141838f069a05bc29181071f6102be0358f2301470634872406b81463f7c057800b0a4601ac09381968147002c818813723861ea43d0805900d63dac0798a15054a34d40689007069a023c4e8406b800a002c81880e3026e470c3d592a10252097412587a9255601ac2cd8e9b00b20df407595db2b66309c86f8421081a0a0c8eb8961071e230c1bc80391b922b62035c06b0026108c872406b81463f7c002800b2062038c09b81af0f564a84094825b20e6)))) (q (q (ReplayFast.packedGroup 6 0x2cec01188bf0ec64c840f58b10804700645ad800f15d61bec5208b3b15fe49c419a401f81b60e24000870300ea12e42c889e912324dfc2868c23018a0e6a00cc063157a00645ac870301b60df41c48aff22d602a200ccaeb00be15d200ac00b0735003e009800d9a4200046bf400b80020062004c8dd06ea23b2001cc69154d0006001805906fa0024aba800105c60d94b818ce914be286403689710b4d000600180092aea002c291800100b20c5c00682cd04de0e3c056803d1a0208bc2b8400d8006002490480810112002c2919575000208b40028be1192e1cc41c382e1016a003c056800d014e19fa006c003001600040049575000a2f843988387001e02b4291822d2412020417080b5002600340a9400f831a032c07340098006148c00080050016065c1378009062e2f84a4a96348013002c0018523033600040cb826f001208bc009822d000a01641be93712e0624846748dad01aa297c330806d02ce169a006c059071e05ec21185948013057c9598ceb005258d2001c0150002003413782cd0496002c0358dbf045a001400f8b8b00063c3c7ae8033012202c43bc878d14763e7482e8047044e331c523905301f64152001c04704de092c52187a90f2a1efc0048023027604d4001800f004a135410c820324c217cc1e683e907ca3cca011c32b004900263d592a10f521e540588009012204d4a5d80a0803f0004006827104de007c01180e3062a3734155402380020034137800b003e344c1388e4b0556414a00fca15002a0004006826f05b20b34125806b0016007c0118f0f1ffe042caa692970269007e00f8f0713ca0096a5d8f18803f290c3d592a10162023c068401580020034137824b001601ac6df8fcb1e0a038c0d287ab254202c4aa780911f8e28547a8400d803e00b400691e11ea10036005801f1f96009478280e300d636fc0d287ab254200c47e98219009200cc22783e91c2e00b4002809118060334aed85e3051e5f54210847710363fd4080833d094a3ff400a800d07ee5842018c02d2976000200fc02d000252ec035801f0432089c857401f803e00b4012800b00d636fc000822d000a00c46028b6305c22f9406c8101006e290c3d687ef006a0d1201bc0471b7e0caca5d8f19214a3d9401980eb1a4a42ba018c01f008e00b4012800b00d636fc000822d000a0b7c018832b29763c6401980e31486113c3d583e90f16010c51d8fa702c642a41fe90ae8063007c0168025001601ac6df8031171631c4002803586f22a42018c2df000201ac50a8031068a0bf4ab6963480631fac3f787950f5a06cc8e18f06803f00b4012800b00d636fc000802323c2002c000806b003e0864a5d9020803f002c7878033171600c4023806b000a02f47ce905d0016414c7878f5d01222e2c019800100d60fec66391cf2b021de43ef82fd2bb656f400f9635084241145b18dae8063011c000822d00d60014005810105c2417411380bd1f3a007c82a87df07fa473a016c025001601ac000800505060b4c16a8387053e0a940188035005a008c06a402d971636fc0168efd01423d94019807904320bf41a2834f01ae1fac2cd87bf0272469c10283cd1ef100d66df80348063002c01282a5050601ac6df8031006b3f2c7a88f050122300a018c00b004a0a945c58055053e0e1c16a82d3050601ac6df8001045a001401880231e1e40847ae905315d601e401980cf04320bf451d95811f3a0fa4030403180aa00b477e80a11eca3df40198aeb00f2086417e958109160d3a016c0d518060cac0488f18804b002c0358dbf000a00dc0128283070e0a9c14d829f054a015c05080dd005a00c41958bf51a4e300c8018009031210547d3403180aa002c6df8fd31fea086470d80dd034a300c3d7808f2bae03dc7f6402d9b7e00c470d802c80630cac73a802d9806023c41c4025806e00040358005023203bc012802d2976028401892bf019500c606e8015001600c419590a514861eac3d6878b14763e9c00f81132152168c01a8b47067e037a018c055001636fc7e98219008a00c400f8ff91f1a063418184871f8d01167fa96430bba1a7c0d788790f5a3fb44048ffd07f6188c8e689ae805b000408c80ef004a005401b800b00d600140168f511c360374065964313f23f4c10c8045069e0bf41818d331f1a007c6188854808b002c018801f1ff23e340c683030ca2524a016c001023200dc0358025005a02740c48045019602ac36697c4808b002c6df964313f233fc023809b148604ec7a48fa71f7a1ea43d784d50432575c15b8fb922ee32b2016c11900a6032c67f8c79005a026c00f8f8e805b33fc63c900d02321a7c005804505fa403c5f78d33084200b2029cdeb0f9638aa022ccff2c8631e44fc900317de053a012c01500164b8c04f89cf003e009466d8c31032a04b442a83e30fe900de005806b1b7e00047e5802300ae014c02281891ffe042c035800b006e1f7cadb404580d60014005804480af00141c380d480a7002c000806b000a0464077801f008b3e740828823006f089c82e402399a6369a000c06b000a016400580970046392c80c8301043e0194033806900023c3c0228f9d006e014c7e581052926369c115829f197e0a6410780af123e0094349905301ee0fcc82240378016008c035806500ce016c0029019060200dc04c405380d6) (ReplayFast.packedGroup 6 0x13200bc01b0046006402f80170026066436440238032017c00b8013004600942eb870b000e11a42fb8591011e0bcc1ee8120804b017c028801b0c621ef2011c0190e16004c01186990c02006c1e3846e8047006400b80510026006c031863102362aea00cc01700da28646458019065e005c0368545077d006600b806d0026322c456923f0d8e0c6400d40178026003c14b842b1666066400d400f80261cfc01480070046151400c800f1916183445688b722a61d9c191806d002e2b82007c0130052008c00c800f069a0094573938f006e22b48a9873f003605846e48053014900de9c788ad22a61cfc00d86fd24d600dc5744025943e2a443fb807d1555003e012801905d20e041a680290e7e00e400794d1143e36b201cc0250032004c01482fd143e00ea012c019002600a417e8039004a00ee1ff8a990afa00ea01cc013005200640648381001e2d3c3318bb92865009601480190026002c01a938b0e7e008c1c0801b0b2e372416788bf118a15b43b18767271e2cac5b38b0c8033006456d80230052001c009873f05e24f9c555802500f62bb45db80390e3a2ba437e926b11d622fc573876313ea01fa01cd3e71556001c178802500f62bb439f8a190d1e238447282fd15c200e42be893d09922b9c43b82b501f900962a2873f00da18340fd8ae08033006401280230e7e03a201cc03900164f9c02d810d087e01dc0f182f6804b004c011802927ce0bc437d8545000e1cfc0fd871d00da006c2bf868d009e04945fb8867117e1d8c9c7873327d618bc01e89f5151a2a9402e8aa1119e07fc3eb91750796009201ec0130df6013c433880f0e7e0494011854500da02145a78ab916961f5c8f89175070a07fc3098025804a276200cc0290026006437d801b0d1a1d0c45f8763271e4fac57d8a1f152500ee37d804f107a00ec9bc922f127a45f4455813305e9008e014803d0082008c57b8ae327ce1cdc1d98ab4804700f40114041869a00f439f802301fd00f6014803d069a01042eb8ae307020ba45278159164e003e00793e280830d34009873f084e4e9499b8a3915ba22fc06a93cb014a1d1a01ec013008200f402a8ada807b0104014801327ce00f455580558df6290201ec029007a010421380130d1e01ec3d3816927a20df45174041805200f457b8ae327ce2ad4914809500f500f6014873f007a2bdc571806d167a4f9c01c800b156a48a445f876300822ce402d811c80834f9c55a9229117e1d8c17888eb166e27d49f58a9a807b004c39f8a19148100a639f803d00aa00a468680fe8053004c01e806100520104549866b15b61bec04c40418026016401e808900c200a402087fb003600de01b800b15221074026c06b15b9010639f873900822bd43fd80f08083197439b88b70ece22b48a9870d003615fc52a89b3246a020428787210dca239456d8a9103ae2b9a014c0590026018439b80410ff600a439c803f0cba006c2bf804d15b900a60448035005101061258013007a010401e80610e6e22b48a98089074a03045564061811200f402c80131a4e0de41ba809f15e200fc06197a7001601141ae831d133a0182044c03d011a2f8404480130e6e22b48a9801924d5023e25c97e929c102360448055007a1cfc0468d0d0e6e22b48a983bf24d50236044803d00b2023493588bf00161d8c9908737271e0dd457d835d15e1023600c8012811300f402c8afd0ff62ba202ac03d00b2004c02a801a810332dc02840559026222c90c921b1142349c1ba866315e22bd457d80812ec22c0201ec0590026022401e801b00aa222c1bc816a80ab2a6c335837913661bec571403d807a0224571801b2436228402a8adc807b022402c873f05ca1bec00d83bf0d1a1d0c46088bf0ec64c8401e8b09279210b2044c05924e205ec0f583590ae602240468add196a2a543359432811b19a499088ad22a649ac046922928662a3455d837d13ba0b2c55c408da4d62aac0468ae928120df416540898026092c04f926f00020df468086db0da608f40fe817b06b215542b981eb24e21cfc56e8aaf2452293ca1988c1011e02442cb80890cc61fa401b8b0d161e079c0a68b1307921c8202cc09d155201645619229117e1d8c04d803d0fca2b1a04dd3eb151d016604d809d0e7e154408b8aa901261f945278059158d027604d8013013a2b145f0837727962b1c04fc291003502769258ac302d249c437d8acd084e1da204dc09b158a0d84561409b8136008c9388acc81372aa45618765245102664d9801a802f005c00d407fa7d62a42007c07f001d0086010800e812f583c0074091817e003a014c029001d00e601c800e80e301c4007407b80f6003a047d64d001d0226241800e81030904007407d9aae003a03cc211001d01d652e800e80e7338c007406b8cca003a034d677001d019e1a9800e80cb249c00740618c0a003a02dc80d001d01661b4800e80af5fe400740559842003a029c6dd001d012618f800e808f531400740459122003a021c695001d00de349800e806b19cc00740338cde003a018c6b3001d00b635c800e8053002c8ec402582aa139a011c88b003500662bf801a801f00645ad800f069a2bac63986fb004622b48a98c6b0e89008e007801916b62bac3fd8ad5069a31cc174814726424e3c588823f1699003e00c800f16b62bfc57586fb1482)) (q (ReplayFast.packedGroup 4 0x2e456c4003801e001c00b800300422c0a001c34d000e005c005800f000a000c01a938b004e01a40028003006a002c0438ac1071e01e41448bdb0731001e008805f002e00640058049000e2bec02b8a93000a021c12a8043179a0eb4b61936300d600b403a84011dca254a008c02300be005c02b800500220352011c05f002e01c400c870900ce49fc1be800b00922c045768b4f157e0ba4331885f06ee008a00cc017008601c40128047260a5d4400d857300322afc59e8cab0045006600b8025012e0df400c805f00522bf417494d100ae2a82014c0170032009498280432ea2006c04b837d0026002c04380470ae61bd4014803300be24d40188af71956015c549403186fa002c02182e929a20194018403380be2ab417494d100ae2a32014c6890b9e19a4990840d263622d4459887d0a4a149c40f882510ce27548c2810f24e6039402582871735009600c801700be004c00d8063004a00a43349321081a0d8c45a8af5165a29f455940298036018c0218025001600a40358b068053010c005851900522c3c0e18b0d006600c2014c043001601aa012c07100be2c045988b55157e223c4378bd10047015c5524019802e004c0118ae10032006a011c0170086011c9829751003615cc5558ae31956015c548401980e22bb4021800b06c6) (q (ReplayFast.packedGroup 3 0x7406d8001010e1974001803f000a573c0048edd226a002c1ba834115522b2c5638bbf058215ec28b851b10b236842d4400b8026001c02f88e901162bd2003c003001e002c003800f0026004400a807303d649bc32e8c8b162a000445a801b04ee207c75d40158006003c56c8aef00222c0c00a8b152796030c56080a505d6011200ac00f002619a4990806f116a2b0440f82cd04f200d433b848502622d42008c1d3000e000c00780130036001405981eb24de004458a80010e660ec445a8b51103e3aec5fd40118cd207ac58a4007801e000c003800b82460012003c00f0006001c581800b0b2a00bc00a4007801e) (ReplayFast.packedGroup 2 0x1a000c003800100be00aa000c0030002001c02f80130106002432e8051000a0bbc4598867176e1c6c56d806301b60b9c52c837d10bd001628f80048013015c00340058126295c38d4001800e017c001801300e2466400080051a1a006c08d80d28003004c00380712332017c00d847f003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34196 : (runProg 6 (evenMask 217) (s34196,get4 s34196 0) p34196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h79 h91 h92 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34196 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3599,(R (R Z7319 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z938,(R Z4525 u103 103),Z938,Z938⟩,⟨(R u68 Z1851 68),Z5255,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2660 u116 116),Z6174,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z168 68),Z3803,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z4705,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2039,Z5412,Z2039,Z2039⟩,⟨(R u53 Z2808 53),(R Z6478 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4092 u15 15) u79 79),(R (R Z7775 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1299,(R (R Z4976 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2235,(R Z5656 u103 103),Z2235,Z2235⟩,⟨(R u57 Z3015 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4258,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,(R Z5095 u91 91),Z1566,Z1566⟩,⟨Z2412,Z5820,Z2412,Z2412⟩,⟨Z3384,(R Z7031 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7422 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4600,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z5292,Z1924,Z1924⟩,⟨Z2684,(R Z6254 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z208 65),Z3859,(R (R Z7617 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1161,(R (R Z4916 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2076,(R (R Z5459 u91 91) u103 103),Z2076,Z2076⟩,⟨Z2865,(R Z6538 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4118 u15 15) u79 79),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1343,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1343,Z1343⟩,⟨(R u42 Z2255 42),Z5688,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z6835 u46 46) u92 92),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4310,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5141 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z5849,Z2463,Z2463⟩,⟨Z3441,Z7089,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,Z7465,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z4636,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,(R Z5329 u103 103),Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R Z6333 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3883,(R (R Z7681 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1189,(R (R Z4936 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u121 Z2128 121),(R Z5493 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z6602,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4156,(R (R Z7847 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1404,(R (R Z5036 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2293,(R Z5724 u103 103),Z2293,Z2293⟩,⟨Z3231,(R (R Z6882 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z817 1),(R Z4352 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),Z5174,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2501 u128 128),Z6006,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3501,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3763,Z7495,(R u4 Z150 4)⟩,⟨Z1098,Z4671,Z1098,Z1098⟩,⟨Z1982,Z5389,Z1982,Z1982⟩,⟨(R u53 Z2757 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4061 u15 15) u79 79) u91 91),(R (R Z7723 u46 46) u92 92),(R u4 Z341 4)⟩,⟨Z1231,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1231,Z1231⟩,⟨Z2202,Z5551,Z2202,Z2202⟩,⟨(R u121 Z2944 121),(R Z6673 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4192,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1473 u61 61),Z5065,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2344,Z5791,Z2344,Z2344⟩,⟨Z3323,(R (R Z6958 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z897,(R Z4470 u103 103),Z897,Z897⟩,⟨(R Z1814 u103 103),(R Z5210 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2581 u58 58),Z6082,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3563,(R Z7252 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z4531 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5261 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6206,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3823,(R Z7582 u92 92),(R u68 Z172 68)⟩,⟨Z1134,Z4720,Z1134,Z1134⟩,⟨Z2046,(R Z5423 u91 91),Z2046,Z2046⟩,⟨(R u53 Z2818 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4098 u15 15) u79 79),(R Z7783 u46 46),(R u1 Z395 1)⟩,⟨(R Z1310 u58 58),(R (R Z4994 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2239,Z5672,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R Z6783 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4270 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1583 96),Z5108,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2423 u15 15),Z5827,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3412,Z7038,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7438 u92 92),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1940,Z5297,Z1940,Z1940⟩,⟨(R u53 Z2721 53),(R Z6286 u116 116),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3866,(R (R Z7626 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z4921 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z2080 u103 103),(R Z5474 u91 91),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2882,(R Z6550 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z467 78),Z4124,(R Z7823 u46 46),(R u78 Z467 78)⟩,⟨Z1348,(R (R Z5022 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2267,Z5693,Z2267,Z2267⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),Z6856,(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4322 u91 91),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1700 65),(R Z5147 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5954,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,(R (R Z7117 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,(R Z7472 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z4650,Z1070,Z1070⟩,⟨Z1966,Z5339,Z1966,Z1966⟩,⟨(R u117 Z2742 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z291,(R Z3914 u91 91),(R (R Z7691 u92 92) u94 94),Z291⟩,⟨(R Z1207 u32 32),(R (R (R Z4941 u15 15) u79 79) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2145 42),(R Z5498 u91 91),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6630,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z551 4),Z4162,(R (R (R Z7852 u64 64) u116 116) u128 128),(R u4 Z551 4)⟩,⟨(R Z1419 u32 32),(R (R Z5041 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2310,(R Z5729 u103 103),Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z5184,Z1770,Z1770⟩,⟨(R Z2505 u128 128),(R (R Z6025 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3527,(R Z7191 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R Z7510 u116 116),(R u4 Z156 4)⟩,⟨Z1103,Z4678,Z1103,Z1103⟩,⟨Z1988,Z5396,Z1988,Z1988⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6422,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4065 u15 15) u79 79),(R (R (R (R Z7732 u64 64) u92 92) u116 116) u128 128),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5559,Z2212,Z2212⟩,⟨(R u121 Z2981 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z599,(R Z4210 u103 103),Z599,Z599⟩,⟨(R Z1495 u94 94),Z5069,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2376,Z5797,Z2376,Z2376⟩,⟨Z3341,(R Z6986 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z905,Z4486,Z905,Z905⟩,⟨Z1818,(R Z5215 u91 91),Z1818,Z1818⟩,⟨(R Z2607 u116 116),(R (R Z6098 u64 64) u128 128),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3575,(R (R Z7264 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7396 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4544 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),Z5278,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2673,(R Z6218 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u1 Z176 1)⟩,⟨Z1143,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1143,Z1143⟩,⟨Z2055,(R Z5446 u91 91),Z2055,Z2055⟩,⟨(R u53 Z2822 53),(R Z6502 u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4104 u15 15) u79 79),(R (R Z7790 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1334,(R (R Z4998 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u42 Z2243 42),Z5676,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3052,Z6800,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z691 78),Z4288,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1640 96),Z5129,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,Z5834,Z2439,Z2439⟩,⟨Z3418,Z7068,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R (R (R Z7443 u64 64) u92 92) u128 128),Z35⟩,⟨(R u53 Z1027 53),Z4621,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1949 u46 46),Z5302,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2726 53),Z6302,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3875,(R (R Z7641 u92 92) u116 116),(R Z249 u14 14)⟩,⟨Z1177,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1177,Z1177⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5481 u91 91),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R (R Z6565 u64 64) u94 94) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4134,(R (R Z7831 u64 64) u128 128),Z493⟩,⟨Z1358,(R (R Z5026 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2276,Z5698,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6864,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4338 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u42 Z1720 42),Z5160,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2484,Z5970,Z2484,Z2484⟩,⟨Z3473,(R (R (R Z7127 u64 64) u92 92) u128 128),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,(R Z7477 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4656,Z1082,Z1082⟩,⟨Z1970,Z5358,Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R Z6358 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4050 u15 15) u79 79),(R (R (R Z7704 u64 64) u92 92) u128 128),(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),(R (R Z4946 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z5523,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2933 121),(R (R Z6649 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4172,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,(R (R Z5046 u15 15) u79 79),Z1450,Z1450⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5737 u103 103),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3258 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z859,Z4390,Z859,Z859⟩,⟨Z1787,Z5194,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3536,Z7221,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R (R Z7520 u92 92) u116 116),(R u68 Z160 68)⟩,⟨Z1115,Z4683,Z1115,Z1115⟩,⟨Z2000,Z5402,Z2000,Z2000⟩,⟨(R u117 Z2782 117),(R Z6442 u116 116),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4076 u15 15) u79 79),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R Z4967 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z5568,Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R (R Z6706 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4228,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,Z5076,Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u126 126),Z5803,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3355,(R (R Z7008 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z914,Z4491,Z914,Z914⟩,⟨(R u4 Z1828 4),Z5226,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,Z6122,Z2611,Z2611⟩,⟨Z3585,(R (R Z7277 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7410 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4589,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5287,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,(R (R Z6230 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z192 1),Z3839,Z7605,(R u1 Z192 1)⟩,⟨Z1156,(R (R Z4912 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2070,(R Z5451 u91 91),Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R (R Z6526 u92 92) u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4110 u15 15) u79 79),Z7797,(R u65 Z424 65)⟩,⟨(R Z1338 u92 92),(R (R (R Z5004 u15 15) u79 79) u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2248,Z5682,Z2248,Z2248⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z6817 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4298,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5134,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5843,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3425,Z7076,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3716,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z4628,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z5313 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z6318,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3879,(R (R Z7666 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1181,(R (R Z4931 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u121 Z2121 121),(R Z5488 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2910 u116 116) u128 128),(R Z6585 u46 46),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z517,Z4143,(R (R (R Z7839 u46 46) u64 64) u128 128),Z517⟩,⟨Z1367,(R (R Z5031 u15 15) u79 79),Z1367,Z1367⟩,⟨(R Z2289 u106 106),Z5704,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z6877 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4344 u91 91),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1744,Z5166,Z1744,Z1744⟩,⟨Z2491,(R Z5986 u92 92),Z2491,Z2491⟩,⟨Z3491,(R (R Z7151 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3758,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1090,Z4662,Z1090,Z1090⟩,⟨Z1974,(R Z5372 u103 103),Z1974,Z1974⟩,⟨Z2753,Z6382,Z2753,Z2753⟩⟩,⟨⟨Z334,(R (R Z4057 u15 15) u79 79),(R Z7715 u92 92),Z334⟩,⟨(R u96 Z1222 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2193,(R Z5535 u103 103),Z2193,Z2193⟩,⟨(R u121 Z2937 121),Z6662,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4180,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1469 u61 61),(R (R Z5051 u15 15) u79 79),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2328,(R Z5747 u103 103),Z2328,Z2328⟩,⟨Z3263,(R Z6936 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z885,Z4402,Z885,Z885⟩,⟨Z1793,Z5201,Z1793,Z1793⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6058 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,(R Z7242 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3797,(R (R Z7538 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),Z4694,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2032,Z5407,Z2032,Z2032⟩,⟨(R u117 Z2789 117),(R Z6454 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4085 u15 15) u79 79),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z4972 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5573,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6725,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4242,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u62 Z1518 62),Z5081,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2404,Z5810,Z2404,Z2404⟩,⟨Z3375,(R (R Z7021 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z919,Z4510,Z919,Z919⟩,⟨(R u4 Z1836 4),Z5250,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6150,Z2635,Z2635⟩,⟨Z3591,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,(R (R Z7331 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z941,(R Z4526 u103 103),Z941,Z941⟩,⟨(R u68 Z1853 68),Z5257,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2661 u116 116),Z6178,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z169 68),Z3805,(R (R (R Z7566 u64 64) u116 116) u128 128),(R u68 Z169 68)⟩,⟨Z1129,Z4706,Z1129,Z1129⟩,⟨Z2040,Z5414,Z2040,Z2040⟩,⟨(R u53 Z2809 53),(R Z6486 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,(R (R Z4094 u15 15) u79 79),Z7777,Z387⟩,⟨Z1300,(R (R Z4978 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2236,(R Z5657 u103 103),Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z6759,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4265,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,(R Z5096 u91 91),Z1568,Z1568⟩,⟨Z2413,Z5822,Z2413,Z2413⟩,⟨Z3385,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R (R Z7433 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4603,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z5293,Z1928,Z1928⟩,⟨Z2689,Z6266,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z212 65),Z3860,(R Z7619 u46 46),(R u65 Z212 65)⟩,⟨Z1162,(R (R Z4917 u15 15) u79 79),Z1162,Z1162⟩,⟨(R Z2077 u103 103),(R (R Z5461 u91 91) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2878,(R Z6542 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z436,(R (R Z4119 u15 15) u79 79),(R Z7819 u46 46),Z436⟩,⟨Z1344,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1344,Z1344⟩,⟨(R u42 Z2258 42),Z5689,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z6838 u64 64) u92 92) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z758,Z4311,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5142 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z5856,Z2472,Z2472⟩,⟨Z3443,(R Z7091 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R Z7466 u116 116),Z88⟩,⟨(R u117 Z1064 117),Z4638,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z5331,Z1963,Z1963⟩,⟨(R u117 Z2739 117),(R Z6334 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3884,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1195,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1195,Z1195⟩,⟨(R Z2131 u106 106),(R Z5494 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2926 57),Z6606,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4158,(R (R (R Z7848 u64 64) u116 116) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1410,(R (R Z5037 u15 15) u79 79),Z1410,Z1410⟩,⟨(R Z2294 u106 106),(R Z5725 u103 103),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z6883 u64 64) u116 116) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4354 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1763 u106 106),Z5177,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2502,Z6010,Z2502,Z2502⟩,⟨Z3503,(R (R Z7171 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,Z7496,(R u4 Z152 4)⟩,⟨Z1100,Z4672,Z1100,Z1100⟩,⟨Z1984,Z5390,Z1984,Z1984⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6402,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7724 u92 92),(R u4 Z345 4)⟩,⟨Z1235,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1235,Z1235⟩,⟨Z2207,Z5552,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z6674 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4194 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1484,Z5066,Z1484,Z1484⟩,⟨Z2345,Z5792,Z2345,Z2345⟩,⟨Z3331,Z6965,Z3331,Z3331⟩⟩,⟨⟨Z899,Z4480,Z899,Z899⟩,⟨Z1815,(R (R Z5211 u91 91) u103 103),Z1815,Z1815⟩,⟨(R Z2582 u58 58),(R Z6086 u46 46),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3566,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R (R Z7369 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z966,(R Z4536 u103 103),Z966,Z966⟩,⟨Z1871,(R Z5263 u103 103),Z1871,Z1871⟩,⟨Z2667,Z6210,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3826,(R (R (R Z7587 u64 64) u92 92) u128 128),(R u68 Z173 68)⟩,⟨Z1135,Z4726,Z1135,Z1135⟩,⟨Z2047,(R Z5424 u91 91),Z2047,Z2047⟩,⟨(R u53 Z2819 53),(R (R Z6494 u92 92) u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4100 u15 15) u79 79),(R (R Z7786 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1311 u58 58),(R (R Z4995 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2240,Z5673,Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z6787,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4282,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1588 96),Z5112,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2428,Z5829,Z2428,Z2428⟩,⟨Z3413,(R Z7042 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7439 u92 92),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4610,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),Z5298,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2722 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3868,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1169,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1169,Z1169⟩,⟨(R Z2081 u103 103),(R Z5477 u91 91),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2883 u64 64),(R (R Z6553 u46 46) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4126,(R (R Z7826 u64 64) u128 128),(R u78 Z472 78)⟩,⟨Z1349,(R (R Z5023 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2273,Z5694,Z2273,Z2273⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),Z6858,(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4326 u91 91) u103 103),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1706,Z5157,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),Z5958,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,(R Z7122 u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R (R Z7473 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z4651,Z1076,Z1076⟩,⟨Z1967,(R Z5352 u103 103),Z1967,Z1967⟩,⟨(R u117 Z2743 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3915 u91 91),(R (R Z7692 u92 92) u94 94),(R Z302 u15 15)⟩,⟨(R Z1208 u32 32),(R (R Z4943 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2151 42),(R Z5500 u91 91),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2930 121),Z6634,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4164,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),(R (R Z5042 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5731 u103 103),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3237 u61 61),Z6904,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4378 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5186,Z1771,Z1771⟩,⟨(R Z2506 u128 128),(R (R Z6026 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3530,(R (R Z7201 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,(R (R Z7511 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1105,Z4679,Z1105,Z1105⟩,⟨Z1990,Z5397,Z1990,Z1990⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6425,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4066 u15 15) u79 79),(R Z7735 u94 94),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,Z5560,Z2213,Z2213⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z6686 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z618,(R Z4212 u103 103),Z618,Z618⟩,⟨(R Z1496 u94 94),Z5070,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2378 78),Z5798,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3351,(R (R (R Z6991 u64 64) u92 92) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z908,Z4488,Z908,Z908⟩,⟨(R u4 Z1822 4),(R Z5219 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2608 u116 116),(R (R Z6100 u64 64) u128 128),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3581,(R Z7268 u46 46),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R (R (R Z7397 u64 64) u116 116) u128 128),(R u65 Z20 65)⟩,⟨Z970,(R Z4550 u103 103),Z970,Z970⟩,⟨(R u53 Z1887 53),Z5281,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2674,Z6222,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z180 1),Z3833,Z7599,(R u1 Z180 1)⟩,⟨Z1146,(R (R Z4907 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2056,(R Z5447 u91 91),Z2056,Z2056⟩,⟨(R u117 Z2833 117),(R Z6506 u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4106 u15 15) u79 79),(R (R Z7792 u46 46) u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z4999 u15 15) u79 79),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u42 Z2244 42),Z5679,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3060,(R (R Z6805 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z693 78),Z4290,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5130,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5838,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3420,(R Z7071 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R Z7445 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4622,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),Z5303,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2728 53),(R Z6306 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3876,(R (R (R Z7642 u64 64) u92 92) u128 128),(R Z250 u14 14)⟩,⟨Z1178,(R (R Z4928 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5482 u91 91),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R (R Z6566 u64 64) u94 94) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z509,Z4135,(R (R (R Z7832 u64 64) u116 116) u128 128),Z509⟩,⟨Z1361,(R (R Z5028 u15 15) u79 79),Z1361,Z1361⟩,⟨Z2278,Z5699,Z2278,Z2278⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z6868 u64 64) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4340 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u42 Z1726 42),Z5161,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2485,Z5974,Z2485,Z2485⟩,⟨Z3475,(R Z7131 u94 94),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1084,Z4657,Z1084,Z1084⟩,⟨Z1971,Z5359,Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R Z6362 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4052 u15 15) u79 79),(R (R Z7708 u46 46) u92 92),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1216 96),(R (R Z4947 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z5526,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2934 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4174,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1453,(R (R Z5047 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2322,(R Z5739 u103 103),Z2322,Z2322⟩,⟨(R Z3259 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z864,Z4393,Z864,Z864⟩,⟨Z1788,Z5196,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6046,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3538,(R (R Z7226 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u68 Z161 68)⟩,⟨Z1118,Z4684,Z1118,Z1118⟩,⟨Z2001,Z5403,Z2001,Z2001⟩,⟨(R u117 Z2783 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4077 u15 15) u79 79) u103 103),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z5569,Z2220,Z2220⟩,⟨(R u57 Z3002 57),(R (R (R Z6709 u64 64) u116 116) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4230,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1505,(R Z5077 u103 103),Z1505,Z1505⟩,⟨Z2401,Z5806,Z2401,Z2401⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩,⟨⟨Z915,Z4494,Z915,Z915⟩,⟨(R u4 Z1831 4),Z5227,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,(R Z6126 u92 92),Z2613,Z2613⟩,⟨Z3586,(R Z7279 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7412 u92 92),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4591,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5288,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,(R (R Z6232 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),Z3840,Z7607,(R u65 Z202 65)⟩,⟨Z1157,(R (R Z4913 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2071,(R (R Z5456 u91 91) u103 103),Z2071,Z2071⟩,⟨(R u117 Z2845 117),(R (R (R Z6529 u64 64) u92 92) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4111 u15 15) u79 79),(R Z7801 u116 116),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5005 u15 15) u79 79) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2249,Z5684,Z2249,Z2249⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4302,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5137,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2454,Z5844,Z2454,Z2454⟩,⟨Z3427,Z7077,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z7461,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z4630,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z5320 u91 91),Z1955,Z1955⟩,⟨(R u53 Z2735 53),Z6322,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3880,(R (R Z7672 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1182,(R (R Z4932 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5489 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z6597 u64 64) u128 128),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),Z4144,(R (R Z7841 u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1396,(R (R Z5032 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2290 u106 106),(R Z5717 u103 103),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z6878 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4346 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1750,Z5167,Z1750,Z1750⟩,⟨Z2493,(R Z5990 u94 94),Z2493,Z2493⟩,⟨Z3493,(R (R Z7157 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3759,(R (R Z7487 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1093,Z4664,Z1093,Z1093⟩,⟨Z1975,Z5382,Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R Z6386 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4058 u15 15) u79 79),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,(R Z5536 u103 103),Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z6666 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4186,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1470 u61 61),(R (R Z5053 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2334,(R Z5749 u103 103),Z2334,Z2334⟩,⟨Z3317,Z6940,Z3317,Z3317⟩⟩,⟨⟨Z888,Z4406,Z888,Z888⟩,⟨Z1799,Z5203,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6074,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R Z7243 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R (R Z7556 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1125,Z4696,Z1125,Z1125⟩,⟨Z2033,Z5408,Z2033,Z2033⟩,⟨(R Z2805 u126 126),Z6462,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4086 u15 15) u79 79),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R Z4973 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z5576,Z2225,Z2225⟩,⟨(R u57 Z3012 57),(R Z6727 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4244,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5087,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2406,Z5813,Z2406,Z2406⟩,⟨Z3376,(R Z7023 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z924,(R Z4520 u103 103),Z924,Z924⟩,⟨(R u4 Z1837 4),Z5251,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,(R Z6154 u46 46),Z2639,Z2639⟩,⟨Z3593,(R (R Z7291 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R (R Z7342 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z942,(R Z4528 u103 103),Z942,Z942⟩,⟨(R u68 Z1857 68),(R Z5259 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2662 u116 116),Z6182,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u68 Z170 68),Z3806,(R Z7576 u116 116),(R u68 Z170 68)⟩,⟨Z1130,Z4707,Z1130,Z1130⟩,⟨Z2044,(R Z5419 u91 91),Z2044,Z2044⟩,⟨(R u53 Z2810 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4096 u15 15) u79 79),(R (R Z7781 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1302,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1302,Z1302⟩,⟨Z2237,(R Z5658 u103 103),Z2237,Z2237⟩,⟨(R u121 Z3027 121),(R (R Z6763 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4266,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1571,(R Z5099 u91 91),Z1571,Z1571⟩,⟨Z2415,Z5823,Z2415,Z2415⟩,⟨Z3386,(R (R Z7035 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z7434 u92 92) u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z5294,Z1931,Z1931⟩,⟨Z2690,Z6270,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z213 65),Z3861,(R (R Z7622 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1163,(R (R Z4918 u15 15) u79 79),Z1163,Z1163⟩,⟨(R Z2078 u103 103),(R (R Z5463 u91 91) u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2880 u64 64),(R Z6546 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4120 u15 15) u79 79),(R Z7821 u116 116),Z440⟩,⟨Z1346,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1346,Z1346⟩,⟨Z2259,Z5690,Z2259,Z2259⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z6847 u64 64) u94 94) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4312,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R Z5143 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5859,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,(R (R Z7094 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1964,Z5333,Z1964,Z1964⟩,⟨(R u117 Z2740 117),(R Z6342 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,Z3885,(R (R Z7686 u64 64) u128 128),Z277⟩,⟨Z1198,(R (R Z4938 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u42 Z2138 42),(R Z5495 u91 91),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2927 57),(R Z6622 u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4160,(R (R (R Z7850 u46 46) u64 64) u128 128),Z546⟩,⟨(R Z1415 u32 32),(R (R Z5038 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,(R Z5726 u103 103),Z2295,Z2295⟩,⟨(R (R Z3233 u61 61) u64 64),Z6886,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z833,(R Z4358 u91 91),Z833,Z833⟩,⟨(R Z1764 u106 106),Z5179,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2503 u128 128),Z6018,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3505,(R (R (R Z7172 u64 64) u116 116) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R (R Z7500 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1101,Z4674,Z1101,Z1101⟩,⟨Z1985,Z5392,Z1985,Z1985⟩,⟨(R u53 Z2759 53),(R Z6406 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4063 u15 15) u79 79) u91 91),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2208,Z5555,Z2208,Z2208⟩,⟨(R u121 Z2974 121),Z6678,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4198,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z5067,Z1485,Z1485⟩,⟨Z2346,Z5795,Z2346,Z2346⟩,⟨Z3335,(R (R Z6970 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z901,Z4482,Z901,Z901⟩,⟨(R Z1816 u103 103),(R Z5213 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2585 u58 58),(R Z6094 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R (R Z7387 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z4538 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5264 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6214,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3827,(R Z7589 u94 94),(R u68 Z174 68)⟩,⟨Z1137,(R (R Z4904 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2052,(R Z5428 u91 91),Z2052,Z2052⟩,⟨(R u53 Z2820 53),(R Z6498 u92 92),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4102 u15 15) u79 79),(R Z7787 u46 46),(R u1 Z404 1)⟩,⟨(R Z1313 u58 58),(R (R Z4996 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2241,Z5674,Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z6790,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4285,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1594,Z5114,Z1594,Z1594⟩,⟨Z2430,Z5831,Z2430,Z2430⟩,⟨Z3415,(R (R Z7052 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R Z7441 u92 92),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4612,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1946 u46 46),Z5299,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2724 53),Z6294,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3873,(R (R Z7631 u64 64) u128 128),Z225⟩,⟨Z1175,(R (R Z4923 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2082,(R Z5478 u91 91),Z2082,Z2082⟩,⟨Z2895,(R (R Z6554 u46 46) u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z478 78),(R Z4130 u91 91),(R Z7827 u46 46),(R u78 Z478 78)⟩,⟨Z1351,(R (R Z5024 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2274,Z5695,Z2274,Z2274⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6861 u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4328 u91 91) u103 103),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1712,Z5158,Z1712,Z1712⟩,⟨Z2481,Z5962,Z2481,Z2481⟩,⟨Z3471,(R Z7123 u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R Z7475 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,Z4652,Z1077,Z1077⟩,⟨Z1968,Z5355,Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z6350,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3938,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R Z303 u15 15)⟩,⟨(R u96 Z1210 96),(R (R Z4944 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z5505 u91 91),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2931 121),Z6642,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4166,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R (R Z5043 u15 15) u79 79),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5734 u103 103),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3256,Z6910,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z849 65),Z4386,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z5189,Z1773,Z1773⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6028 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R Z7205 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R (R Z7512 u92 92) u94 94),(R u4 Z158 4)⟩,⟨Z1108,Z4680,Z1108,Z1108⟩,⟨Z1995,Z5398,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z6426,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4067 u15 15) u79 79),(R Z7736 u94 94),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2215,Z5565,Z2215,Z2215⟩,⟨Z2999,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z619,Z4222,Z619,Z619⟩,⟨(R Z1497 u94 94),(R Z5073 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2383 78),Z5801,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3352,(R (R Z6999 u94 94) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z911,Z4489,Z911,Z911⟩,⟨(R u4 Z1825 4),(R Z5221 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2609 u116 116),Z6110,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3582,(R (R Z7271 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7400 u92 92),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4551 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z5285,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2677,(R Z6226 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z181 1),Z3835,(R Z7601 u46 46),(R u1 Z181 1)⟩,⟨Z1151,(R (R Z4909 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2067,(R Z5448 u91 91),Z2067,Z2067⟩,⟨(R u117 Z2834 117),(R Z6510 u92 92),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4108 u15 15) u79 79),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5001 u15 15) u79 79),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u42 Z2245 42),Z5680,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3072,(R Z6808 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z696 78),Z4291,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5131,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5839,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3422,(R Z7072 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3712,(R Z7446 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z4624,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z5304,Z1951,Z1951⟩,⟨(R u53 Z2729 53),(R Z6309 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,Z3877,(R (R (R Z7651 u64 64) u94 94) u128 128),Z251⟩,⟨Z1179,(R (R Z4929 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5485 u91 91),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2908 u116 116),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z514 u15 15),Z4141,(R (R Z7836 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1363,(R (R Z5029 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2285,Z5701,Z2285,Z2285⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z6873 u64 64) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4341 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u42 Z1729 42),Z5164,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2487,Z5978,Z2487,Z2487⟩,⟨Z3485,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3754,(R (R Z7482 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1087,Z4658,Z1087,Z1087⟩,⟨Z1972,Z5362,Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z6374,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4054 u15 15) u79 79),(R (R (R Z7711 u64 64) u92 92) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),(R (R Z4948 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,(R Z5533 u103 103),Z2189,Z2189⟩,⟨(R u121 Z2935 121),Z6654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4176,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1455,(R (R Z5048 u15 15) u79 79),Z1455,Z1455⟩,⟨Z2323,(R Z5744 u103 103),Z2323,Z2323⟩,⟨(R Z3260 u128 128),Z6933,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z865,Z4394,Z865,Z865⟩,⟨Z1789,(R Z5197 u103 103),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6050,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3539,(R (R Z7237 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3794,(R Z7525 u94 94),(R u68 Z162 68)⟩,⟨Z1121,Z4690,Z1121,Z1121⟩,⟨Z2030,Z5404,Z2030,Z2030⟩,⟨(R u117 Z2785 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z4970 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z5571,Z2221,Z2221⟩,⟨(R u57 Z3003 57),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4234,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u62 Z1507 62),Z5079,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z5807,Z2402,Z2402⟩,⟨Z3359,(R (R Z7015 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z916,Z4498,Z916,Z916⟩,⟨(R u4 Z1833 4),(R Z5247 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,(R Z6130 u94 94),Z2623,Z2623⟩,⟨Z3587,(R (R Z7282 u64 64) u128 128),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7420,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4592,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5289,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2681,Z6234,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3854,(R Z7608 u46 46),(R u65 Z206 65)⟩,⟨Z1158,(R (R Z4914 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2072,(R (R Z5457 u91 91) u103 103),Z2072,Z2072⟩,⟨(R u117 Z2847 117),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4112 u15 15) u79 79),(R Z7806 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5006 u15 15) u79 79) u103 103),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u42 Z2253 42),Z5686,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3076 u58 58),(R Z6831 u92 92),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4303,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1659,(R Z5139 u103 103),Z1659,Z1659⟩,⟨Z2459,Z5846,Z2459,Z2459⟩,⟨Z3428,(R (R Z7081 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,Z7462,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z4632,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z5322 u91 91),Z1957,Z1957⟩,⟨(R (R u53 Z2736 53) u61 61),Z6326,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z264,Z3881,(R Z7674 u46 46),Z264⟩,⟨Z1185,(R (R Z4933 u15 15) u79 79),Z1185,Z1185⟩,⟨(R u121 Z2125 121),(R Z5490 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R (R Z6598 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4146 u103 103),(R (R (R Z7842 u64 64) u116 116) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1398,(R (R Z5033 u15 15) u79 79),Z1398,Z1398⟩,⟨(R Z2291 u106 106),(R Z5718 u103 103),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R Z6879 u46 46) u116 116),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z811,(R Z4348 u91 91),Z811,Z811⟩,⟨(R Z1760 u106 106),Z5171,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2495,Z5994,Z2495,Z2495⟩,⟨Z3495,(R (R Z7162 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3760,(R (R (R Z7488 u64 64) u116 116) u128 128),(R u4 Z148 4)⟩,⟨Z1096,Z4669,Z1096,Z1096⟩,⟨Z1976,Z5383,Z1976,Z1976⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6394 u116 116),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4059 u15 15) u79 79),(R (R Z7719 u46 46) u92 92),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,(R Z5539 u103 103),Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4188,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1471 u61 61),(R (R Z5055 u15 15) u79 79),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2336,Z5789,Z2336,Z2336⟩,⟨Z3319,(R (R Z6945 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z890,Z4410,Z890,Z890⟩,⟨Z1805,Z5204,Z1805,Z1805⟩,⟨Z2560,Z6077,Z2560,Z2560⟩,⟨Z3548,(R Z7245 u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,(R Z7557 u46 46),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),Z4698,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2035,Z5409,Z2035,Z2035⟩,⟨Z2806,Z6473,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4088 u15 15) u79 79),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z377 68)⟩,⟨Z1288,(R (R Z4974 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2228,Z5583,Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z644,Z4250,Z644,Z644⟩,⟨Z1553,(R Z5088 u91 91),Z1553,Z1553⟩,⟨Z2407,Z5817,Z2407,Z2407⟩,⟨Z3378,(R (R Z7026 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z4522 u103 103),Z926,Z926⟩,⟨(R u4 Z1838 4),Z5252,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,(R Z6162 u116 116),Z2658,Z2658⟩,⟨Z3594,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R (R (R Z7352 u64 64) u92 92) u128 128),(R u1 Z9 1)⟩,⟨Z956,(R Z4530 u103 103),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z5260 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2663 u116 116),(R Z6190 u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z171 68),Z3808,(R (R Z7577 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1132,Z4718,Z1132,Z1132⟩,⟨Z2045,(R (R Z5420 u91 91) u103 103),Z2045,Z2045⟩,⟨(R u53 Z2817 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4097 u15 15) u79 79),Z7782,(R u1 Z392 1)⟩,⟨Z1305,(R (R Z4993 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2238,(R Z5662 u103 103),Z2238,Z2238⟩,⟨(R u121 Z3028 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4267,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1581 96),(R Z5101 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,Z5824,Z2418,Z2418⟩,⟨Z3390,(R (R (R Z7036 u64 64) u116 116) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z7437 u92 92),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4606,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z5295,Z1937,Z1937⟩,⟨Z2692,Z6274,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z214 65),Z3862,(R Z7625 u116 116),(R u65 Z214 65)⟩,⟨Z1164,(R (R Z4920 u15 15) u79 79),Z1164,Z1164⟩,⟨(R Z2079 u103 103),(R Z5473 u91 91),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2881 u64 64),(R Z6549 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4122,(R (R Z7822 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1347,(R (R Z5021 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2261,Z5692,Z2261,Z2261⟩,⟨(R (R Z3102 u92 92) u116 116),(R (R Z6855 u64 64) u128 128),(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4314 u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5145 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5865,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,(R (R Z7106 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7468,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4647,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,Z5336,Z1965,Z1965⟩,⟨(R u117 Z2741 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3906,(R (R (R Z7687 u64 64) u116 116) u128 128),Z281⟩,⟨(R Z1203 u32 32),(R (R Z4940 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2140 42),(R Z5496 u91 91),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2928 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4161,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),(R u4 Z548 4)⟩,⟨Z1418,(R (R Z5039 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2308,(R Z5727 u103 103),Z2308,Z2308⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6899 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4366 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R Z2504 u128 128),(R Z6022 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3521,(R (R Z7187 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R Z7501 u92 92),(R u4 Z154 4)⟩,⟨Z1102,Z4676,Z1102,Z1102⟩,⟨Z1986,Z5393,Z1986,Z1986⟩,⟨(R u53 Z2760 53),Z6418,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5556,Z2210,Z2210⟩,⟨(R u121 Z2976 121),(R Z6682 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4206,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1487,Z5068,Z1487,Z1487⟩,⟨Z2347,Z5796,Z2347,Z2347⟩,⟨Z3337,(R (R Z6981 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z903,Z4485,Z903,Z903⟩,⟨(R Z1817 u103 103),(R Z5214 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2606,(R (R Z6097 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3574,(R Z7261 u46 46),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7391 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z4542 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),Z5277,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2671,(R Z6217 u46 46),Z2671,Z2671⟩⟩,⟨⟨Z175,Z3829,(R Z7592 u94 94),Z175⟩,⟨Z1141,(R (R Z4905 u15 15) u79 79),Z1141,Z1141⟩,⟨Z2053,(R Z5445 u91 91),Z2053,Z2053⟩,⟨(R u53 Z2821 53),(R Z6501 u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4103 u15 15) u79 79),(R Z7789 u116 116),(R u1 Z405 1)⟩,⟨Z1322,(R (R Z4997 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2242,Z5675,Z2242,Z2242⟩,⟨(R Z3050 u91 91),(R (R Z6792 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z689 78),Z4286,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5127 u103 103),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2433,Z5832,Z2433,Z2433⟩,⟨Z3417,(R (R Z7067 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R (R Z7442 u92 92) u116 116),(R u65 Z34 65)⟩,⟨Z1023,Z4619,Z1023,Z1023⟩,⟨(R Z1948 u46 46),Z5300,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2725 53),Z6298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3874,(R (R (R Z7632 u64 64) u116 116) u128 128),Z228⟩,⟨Z1176,(R (R Z4925 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2083,(R Z5480 u91 91),Z2083,Z2083⟩,⟨Z2901,(R (R Z6562 u94 94) u116 116),Z2901,Z2901⟩⟩,⟨⟨(R Z490 u106 106),(R Z4132 u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1355,(R (R Z5025 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2275,Z5697,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4334 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u42 Z1717 42),Z5159,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2482,Z5966,Z2482,Z2482⟩,⟨Z3472,(R (R Z7124 u46 46) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,Z7476,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,Z4654,Z1079,Z1079⟩,⟨Z1969,Z5356,Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z6354,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,(R (R Z4049 u15 15) u79 79),(R Z7699 u92 92),Z304⟩,⟨Z1212,(R (R Z4945 u15 15) u79 79),Z1212,Z1212⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z5507 u91 91),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2932 121),(R Z6646 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4170,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1448,(R (R Z5044 u15 15) u79 79),Z1448,Z1448⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5735 u103 103),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3257,Z6911,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z851 65),Z4387,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5191,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6034,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R (R Z7214 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R Z7516 u92 92),(R u68 Z159 68)⟩,⟨Z1114,Z4682,Z1114,Z1114⟩,⟨Z1998,Z5399,Z1998,Z1998⟩,⟨(R u117 Z2780 117),Z6430,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4068 u15 15) u79 79),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2216,Z5567,Z2216,Z2216⟩,⟨(R u57 Z3000 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4226,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1498 u94 94),Z5074,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2389 78),Z5802,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3353,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z913,Z4490,Z913,Z913⟩,⟨(R u4 Z1827 4),Z5223,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2610 u116 116),Z6114,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3583,Z7273,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7401 u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4552 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5286,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,(R (R Z6229 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R (R Z7604 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1155,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1155,Z1155⟩,⟨Z2068,(R Z5449 u91 91),Z2068,Z2068⟩,⟨(R u117 Z2836 117),(R Z6514 u92 92),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4109 u15 15) u79 79),(R (R (R Z7796 u64 64) u116 116) u128 128),(R u65 Z422 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5003 u15 15) u79 79) u103 103),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2247,Z5681,Z2247,Z2247⟩,⟨(R (R Z3073 u58 58) u64 64),Z6813,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4294,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5132,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5842,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3424,Z7075,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R Z7447 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1044,Z4626,Z1044,Z1044⟩,⟨Z1952,Z5309,Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R Z6310 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3878,(R (R Z7659 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1180,(R (R Z4930 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u57 Z2095 57),(R Z5487 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2909 u128 128),Z6581,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4142,(R Z7837 u46 46),(R Z515 u15 15)⟩,⟨Z1365,(R (R Z5030 u15 15) u79 79),Z1365,Z1365⟩,⟨Z2287,Z5702,Z2287,Z2287⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z6876 u116 116),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4342 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1735,Z5165,Z1735,Z1735⟩,⟨Z2489,Z5982,Z2489,Z2489⟩,⟨Z3489,(R (R Z7144 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,(R Z7483 u46 46),(R u4 Z145 4)⟩,⟨Z1088,Z4660,Z1088,Z1088⟩,⟨Z1973,(R Z5365 u103 103),Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z6378,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4056 u15 15) u79 79),(R Z7713 u92 92),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1219 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2191,(R Z5534 u103 103),Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R Z6658 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4178,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1461,(R (R Z5050 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2325,(R Z5746 u103 103),Z2325,Z2325⟩,⟨(R Z3261 u128 128),(R Z6935 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z882,Z4398,Z882,Z882⟩,⟨Z1790,Z5200,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6054,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R Z7241 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3795,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),Z4692,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2031,Z5405,Z2031,Z2031⟩,⟨(R u117 Z2786 117),(R Z6450 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4080 u15 15) u79 79) u103 103),(R (R Z7759 u46 46) u94 94),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z4971 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z5572,Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z6716,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4238,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u62 Z1509 62),Z5080,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2403,Z5808,Z2403,Z2403⟩,⟨Z3373,(R Z7018 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z917,Z4502,Z917,Z917⟩,⟨(R u4 Z1834 4),Z5249,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6146,Z2634,Z2634⟩,⟨Z3589,(R (R Z7286 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7421 u116 116),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4599,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5291,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2683,Z6242,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z207 65),Z3858,Z7613,(R u65 Z207 65)⟩,⟨Z1160,(R (R Z4915 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2073,(R (R Z5458 u91 91) u103 103),Z2073,Z2073⟩,⟨Z2859,(R Z6533 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4117 u15 15) u79 79),(R (R Z7807 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1342,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1342,Z1342⟩,⟨(R u42 Z2254 42),Z5687,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6834 u92 92),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4304,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5140 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z5847,Z2461,Z2461⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,Z7463,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z4634,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,(R Z5326 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z6330,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3882,(R (R Z7677 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1186,(R (R Z4934 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u121 Z2126 121),(R Z5491 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),(R (R Z6600 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4148 u103 103),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1403,(R (R Z5035 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2292 u106 106),(R Z5719 u103 103),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3211,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R Z4350 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z5173,Z1761,Z1761⟩,⟨Z2498,Z6002,Z2498,Z2498⟩,⟨Z3498,(R (R Z7166 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3762,(R Z7491 u94 94),(R u4 Z149 4)⟩,⟨Z1097,Z4670,Z1097,Z1097⟩,⟨Z1981,Z5386,Z1981,Z1981⟩,⟨(R u53 Z2756 53),(R (R Z6397 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4060 u15 15) u79 79),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,(R Z5541 u103 103),Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u61 61),Z5057,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2342,Z5790,Z2342,Z2342⟩,⟨Z3321,(R Z6957 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z895,Z4418,Z895,Z895⟩,⟨(R Z1813 u103 103),Z5207,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2576,Z6078,Z2576,Z2576⟩,⟨Z3550,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R (R Z7560 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z4700,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,Z5411,Z2038,Z2038⟩,⟨(R u53 Z2807 53),Z6474,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4090 u15 15) u79 79),(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),(R u68 Z378 68)⟩,⟨Z1291,(R (R Z4975 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2233,(R Z5655 u103 103),Z2233,Z2233⟩,⟨(R u57 Z3014 57),Z6740,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z645,(R Z4254 u91 91),Z645,Z645⟩,⟨Z1564,(R Z5094 u91 91),Z1564,Z1564⟩,⟨Z2409,Z5819,Z2409,Z2409⟩,⟨Z3382,(R (R Z7030 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z935,(R Z4524 u103 103),Z935,Z935⟩,⟨(R u68 Z1848 68),Z5254,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R (R Z6166 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3596,(R (R Z7306 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34196 ok34196)
