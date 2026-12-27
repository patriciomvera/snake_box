import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s38237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 792716004097916950) (lf 90117)) (node (lf 6641602578041397330052) (lf 126450682920965) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 1135001672419475500) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 104465416609840) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1138699) (lf 3539301) (lf 8560172043696106668064) (lf 1138699)) (node (lf 97318390292645) (lf 1144040758115811430) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 9298194936729743179822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 7305631306099873546252) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 117653515763717) (lf 972881984928546864) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1144016568389681180) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307415701) (lf 9298194943326812946490) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 7969669057857863204878) (lf 2007253) (lf 2007253))) (node (node (lf 1532043) (lf 1144008871808172037) (lf 108864402604102) (lf 1532043)) (node (lf 1414197357163462698) (lf 7600896314765679738910) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1810645) (lf 8855473100950141190230) (lf 1810645) (lf 1810645)) (node (lf 3482023) (lf 8117288049742616723476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3375425) (lf 7674728322658879438870) (lf 1204363)) (node (lf 1035923583082487942) (lf 1035941170838618117) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 9298122878036193493036) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1540195) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3408241) (lf 846773497975144484) (lf 42334217805837)) (node (lf 1433647) (lf 954849988058529820) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 1144013269854945332) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 855780695619272716) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840614172431630340) (lf 139646903238684) (lf 120958090969136) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 963886874261880860) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1026938369496236108) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023655) (lf 7674584203072756809742) (lf 2023655) (lf 2023655))) (node (node (lf 1288081172622204950) (lf 1144009971790233646) (lf 118760409858116) (lf 1288081172622204950)) (node (lf 1135011022429913260) (lf 7822347315643144585246) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14765719712) (lf 792710506875322380) (lf 14765719712) (lf 14765719712)) (node (lf 3211535) (lf 7305739396888977145876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3490125) (lf 846766900636844064) (lf 122887)) (node (lf 15637749927) (lf 1080980466318344197) (lf 15637749927) (lf 15637749927)) (node (lf 5167996939) (lf 7600896323561772761134) (lf 5167996939) (lf 5167996939)) (node (lf 1958115) (lf 5460875833932270125068) (lf 1958115) (lf 1958115))) (node (node (lf 113811198713999) (lf 3416479) (lf 7969876235535350530084) (lf 113811198713999)) (node (lf 105015240155279) (lf 1080958476085461020) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933395) (lf 9372080995515052818484) (lf 5704933395) (lf 5704933395)) (node (lf 1085497268139327664) (lf 103363489021964) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7895918115861830975622) (lf 1035914784640122910) (lf 8117540271112959230008) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 1135033558256893980) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 8486457150283939741774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135255501242552) (lf 104463134867470) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 2214846489) (lf 102259682131973) (lf 120960238452816) (lf 2214846489)) (node (lf 175925618933792) (lf 9371909846634584522782) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598382910851810972958756) (lf 124804502634516) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490077) (lf 1044939577087557652) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1106053) (lf 3490135) (lf 7305739403486046912544) (lf 1106053)) (node (lf 12550774955) (lf 1135024762902249558) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 7822347324439237607470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 81373255860236) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 94566925828124) (lf 12617826342) (lf 3288604689)) (node (lf 3288719377) (lf 927840484519739420) (lf 3288719377) (lf 3288719377)) (node (lf 51133264076821) (lf 7896161328929044070458) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 118756651761676) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 927836090164428844) (lf 108864268386374) (lf 10805780631)) (node (lf 1396180759429300246) (lf 7600842271570151194654) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 14564368585) (lf 9372026966613175435342) (lf 14564368585) (lf 14564368585)) (node (lf 1139544861982818492) (lf 846759203250028564) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12013854883) (lf 1135009369000722437) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 810742496027377708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 15235022880) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326245) (lf 6051252714582900473878) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 104466222333974) (lf 286731)) (node (lf 8412526040113757855876) (lf 131950455947340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 8412643133699505373228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 1044959919931719728) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9597722763) (lf 3457383) (lf 936836689732173856) (lf 9597722763)) (node (lf 97318390243469) (lf 1135039056553410672) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 9372080992216517935150) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 6493992581253686394892) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237139) (lf 125351036682245) (lf 7674728336952530599984) (lf 1237139)) (node (lf 1080961228892078224) (lf 125351037075484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002018649834406084) (lf 9372080998813587701818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549813) (lf 6125039686479826386958) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521677) (lf 837765197128482862) (lf 14497071192) (lf 51129505521677)) (node (lf 12685107371) (lf 8486340030305348829214) (lf 12685107371) (lf 12685107371)) (node (lf 69825364418639) (lf 9372026971011221946454) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 7674584206371291693076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3522881) (lf 891795195900248086) (lf 1597587)) (node (lf 3288670247) (lf 1135020364117164037) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 9298185928430976794668) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1556579) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3506545) (lf 96768029491236) (lf 81000834017453136398098436)) (node (lf 25841409253391) (lf 1080950779503951900) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226540187664) (lf 9298086853637220974644) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192074449) (lf 8117360102938608271372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 810731505810817156) (lf 810734803271188510) (lf 103366441812024) (lf 810731505810817156)) (node (lf 11363716797751741530148) (lf 1135023662652096540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151126) (lf 1144031961552699468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 855780695753490446) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829783) (lf 927840488210939956) (lf 127556503011396) (lf 10805829783)) (node (lf 140200551866527) (lf 8855364983772758523934) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 124807321583628) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3178833) (lf 6494001599448057430048) (lf 1171591)) (node (lf 12416589993) (lf 1135023663256404052) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 8486340039101441851438) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 7674485122781442850828) (lf 1859755) (lf 1859755))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 8117459195324550135844) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 837765192095219740) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 1026922976333365306) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 990896381022142476) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 1134993975837704197) (lf 127555697705016) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 1144052852273938460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 8412679181188222074958) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 882783598598979598) (lf 1007675) (lf 1007675))) (node (node (lf 10625473221738958618640) (lf 927843786745823290) (lf 120960775323736) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 8855473070163815612446) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1022413882503069718) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440927) (lf 107762072190996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1646727) (lf 3277145) (lf 104466222415904) (lf 1646727)) (node (lf 12550758563) (lf 1035953267547095140) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 855766401967898636) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715087) (lf 98964972404764) (lf 891803991993270310) (lf 10805715087)) (node (lf 7583703085) (lf 1035926877187244060) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 9298113878533520130106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 127552744914956) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 963864887183458348) (lf 118759873036376) (lf 12416393365)) (node (lf 3825639465) (lf 8855220868584682405918) (lf 3825639465) (lf 3825639465)) (node (lf 1777865) (lf 9371909876321398472788) (lf 1777865) (lf 1777865)) (node (lf 1720444884832141406) (lf 8117243013746342936596) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 55528894341157) (lf 1144016568389681157) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 7600896322462261133356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 936838889090973732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 855771900197208086) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 103364160110614) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 139646903238732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 124807187726392) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171595) (lf 3211625) (lf 990879885260718112) (lf 1171595)) (node (lf 103915460010125) (lf 1144052852743716988) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 8486340042399976734772) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 7674584201973245181964) (lf 17114718439) (lf 17114718439))) (node (node (lf 1728659) (lf 126452763508764) (lf 7674737344151785357360) (lf 1728659)) (node (lf 483379) (lf 139646433067036) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 1135020364117164108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 855771899660337166) (lf 2023543) (lf 2023543))) (node (node (lf 1279072873855819788) (lf 963865986695086126) (lf 1556574) (lf 1279072873855819788)) (node (lf 855787295844221098) (lf 927828389892030494) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1576312102153994270) (lf 9371981942711529554020) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3293449) (lf 6789149498030877360148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3260741) (lf 114359276273686) (lf 106501)) (node (lf 3825541157) (lf 1144027563976278094) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 9298239971626505338924) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 124807858077766) (lf 811051) (lf 811051))) (node (node (lf 94567664820356) (lf 3473779) (lf 104466222448676) (lf 94567664820356)) (node (lf 11142328842871013425166) (lf 810742494416699420) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027448465) (lf 8855401024664405458996) (lf 14027448465) (lf 14027448465)) (node (lf 132507057856689) (lf 7674674273965792755724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087250813060) (lf 86870478913566) (lf 7674728341350577111096) (lf 954862087250813060)) (node (lf 11363716797751741415444) (lf 1080981565829988380) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441748119) (lf 1080990361923141708) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443580633) (lf 792711606051405838) (lf 16443580633) (lf 16443580633))) (node (node (lf 105014166282391) (lf 1035926877187244037) (lf 8117540278809540624454) (lf 105014166282391)) (node (lf 139650796044446) (lf 8412670147600688250910) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892579) (lf 936826794463068174) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 972880883537870868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139269) (lf 3342673) (lf 8560036935707285307424) (lf 139269)) (node (lf 3154485291) (lf 1035945568885194757) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688525) (lf 927837185985052718) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194661) (lf 5903624713299868942348) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 3441023) (lf 11006623780) (lf 1187857)) (node (lf 8781505959783715651726) (lf 963865983540641820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728707) (lf 1144016568389828666) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 8117450174931155845132) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 1144001175697211422) (lf 12752224350) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 9371909873022863589454) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1711436586065756252) (lf 972855591146553358) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1335331) (lf 1035930175722176517) (lf 127558113624156) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9372026940224896368670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 1022435872735952918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 936830092662407188) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3318163) (lf 12617777184) (lf 1646725)) (node (lf 26941055131685) (lf 1135032459349426276) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523106831) (lf 9298113871936450363438) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399366828) (lf 675616916227932172) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11879456909) (lf 5100503045) (lf 120957419880486) (lf 11879456909)) (node (lf 97318524526761) (lf 102259682131996) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 8855401027962940342330) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 1026915282100977708) (lf 1540190) (lf 14564139161)) (node (lf 12416622761) (lf 7600869293167915466782) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 9298194957620464107604) (lf 1810635) (lf 1810635)) (node (lf 140204243271870) (lf 6493974571253223391252) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88255274414894044227608580) (lf 113254932774917) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 8855274919476792344620) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 124807321796646) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 7969714098252183502870) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 990896381693231126) (lf 1138823)) (node (lf 127005338427555) (lf 963883575726948357) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 9371900847131911159852) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 120958896332892) (lf 16175145161) (lf 16175145161))) (node (node (lf 1663115) (lf 3391851) (lf 127554087092256) (lf 1663115)) (node (lf 8707655931444491223180) (lf 810734797835190300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 954862082686812212) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6789149493632830849036) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 131950455947292) (lf 8117504237917893689392) (lf 46732801155093)) (node (lf 12148170915) (lf 1035941170838618140) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1035944469373550668) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8117288046444081840142) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165847) (lf 1080959577006932014) (lf 8560181070686570725444) (lf 52229017165847)) (node (lf 139100905971885) (lf 1035914782559535134) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832771233) (lf 9298240003512342544486) (lf 14832771233) (lf 14832771233)) (node (lf 3260685) (lf 7305703368091958116372) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3375437) (lf 120956346138646) (lf 1155205)) (node (lf 7046897705) (lf 1026937269984591877) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 8855247898978539700270) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 124809066037336) (lf 1958125) (lf 1958125))) (node (node (lf 81605370651179753903570950) (lf 3187075) (lf 990896382632755236) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 954857684640038940) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360086160) (lf 8855473082258443518004) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587504) (lf 882808890453426188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517438318590189256710) (lf 963857187447488519) (lf 107764488110136) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 1080989262411497500) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1144046255204073548) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306680024) (lf 103363623239694) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12819095695) (lf 1135006070465789957) (lf 13288325190) (lf 12819095695)) (node (lf 175925618933792) (lf 9371900839435329765406) (lf 175925618933792) (lf 175925618933792)) (node (lf 64328477483045) (lf 124807187431444) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326231) (lf 882809990501924884) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3490133) (lf 7674638256163890004000) (lf 598033)) (node (lf 3959808043) (lf 1080981567239487574) (lf 3959808043) (lf 3959808043)) (node (lf 59928820162573) (lf 1035923578652557358) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501029) (lf 7305577262904345001996) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 95666437472263) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 26941189365801) (lf 1135002771930857500) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 8486430117691059191866) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 8117459182130410602508) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 837764097616855084) (lf 107764756758596) (lf 5972959257)) (node (lf 3825524759) (lf 9371720695450234617886) (lf 3825524759) (lf 3825524759)) (node (lf 14564384969) (lf 8855473096552094679118) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 9530228750) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 1080966172666970117) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 7895990184446622285868) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1022413883174158368) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560280123490093989908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384601) (lf 3391845) (lf 1044939577892864032) (lf 1384601)) (node (lf 11068532859376786292772) (lf 1080990363332509798) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232104501263) (lf 9371909855430677545006) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 6789122472035066576908) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 113258623778844) (lf 882808892869345328) (lf 14027202705)) (node (lf 132503030849681) (lf 1026922976333217820) (lf 132503030849681) (lf 132503030849681)) (node (lf 117112149942421) (lf 8855464078357723643962) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564533) (lf 855766402102116366) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550660235) (lf 1080958477495304236) (lf 990899682912469060) (lf 12550660235)) (node (lf 1414197357163462698) (lf 8855247890182446678046) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 68725718556749) (lf 9372081013107238862932) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 117653516156935) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 954857684640301100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1022435873809694758) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 87970996813846) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 96767089967126) (lf 155653)) (node (lf 8412490009117514285188) (lf 126452763508812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 1144008871808434220) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 124807321878576) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 3359079) (lf 107762877497376) (lf 1006739467)) (node (lf 103915728511147) (lf 1144040758250029158) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 9371981913024715604014) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 7674566187574735667212) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220755) (lf 117656670355484) (lf 990896383438061616) (lf 1220755)) (node (lf 8855234388183685070992) (lf 113254932774940) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134704738771093) (lf 9371981919621785370682) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007221) (lf 675618015739559950) (lf 2007221) (lf 2007221))) (node (node (lf 102265185779850) (lf 1144008872278605868) (lf 13289111622) (lf 102265185779850)) (node (lf 105016045559987) (lf 7822257243650597011486) (lf 105016045559987) (lf 105016045559987)) (node (lf 2072797) (lf 9298194958719975735382) (lf 2072797) (lf 2072797)) (node (lf 3514795) (lf 720657310548230164) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3408193) (lf 8117450180428713984022) (lf 1335435)) (node (lf 1035923583015338118) (lf 1080977167783411717) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 9371909854331165917228) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 1859772) (lf 1007725) (lf 1007725))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 855780697229885476) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 963857187447488540) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 7822347327737772490804) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 7231916387398939181068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980840616371656237060) (lf 139647037456412) (lf 11811930160) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 1026937269984591900) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1035945568885194828) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 7674593210272011567118) (lf 2023639) (lf 2023639))) (node (node (lf 1288081172622204942) (lf 1144009971924451374) (lf 990899676470018116) (lf 1288081172622204942)) (node (lf 138551150149804) (lf 7896134291938117009438) (lf 138551150149804) (lf 138551150149804)) (node (lf 14765654176) (lf 792710508485935116) (lf 14765654176) (lf 14765654176)) (node (lf 3244303) (lf 7674674278363839266836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3440975) (lf 7674584212968361459744) (lf 188423)) (node (lf 11879653541) (lf 1080980467727859796) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 7822257252446690033710) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 5903597691702104670220) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 3441021) (lf 8117450188125295378468) (lf 113811198697611)) (node (lf 131404458762415) (lf 1135001672419213340) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 927843783054819386) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 12617613324) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 1035914784774340638) (lf 8560280143281303289912) (lf 963853893275631750)) (node (lf 134702591025317) (lf 1144040757645852700) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270018969750) (lf 8855392031758801862734) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 134155989614776) (lf 12751847438) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 2214846481) (lf 102263507484730) (lf 13959413840) (lf 2214846481)) (node (lf 1597507) (lf 8855464062964560855070) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 15234924564) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522845) (lf 12751896596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187975) (lf 3178841) (lf 828750298675085344) (lf 1187975)) (node (lf 11611234443) (lf 1144031962022789206) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 7896134300734210031662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 5903633720499123699724) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 94567060045852) (lf 882809991709884454) (lf 5436088337)) (node (lf 7583703087) (lf 954862082686615580) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610181) (lf 8412670162993851039802) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023635) (lf 990868890144440332) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 954857684640038917) (lf 13289095238) (lf 12416393367)) (node (lf 1396180759026647062) (lf 7822203200455068467230) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1777877) (lf 9372081009808703979598) (lf 1777877) (lf 1777877)) (node (lf 2089087) (lf 855766402504769556) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1135009369605242938) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 8412526040109193527340) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 1022408385884373028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 6125039690877872898070) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 891816090379272214) (lf 548875)) (node (lf 1368103) (lf 138546787221509) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8855364991469339918380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 11811971120) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 3506535) (lf 8560226086891635212320) (lf 1155211)) (node (lf 130304007577765) (lf 1144046255673950320) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 837768491838160948) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 6789140486433576091660) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 125353251864604) (lf 8117450194722365145136) (lf 12013723795)) (node (lf 1466419) (lf 126450682920988) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 954876376337989708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 6493974567954688507918) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237020685) (lf 95666437718062) (lf 1044956072580546652) (lf 51129237020685)) (node (lf 12819325107) (lf 8855274911780210950174) (lf 12819325107) (lf 12819325107)) (node (lf 52232641437727) (lf 9372081014206750490710) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211529) (lf 8117306064141126238228) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3547567) (lf 108861718052886) (lf 1597603)) (node (lf 3825541159) (lf 1135020364721520718) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 9371972904725949218860) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1859774) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 3359091) (lf 7231952429390097743908) (lf 774698310208405636)) (node (lf 11142049619144025096206) (lf 1134993975837704220) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12396716465226405969936) (lf 8412670159695316156468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074417) (lf 96766418878476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954846693886673028) (lf 86866519113733) (lf 12617973816) (lf 954846693886673028)) (node (lf 11363716797751741530132) (lf 1144030862041055260) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511405016791359471638) (lf 1080989262411497548) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577798361) (lf 7231916388498450808846) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805829775) (lf 954862085975212084) (lf 936857580453101638) (lf 10805829775)) (node (lf 140200551768223) (lf 9298086841542593069086) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 124803965763596) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 101165002326036) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3211601) (lf 6789149504627947126816) (lf 1237127)) (node (lf 15637815465) (lf 1144030862511161428) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 8855274920576303972398) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 8117206980551277395980) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 108862657576996) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 95662612267036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 1035930175722324026) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 104463000649740) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 1134993976442454046) (lf 107764891746372) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 6420241643651337650206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 8486466157483194499150) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 891790797853736974) (lf 2072701) (lf 2072701))) (node (node (lf 10805829785) (lf 954865384510095418) (lf 14496284760) (lf 10805829785)) (node (lf 14161584323) (lf 9298194927933650157598) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 124807187447830) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490079) (lf 8117459186528457113620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187973) (lf 3342681) (lf 972880884343177248) (lf 1187973)) (node (lf 12550758539) (lf 1080989262411497477) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784587) (lf 7896161322331974303790) (lf 52232238784587) (lf 52232238784587)) (node (lf 16980484325) (lf 7231799293808627335180) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 98965106622492) (lf 108862791794726) (lf 11879456911)) (node (lf 7583703081) (lf 1080962874132037660) (lf 7583703081) (lf 7583703081)) (node (lf 102762089264516544363790356) (lf 9371900854828492554298) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1728691) (lf 5534689832924518449166) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 963864884028997639) (lf 14497054808) (lf 14563877013)) (node (lf 466985) (lf 9297942726354516951070) (lf 466985) (lf 466985)) (node (lf 1777817) (lf 8855464092651374805076) (lf 1777817) (lf 1777817)) (node (lf 1720444884832075870) (lf 675621314274443284) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 88253503491431971867082756) (lf 1144016568860000314) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 15235055652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 7231844335302459260950) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 12617695254) (lf 1204357)) (node (lf 96218610196643) (lf 139647037456460) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 8412670155297269645356) (lf 4899528773) (lf 4899528773)) (node (lf 16175145189) (lf 124807321944120) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3309929) (lf 120957017227296) (lf 11476787339)) (node (lf 130304812884109) (lf 1144052852877934716) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071971074416656526) (lf 8855274923874838855732) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 7969732107153134878732) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 126452897726492) (lf 891809489551409200) (lf 1220629)) (node (lf 417827) (lf 954876376337989660) (lf 417827) (lf 417827)) (node (lf 9003002018649834291348) (lf 1144027563506122828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 7231844330904412749838) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279072873654419468) (lf 1026916381478387758) (lf 15570813032) (lf 1279072873654419468)) (node (lf 103916399665325) (lf 954849988058906654) (lf 103916399665325) (lf 103916399665325)) (node (lf 1576329145188204574) (lf 9298240002412830916708) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3326217) (lf 91269397528596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3342661) (lf 8117540252421261557782) (lf 172037)) (node (lf 7046766629) (lf 1144027564110495822) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9372026947921477763116) (lf 15638012101) (lf 15638012101)) (node (lf 1007659) (lf 15235334214) (lf 1007659) (lf 1007659))) (node (node (lf 1171471) (lf 3539315) (lf 103365099634724) (lf 1171471)) (node (lf 11142328842320922066958) (lf 837764092583575580) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178595473) (lf 9298122882434240004148) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 8117396131735627300876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 927828389891653637) (lf 7969876246530466807864) (lf 1237015)) (node (lf 103916265447603) (lf 1135024762163740700) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 1135033558256894028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580601) (lf 96766553096206) (lf 16443580601) (lf 16443580601))) (node (node (lf 105014166282383) (lf 1035926879268028468) (lf 972886377472131142) (lf 105014166282383)) (node (lf 1144019321196232862) (lf 8486457123895660675102) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859779) (lf 15234875406) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 990895282047385620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3375445) (lf 91270202834976) (lf 204805)) (node (lf 3020251171) (lf 1035945570965700694) (lf 3020251171) (lf 3020251171)) (node (lf 51132727140421) (lf 954858784151928878) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 6051198665889813790732) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 3473791) (lf 8560081975002093977638) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1026916379263352860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728659) (lf 7822347331036307374138) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 882782499087351820) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1144001175831429150) (lf 127556101046376) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 8412490003615593103390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549287205720621080) (lf 8855464089352839921742) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1711436586065690716) (lf 118756785979406) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2617548835) (lf 1035930177802911802) (lf 15570108510) (lf 2617548835)) (node (lf 1613893) (lf 9372080983420424912926) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 82470016630806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 114359142055956) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3342687) (lf 936853186835775520) (lf 1253521)) (node (lf 26941055082509) (lf 1144039658604183652) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 9371900848231422787630) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 8926101532) (lf 11140841510) (lf 14026940557)) (node (lf 97318524526737) (lf 927843783054671900) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400518164) (lf 9298122885732774887482) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 666610816484802574) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822190145161576596) (lf 1035922479140667397) (lf 15570796648) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 7822230222052832739358) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 9371981933915436531796) (lf 1728715) (lf 1728715)) (node (lf 17114775742) (lf 6789122476433113088020) (lf 17114775742) (lf 17114775742))) (node (node (lf 95119098552483) (lf 116553870311429) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834058006599) (lf 9297996777246626889772) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 1022424878693253158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359023) (lf 8117288050842128351254) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 104463671738390) (lf 1204359)) (node (lf 783718705347707014) (lf 963883579015348302) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 8412679162496524402732) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 124809335242844) (lf 16175145129) (lf 16175145129))) (node (node (lf 1155085) (lf 3457387) (lf 6789149506826970382372) (lf 1155085)) (node (lf 8707709976289488486540) (lf 837756396002066460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 963869282075770932) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040714415) (lf 7674593209172499939340) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801187861) (lf 138547391594524) (lf 936845485825196080) (lf 46732801187861)) (node (lf 12148170899) (lf 1080977167783411740) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1080980466318344268) (lf 48934106488855) (lf 48934106488855)) (node (lf 974951) (lf 720654012013346830) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 1135002771930857477) (lf 936856480941473860) (lf 52229017165839)) (node (lf 103916332548268) (lf 1080950779504328734) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564335777) (lf 9372026979807314968678) (lf 14564335777) (lf 14564335777)) (node (lf 3293453) (lf 7674638249566820237332) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3391821) (lf 10067099670) (lf 1220741)) (node (lf 11342766245) (lf 1026937272199315540) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 9297969756748374245422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 15235481688) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723245044590043142) (lf 3219847) (lf 104464611262500) (lf 81605370723245044590043142)) (node (lf 105015240155303) (lf 963864884028997660) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 9298194940028278063156) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 891816089708183564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 963857190736281630) (lf 108863999754296) (lf 118207768879251)) (node (lf 103915996995733) (lf 1135032458745249820) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068102) (lf 1144052852273938508) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 135256306679992) (lf 12617629710) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 855771900802154638) (lf 1135006071070359604) (lf 972891875030270032) (lf 855771900802154638)) (node (lf 21475295280) (lf 8412679154799943008286) (lf 21475295280) (lf 21475295280)) (node (lf 57731139018789) (lf 124807321649172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522841) (lf 936853186030469140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 598041) (lf 3408215) (lf 8117360113933724549152) (lf 598041)) (node (lf 3959775243) (lf 1080981567373705302) (lf 3959775243) (lf 3959775243)) (node (lf 51132458639373) (lf 1080959575597350958) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 138547525812229) (lf 101166210285606) (lf 2214731789)) (node (lf 3288719405) (lf 1144009971319816220) (lf 3288719405) (lf 3288719405)) (node (lf 51132995624981) (lf 8855364999165921312826) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007267) (lf 891789698342109196) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 94563100622853) (lf 13154877508) (lf 5973155865)) (node (lf 3422871575) (lf 6641611579735509680158) (lf 3422871575) (lf 3422871575)) (node (lf 1777879) (lf 9298194954321929224270) (lf 1777879) (lf 1777879)) (node (lf 139104597410012) (lf 127552879132686) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 11476967587) (lf 1080966174076698682) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8412499018511429255212) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 124807187529760) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 120956211920916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3424613) (lf 12751994912) (lf 1646745)) (node (lf 11068532859376786292748) (lf 1135033558256893957) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465414) (lf 9298185929530488422446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 846764700271378444) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 113258757996572) (lf 103365904941104) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 1035930175722176540) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510599237829) (lf 9298185936127558189114) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852433461) (lf 7231799294908138962958) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302667) (lf 1135001672419213317) (lf 107764890976324) (lf 1302667)) (node (lf 172631513325618) (lf 9297969747952281223198) (lf 172631513325618) (lf 172631513325618)) (node (lf 51132995575837) (lf 8855464093750886432854) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293443) (lf 7305631310497920057364) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 117656804573260) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 963864884029259820) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243913) (lf 15235072038) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211569) (lf 7305658333195195957270) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 846777895082197014) (lf 548869)) (node (lf 8412526037914533249156) (lf 131948912148485) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 7822347323339725979692) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960348811304) (lf 936845486160740400) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885787659) (lf 3408231) (lf 8117459193125526880288) (lf 2885787659)) (node (lf 103915460059301) (lf 1135039055815114757) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 9298239972726016966702) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 720652912501719052) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 117653515763719) (lf 12752126000) (lf 12013707411)) (node (lf 1080961229026328720) (lf 116553870311452) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 9298239979323086733370) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 82472901722126) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888187405) (lf 1144008872412823596) (lf 114361960742992) (lf 18143888187405)) (node (lf 12819341499) (lf 7896044219945569435678) (lf 12819341499) (lf 12819341499)) (node (lf 16980353237) (lf 9371981935014948159574) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 87970862596116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3440961) (lf 107762206408726) (lf 1597579)) (node (lf 1384489) (lf 1080977169192976462) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 8486529189186280128556) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 1540219) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 7231916400593078714404) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 1026907583170199580) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396576851988690042896) (lf 7896134304032744914996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111225344864161882050265136) (lf 7305703363693911605260) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117110136283283) (lf 774706006252159006) (lf 127555160834096) (lf 117110136283283)) (node (lf 31339638464533) (lf 1035944469373550620) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907479) (lf 1080981565829988428) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783975) (lf 747675609777618958) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960966121102950414) (lf 837768495663366196) (lf 120959433146436) (lf 10551960966121102950414)) (node (lf 105015911243935) (lf 8412643126002923978782) (lf 105015911243935) (lf 105015911243935)) (node (lf 14497218720) (lf 1022418279878557708) (lf 14497218720) (lf 14497218720)) (node (lf 3260687) (lf 7969822183543728963604) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3457359) (lf 738678306127511584) (lf 319495)) (node (lf 12416524453) (lf 1080980467862077524) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 7896044228741662457902) (lf 1695947) (lf 1695947)) (node (lf 1958059) (lf 6493893502061884063756) (lf 1958059) (lf 1958059))) (node (node (lf 113811198828687) (lf 3473789) (lf 107763145932836) (lf 113811198828687)) (node (lf 131403519221903) (lf 1144008871808172060) (lf 131403519221903) (lf 131403519221903)) (node (lf 1745107) (lf 954865381221695546) (lf 1745107) (lf 1745107)) (node (lf 958563) (lf 882809989965053964) (lf 958563) (lf 958563))) (node (node (lf 963857191877664902) (lf 1080950780913909790) (lf 120958627840056) (lf 963857191877664902)) (node (lf 134702591025301) (lf 1135039055815114780) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 9298113889528636407886) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 7305793436785970806798) (lf 1024123) (lf 1024123))) (node (node (lf 2214830105) (lf 102259682131975) (lf 127557308317776) (lf 2214830105)) (node (lf 4765294659) (lf 9298185920734395400222) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1022405086409916438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359007) (lf 7674728321559367811092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253511) (lf 3211609) (lf 8560118000500578123808) (lf 1253511)) (node (lf 11745452195) (lf 1144031962157006934) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 8486430111093989425198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177957) (lf 6051207673089068548108) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 95666437472284) (lf 12752044070) (lf 5436219409)) (node (lf 3288703017) (lf 963869282075574300) (lf 3288703017) (lf 3288703017)) (node (lf 48933972254741) (lf 8486457139288823463994) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 120955675049996) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 954857687928700972) (lf 990906279848018000) (lf 14563877015)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 8855401042256591503444) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529118) (lf 7674521155976508391444) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 1135009369000722439) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 9371756731943835041836) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 1022418281489170468) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 6789122477532624715798) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 972880883672088598) (lf 548883)) (node (lf 6912548903) (lf 138547391594572) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093574) (lf 9298086849239174463532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145191) (lf 15235153968) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3539303) (lf 114359947362336) (lf 11476770955)) (node (lf 103915728511117) (lf 1144046255808168048) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416656582) (lf 7600896326860307644468) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 846766899294666764) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 125353386082332) (lf 882802290296651824) (lf 14161207443)) (node (lf 434227) (lf 131948912148508) (lf 434227) (lf 434227)) (node (lf 9003002018649834406036) (lf 963883575726948428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 6789122473134578204686) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279039888305586188) (lf 927837189676056622) (lf 14765506652) (lf 1279039888305586188)) (node (lf 12819325099) (lf 9297996769550045495326) (lf 12819325099) (lf 12819325099)) (node (lf 69825364418591) (lf 8855473108646722584676) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227913) (lf 90169885884436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8117504223624242528278) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1135020364855738446) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 9298194935630231552044) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 15235317828) (lf 909355) (lf 909355))) (node (node (lf 79174300680324) (lf 3391859) (lf 7305739405685070168100) (lf 79174300680324)) (node (lf 11142328842871013457958) (lf 1144001175226662940) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14027448521) (lf 8855392017465150701620) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 7231952416195958210572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230218758660702340) (lf 86870344695838) (lf 1044939579503476792) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 1026938369496236060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215052822) (lf 1135032458745249868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577798329) (lf 7305703364793423233038) (lf 16577798329) (lf 16577798329))) (node (node (lf 12819112095) (lf 963869285229969460) (lf 8560226107782356140102) (lf 12819112095)) (node (lf 105015844126878) (lf 9371873817837565493278) (lf 105015844126878) (lf 105015844126878)) (node (lf 811043) (lf 15234859020) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 104466222317588) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3244369) (lf 855775199403229216) (lf 1368199)) (node (lf 15637881001) (lf 1144030862645379156) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 9297996778346138517550) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986468854513834) (lf 639588119208902668) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7600842271574581174406) (lf 3383707) (lf 114360215797796) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 927837185984806940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1080966172667117626) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1044939576550686732) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 1134993975837704199) (lf 114361961513040) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 774706002426953758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 8855401038958056620110) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347548) (lf 108861181181966) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829777) (lf 963872583764852794) (lf 127557845188696) (lf 10805829777)) (node (lf 13624729795) (lf 9371981904228622581790) (lf 13624729795) (lf 13624729795)) (node (lf 134705543946405) (lf 124807321665558) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 891794096388620308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253509) (lf 3162463) (lf 990895282852692000) (lf 1253509)) (node (lf 6862972516324592599178) (lf 1080989263820882020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139599) (lf 8486457132691753697326) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676909) (lf 7674521151578461880332) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 102263507337244) (lf 936839988267057190) (lf 14026940559)) (node (lf 7583703057) (lf 1135006070465789980) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 8412679170193105797178) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 5903624714399380570126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458905) (lf 1026915279751708677) (lf 14765490268) (lf 12416458905)) (node (lf 466969) (lf 9371729702649489375262) (lf 466969) (lf 466969)) (node (lf 14832787659) (lf 9371972926716181774420) (lf 14832787659) (lf 14832787659)) (node (lf 14093884496544902529118) (lf 82473304375316) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681159) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 8412553061706957799468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 1022413883576811558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 7305631311597431685142) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 882809990636142614) (lf 1335429)) (node (lf 127004935774371) (lf 954876376337989637) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416071) (lf 8855392013067104190508) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 15235219512) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3342697) (lf 1044923081460269088) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 774706000279355420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416623758) (lf 9297996781644673400884) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 90169349013516) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 131948911755269) (lf 108863462883376) (lf 46731190509587)) (node (lf 417811) (lf 963883575726948380) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 963886874261880908) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7674566188674247294990) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 1035923578652311557) (lf 7674737355146901635140) (lf 1302559)) (node (lf 139100906021045) (lf 963857187447865374) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832836817) (lf 9372026978707803340900) (lf 14832836817) (lf 14832836817)) (node (lf 3195149) (lf 846773496901402644) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3162439) (lf 972859989193064470) (lf 303109)) (node (lf 3825606697) (lf 963886877416013908) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 9372080991117006307372) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443))) (node (node (lf 43433863667727) (lf 3252619) (lf 12617809956) (lf 43433863667727)) (node (lf 97318524510375) (lf 94563100622876) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 9371909858729212428340) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 101164465455116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563219) (lf 927828393717252126) (lf 8117450199120411656248) (lf 2080563219)) (node (lf 101716973740197) (lf 1144031961552699420) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1144040757645852748) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443449529) (lf 7674674275065304383502) (lf 16443449529) (lf 16443449529))) (node (node (lf 10671546511) (lf 1080962874132037637) (lf 990900775981645894) (lf 10671546511)) (node (lf 139650795946142) (lf 8855392005370522796062) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859747) (lf 675621314609987604) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 103364025892884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335877) (lf 3391829) (lf 846773497706709024) (lf 335877)) (node (lf 3959791659) (lf 1035945571099918422) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 963865983540887598) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 846758103201513484) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 3506559) (lf 96768163708966) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 1035923578652311580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 7896134307331279798330) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 107761535320076) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 783720902088310828) (lf 1556668) (lf 5972893717)) (node (lf 3825623079) (lf 8855211861385427648542) (lf 3825623079) (lf 3825623079)) (node (lf 14564384981) (lf 9298185947122674466894) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347548) (lf 990869989656068110) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2885984291) (lf 1035930175722176519) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 783720898263105580) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003056068993060733092) (lf 124804636852246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 118757188632596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3514795) (lf 990896382364319776) (lf 1384593)) (node (lf 59926403915789) (lf 1144039658738401380) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534087) (lf 8855401021365870575662) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584211047) (lf 6125039685380314759180) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 9060319260) (lf 101166881374256) (lf 11879587985)) (node (lf 132503030849709) (lf 954865381221548060) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 9371909862027747311674) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566517) (lf 81373390077966) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550660243) (lf 1035922481221517356) (lf 891820491110137924) (lf 12550660243)) (node (lf 101716906541208) (lf 7896017198347805163550) (lf 101716906541208) (lf 101716906541208)) (node (lf 14765670602) (lf 9298239993616737894484) (lf 14765670602) (lf 14765670602)) (node (lf 17114710206) (lf 846764700808249364) (lf 17114710206) (lf 17114710206))) (node (node (lf 99517413499043) (lf 116557158711372) (lf 99517413499043) (lf 99517413499043)) (node (lf 47834057990211) (lf 9371783753541599313964) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 720658410059857942) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1044939577221775382) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1026933971449659397) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 8486466138791496826924) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 15235252318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42333143932939) (lf 3285391) (lf 855775199671664676) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 86866519113756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 1080962874132234292) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 138547525812252) (lf 114361021104176) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 1135020364117164060) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 1135023662652096588) (lf 52232641470535) (lf 52232641470535)) (node (lf 974935) (lf 8560009904213916385294) (lf 974935) (lf 974935))) (node (node (lf 52228882882575) (lf 1135002772535476270) (lf 8560226106682844512324) (lf 52228882882575)) (node (lf 138551150198964) (lf 1134993975838081054) (lf 138551150198964) (lf 138551150198964)) (node (lf 14765719760) (lf 9372081023002843512934) (lf 14765719760) (lf 14765719760)) (node (lf 3326221) (lf 96766955749396) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3440973) (lf 127553416003606) (lf 1351813)) (node (lf 11879653543) (lf 1035944469373550597) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9371756733043346669614) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 1859678) (lf 1941707) (lf 1941707))) (node (node (lf 96217938927759) (lf 3375485) (lf 12752027684) (lf 96217938927759)) (node (lf 97318524477583) (lf 1026915279751708700) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 9298239976024551850036) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 972880883000999948) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118208171548823) (lf 1026907585385365534) (lf 8117504242315940200504) (lf 118208171548823)) (node (lf 103916265447589) (lf 1144039658134208540) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 7896161339924160348238) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 135256306548920) (lf 882809990099271694) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1318945) (lf 1144013270325116980) (lf 118761215164496) (lf 1318945)) (node (lf 21475295264) (lf 8855401012569777553438) (lf 21475295264) (lf 21475295264)) (node (lf 107598678076773038304280644) (lf 1022424877485293588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 990896381559013396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598057) (lf 3424599) (lf 96767761055776) (lf 598057)) (node (lf 11745468587) (lf 1135024762163740677) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1135002771931103278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 8117234002149041668108) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 86870344319004) (lf 104466222465062) (lf 3288473613)) (node (lf 62125695688749) (lf 837768490630152220) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 9298086856935755857978) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 936825694615896076) (lf 2007251) (lf 2007251))) (node (node (lf 84628054252200188107210772) (lf 94566926090284) (lf 972886383780364358) (lf 84628054252200188107210772)) (node (lf 1396180759429398566) (lf 6862972508620426952734) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 14564384921) (lf 9371981930616901648462) (lf 14564384921) (lf 14564384921)) (node (lf 139104597409980) (lf 5903633724897170210836) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12013838499) (lf 1080966172666970119) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 9297942734051098345516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 124807321747488) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 9932881940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646761) (lf 3457381) (lf 7674728328156437577760) (lf 1646761)) (node (lf 11068532857727317475340) (lf 1135033558861054054) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364581849158054887438) (lf 9371972905825460846638) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 855771899526119436) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 116553869918213) (lf 12617908272) (lf 1543675923)) (node (lf 132503030833297) (lf 1080966172666970140) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 9371972912422530613306) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072821) (lf 7305586271203111387150) (lf 2072821) (lf 2072821))) (node (node (lf 1532063) (lf 1135001673023848492) (lf 13154893892) (lf 1532063)) (node (lf 172631513325610) (lf 9371756724247253647390) (lf 172631513325610) (lf 172631513325610)) (node (lf 68725718556701) (lf 9298185951520720978006) (lf 68725718556701) (lf 68725718556701)) (node (lf 3416479) (lf 7674566191972782178324) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 125351037075461) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 1026915279751970860) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 1022418282294476848) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 747680007824130070) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 101165136543766) (lf 155659)) (node (lf 8412526040113556504708) (lf 131950321729612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 7896134299634698403884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960214593576) (lf 936845487771353136) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5033271307) (lf 3424615) (lf 891800693458386976) (lf 5033271307)) (node (lf 103915728511141) (lf 1135039056419192944) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 9372026949020989390894) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 87970325725196) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 117656804573212) (lf 7305793455477668479024) (lf 14161191059)) (node (lf 1080961229026295952) (lf 117653516156956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 134704470204565) (lf 9372026955618059157562) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 6051252710184853962766) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521685) (lf 810743599364210734) (lf 13960200272) (lf 51129505521685)) (node (lf 12685107379) (lf 8412553054010376405022) (lf 12685107379) (lf 12685107379)) (node (lf 16980353237) (lf 9298239994716249522262) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 6789140490831622602772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3473729) (lf 8117459187627968741398) (lf 1335443)) (node (lf 2751782949) (lf 1080977169327194190) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 8855464070661142249516) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 127558584090728) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 7674638258362913259556) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 1035914782559158300) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 8855364995867386429492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 7674638245168773726220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 783713205641134110) (lf 104466222612536) (lf 117110136316053)) (node (lf 64324987297813) (lf 1080980466318344220) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1135024762163740748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 91268994875406) (lf 17114783959) (lf 17114783959))) (node (node (lf 1288081172555022350) (lf 98964972601396) (lf 13154107460) (lf 1288081172555022350)) (node (lf 140200551866543) (lf 8486430102297896402974) (lf 140200551866543) (lf 140200551866543)) (node (lf 120960776274080) (lf 124807187365900) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178773) (lf 8117396136133673811988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3490127) (lf 90170691190816) (lf 581639)) (node (lf 15637749925) (lf 1135023662652096517) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 8412553062806469427246) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 855762003921321996) (lf 1859787) (lf 1859787))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 7674737337554715590692) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 810743593928343580) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916739) (lf 963872580610654266) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 936853185493598220) (lf 958547) (lf 958547))) (node (node (lf 963857191810515078) (lf 1080950781048127518) (lf 12348801080) (lf 963857191810515078)) (node (lf 103915996881045) (lf 1144046255204073500) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 9371900865823608832078) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 7674728318260832927758) (lf 1040507) (lf 1040507))) (node (node (lf 2214830097) (lf 927843783054671877) (lf 990910671586295896) (lf 2214830097)) (node (lf 13356277955) (lf 9371972897029367824414) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1022408384944848918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408159) (lf 8117450179329202356244) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3227993) (lf 101165807632416) (lf 1384583)) (node (lf 12550791339) (lf 1035953265466703877) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 8855364992568851546158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980517101) (lf 846759202713157644) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 95666571690012) (lf 107763280150566) (lf 9731956877)) (node (lf 3288702993) (lf 1026919677798285340) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 8855392020763685584954) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 9396011020) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 963864884028997637) (lf 13960183888) (lf 10805780629)) (node (lf 466997) (lf 8412499010814847860766) (lf 466997) (lf 466997)) (node (lf 14564368537) (lf 9298122900026426048596) (lf 14564368537) (lf 14564368537)) (node (lf 1720444884832141422) (lf 7969669061156398088212) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894275619) (lf 1135009369739460666) (lf 55528894275619) (lf 55528894275619)) (node (lf 954873085387358340) (lf 837764093791649836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805324288199) (lf 124807187562532) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375405) (lf 846764700942467094) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 990895282181603350) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 138547525812300) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 9371873825534146887724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 11812167728) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3178857) (lf 972865486751203360) (lf 13624254603)) (node (lf 130304812916909) (lf 1144052852273938437) (lf 130304812916909) (lf 130304812916909)) (node (lf 936862535504150670) (lf 7822257255745224917044) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194287) (lf 7305649320498383061004) (lf 16175194287) (lf 16175194287))) (node (node (lf 1466515) (lf 126450682527749) (lf 107763951239216) (lf 1466515)) (node (lf 3959857203) (lf 138546787221532) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1080977167783411788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 846764700405596174) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279072873855819796) (lf 954858787440328750) (lf 127556100358238) (lf 1279072873855819796)) (node (lf 12550824107) (lf 9371783745845017919518) (lf 12550824107) (lf 12550824107)) (node (lf 69825364353055) (lf 9298194966416557129828) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260681) (lf 6494001592850987663380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3227973) (lf 936831192174034966) (lf 1089541)) (node (lf 3288670245) (lf 1144027563506122757) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 9371981911925203976236) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1022435875957178438) (lf 811083) (lf 811083))) (node (node (lf 94567463469188) (lf 3424627) (lf 101166076067876) (lf 94567463469188)) (node (lf 11142328842871013457934) (lf 783720896249823260) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16174948559) (lf 9371900851529957670964) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856721) (lf 7305739392490930634764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954862087049461892) (lf 86866519113735) (lf 12752191544) (lf 954862087049461892)) (node (lf 11363716796102272647188) (lf 1035945568885194780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038389123694614) (lf 1144039658134208588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577667257) (lf 7674638246268285353998) (lf 16577667257) (lf 16577667257))) (node (node (lf 88521357582479) (lf 1026919680013271092) (lf 114362497499206) (lf 88521357582479)) (node (lf 139650796044462) (lf 7896161313535881281566) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 124807321600014) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 882808890990297108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3260753) (lf 7305658338692754096160) (lf 1630343)) (node (lf 1400875) (lf 1026938369496236037) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9371783754641110941742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 120957285662756) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 954858784151683100) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1135009369000869946) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 12751831052) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 1134993976576671774) (lf 120959031279708) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 7822194193255813709854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 9298122896727891165262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756268) (lf 114358739402766) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88521290481808) (lf 1026922978548154426) (lf 14764720220) (lf 88521290481808)) (node (lf 14161600707) (lf 9298239963929923944478) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1022425977131155478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 108861583835156) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3277151) (lf 103364831199264) (lf 1384581)) (node (lf 1417261) (lf 1135032458745249797) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 8855392014166615818286) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 8117243009348296425484) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715085) (lf 102263641554972) (lf 114360350015526) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 1144013269854748700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974708232082422267924) (lf 8486466146488078221370) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 7674512145478718750734) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1026915281966759980) (lf 127555966140510) (lf 14563942553)) (node (lf 3825639465) (lf 810734799445983262) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 8855473099850629562452) (lf 1810643) (lf 1810643)) (node (lf 17114775790) (lf 6051252713483388846100) (lf 17114775790) (lf 17114775790))) (node (node (lf 88255274414891845003001860) (lf 1144016568994218042) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404100) (lf 8486340038001930223660) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266394310) (lf 124807187578918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 7674566193072293806102) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 891817189890899990) (lf 1597573)) (node (lf 127005338443943) (lf 954876379626373198) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 9298113870836938735660) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 15235268796) (lf 15638241481) (lf 15638241481))) (node (node (lf 1400971) (lf 3359083) (lf 10738188320) (lf 1400971)) (node (lf 8707709976289488486564) (lf 783713199668314140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 9371783757939645825076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 6494001588452941152268) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 131950321729564) (lf 7969930285327948841008) (lf 46731190542357)) (node (lf 12550840499) (lf 1026933971449659420) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1026937269984591948) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040503) (lf 7969714093854136991758) (lf 1040503) (lf 1040503))) (node (node (lf 18144022421519) (lf 1035923580733145134) (lf 891820484667686980) (lf 18144022421519)) (node (lf 139100906021037) (lf 1026907583170576414) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832836769) (lf 9372081021903331885156) (lf 14832836769) (lf 14832836769)) (node (lf 3244301) (lf 855780696156143636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3260743) (lf 118757322850326) (lf 565253)) (node (lf 7046832169) (lf 963886877550231636) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 810743595539005486) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 15235416144) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 936853187104210980) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 927836086473162780) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948497) (lf 9371972909123995729972) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 104466222252044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838725143) (lf 954849991481524254) (lf 8560172056890246201400) (lf 5838725143)) (node (lf 101716973740181) (lf 1035953265466703900) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1135039055815114828) (lf 118211661586583) (lf 118211661586583)) (node (lf 15638143161) (lf 101164599672846) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819095703) (lf 1080962875541815348) (lf 120959567364166) (lf 12819095703)) (node (lf 3825606689) (lf 9298113863140357341214) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 1022408384810631188) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 12617678868) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598021) (lf 3424597) (lf 855780696961450016) (lf 598021)) (node (lf 3020251147) (lf 1080981565829988357) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140365) (lf 1026916379263598638) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194605) (lf 855765302456254476) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 3539327) (lf 7231952430489609371686) (lf 3288473615)) (node (lf 1450033) (lf 1080959575597105180) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 8412643141396086767674) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 7674737324360576057356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 810742499852582956) (lf 990899682778251332) (lf 3825475609)) (node (lf 3825623063) (lf 9297933719155262193694) (lf 3825623063) (lf 3825623063)) (node (lf 14564384981) (lf 9371972923417646891086) (lf 14564384981) (lf 14564384981)) (node (lf 1711436585663037532) (lf 120955809267726) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3422855203) (lf 1035930177937129530) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 7822203208151649861676) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 1022408385615937568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 990873288190951444) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646737) (lf 3375461) (lf 104464342827040) (lf 1646737)) (node (lf 11068262641749675245580) (lf 1080990361923141637) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 43435743043599) (lf 9298122879135705120814) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 113254932381701) (lf 104466222546992) (lf 14027071633)) (node (lf 132503030849705) (lf 963872580610506780) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307530389) (lf 8486529196882861523002) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852564565) (lf 846759202847375374) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302675) (lf 1080958476085460997) (lf 972885284402954308) (lf 1302675)) (node (lf 1531963) (lf 8412526032412612132894) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 9372026969911710318676) (lf 1810525) (lf 1810525)) (node (lf 140204243271870) (lf 855771900062990356) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 125905692565667) (lf 117653516156933) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 927836086473424940) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 936839988602601510) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 8560009908611962896406) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 12751912982) (lf 1597575)) (node (lf 1035920284480454790) (lf 1026933973664432206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 8855401020266358947884) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 127558584074344) (lf 909421) (lf 909421))) (node (node (lf 42333143965709) (lf 3375473) (lf 91270471270436) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 927828389891653660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523155985) (lf 1135006070465986612) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 846773496364531724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980732527781374738436) (lf 139646432673797) (lf 118759067680816) (lf 83418980732527781374738436)) (node (lf 837768498751226002) (lf 1144027563506122780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641470487) (lf 1144030862041055308) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089207) (lf 87970459942926) (lf 2089207) (lf 2089207))) (node (node (lf 1288047087694561294) (lf 1135002772669693998) (lf 114362363281476) (lf 1288047087694561294)) (node (lf 138551150198956) (lf 1144001175227039774) (lf 138551150198956) (lf 138551150198956)) (node (lf 120960776274080) (lf 9372081028500401651824) (lf 120960776274080) (lf 120960776274080)) (node (lf 3162383) (lf 7231952420594004721684) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3457357) (lf 6125057710773940551712) (lf 1613957)) (node (lf 12416524455) (lf 1035944471454072916) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 837765193303277614) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 15571116136) (lf 1941675) (lf 1941675))) (node (node (lf 113810124972175) (lf 3391869) (lf 7674728330355460833316) (lf 113810124972175)) (node (lf 131403519221927) (lf 1035922479140667420) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933443) (lf 9372026952319524274228) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367650955440) (lf 990895281510514700) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 711652314142883974) (lf 1035914782559158277) (lf 114361557975096) (lf 711652314142883974)) (node (lf 103916265447573) (lf 1080990361923141660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068054) (lf 8412670173988967317582) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1108019664322756792) (lf 990896381156360206) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 2214846493) (lf 1144013270459334708) (lf 990906273539784784) (lf 2214846493)) (node (lf 21475229728) (lf 9298122870339612098590) (lf 21475229728) (lf 21475229728)) (node (lf 107598678076773038304280612) (lf 1022435872601735188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391773) (lf 104463537520660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 846777895753285664) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1135024762768031830) (lf 11611234467) (lf 11611234467)) (node (lf 100344237589254090412032012) (lf 1144009971320061998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 666609716973174796) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 86870478536732) (lf 990895283255345190) (lf 5435957261)) (node (lf 3288719401) (lf 98961147199516) (lf 3288719401) (lf 3288719401)) (node (lf 51133264076869) (lf 9371873833230728282170) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 114358605185036) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 927836086473162757) (lf 990900782289879110) (lf 10268893333)) (node (lf 1396180759429398550) (lf 783713201681711134) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 14564384921) (lf 9298239990318203011150) (lf 14564384921) (lf 14564384921)) (node (lf 139104597278908) (lf 6789077440436839301140) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 11476983971) (lf 1080966174210916410) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 9371729710346070769708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 124805307940896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 127553281785876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7379454317793767374980) (lf 3506533) (lf 8117450185926272122912) (lf 7379454317793767374980)) (node (lf 11068532859376786243596) (lf 1144040757645852677) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465358) (lf 8855473078959908634670) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 7231844329804901122060) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570224147) (lf 116557158711324) (lf 882809992380973104) (lf 5570224147)) (node (lf 797232803100295312) (lf 1135009369000722460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771141) (lf 8855473085556978401338) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007269) (lf 7674521152677973508110) (lf 2007269) (lf 2007269))) (node (node (lf 1532051) (lf 1135001673158066220) (lf 936857586895552582) (lf 1532051)) (node (lf 1414197357163462698) (lf 837756397210255390) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 68725718491165) (lf 9371972927815693402198) (lf 68725718491165) (lf 68725718491165)) (node (lf 3449251) (lf 7969714097152671875092) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 125353251864652) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 1080958476085723180) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 103365904982064) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375413) (lf 846773497035620374) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p38237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa9aec16d26b922b646088ad0dad4dee9bd811f10ca1ea645d87a8a6f710742a9537981fa04e29bbc165027d4dd62058496a6e715ac9b8c4b700fd4dbe1af936d91a24dae45b880ca6d31be49b3c8b7115e1b5a400c8c11001219e45a88668f3f22e43cf5365a66220629b1c7190a4e4a142ee536190961e5645d8794a6bf05bc9aec0f500fd4d6e21a8738a6b303dc03f535780be07b49aac7db0f154d4e8fa880a8f1f154c02f878f10d14d3e9a7878ca6a3219c9a7c8b510994d3619083748fbb22d43ee4a7594e629d403f534ba3c20eea9a4c17100fd4d1e2ad853ea68b0bd434782d0a68705340ad85288a2708bc0f5450b8a161b7428953418dc615d299fc3cf078e142299ec6610ea54b0634c92c0a6331c7498c533b8a5e4ce645b885ca66f05c412480f900fd4cd6415881ca667203c998c8a711114a0631b928110314cbe16d82aea65b10142f7532b9196204c994c7470ece1b3c1bc5327a42a22f293fc74924fd4c961fb8e32a6471d7436f8390a6434ab4326531f8cae4a5a943c5ab250d4c76389867d0ec94c6e07580c8a63304dc1b1531787ee177298ac5f90d454c4e05083db08c94c464668820a61f0b6c1df530d886601fa985c78f00bd4bae2aa92ea8f0f1e1c3f353098cee1d92983c68f0d794c1644d8636a6071a2c3b752d18cd2111496853018dba15d297fc13720754bf6393876ea5f71d1438a8768a5f3134401652f7898a15d23bec77d117d4bd624e86a6a5e71bc4978c787117a1d3a977c2670c994bb60628492a59f4b3c42e52eb898614fa974c267074e1a641c886e50eed1dae341876aa5cf1a2c3ba52e5917e230441152e38d1a4972970c7170ed14b7e0848146a5bb1c1c28652db898e132401652d987521dda182c0bf05fd0c06182807506014b5e32f874c8a8719a41d1421384260b5229ec5430dc614f296ac68525a71d1c38b8766a5a31a3432652cf916e2342966c447088600b23a6c7470e9a4b2e3c092c6a593101439485f5092e123416480ed018d4b1e3a387130cfa1d9a962c5ab0bc14b0e32f87578de61d5a960c3a70ee14afe120823b0ba14af62d885b50439225e3c388970c6d4aee3aa92b98c6e22f44668896a56f210443a87eea56b02640bf844900594ace1cb866f052d4ac617486a2a55f4a2446852ad8b6616d401652ab8e2a16243b252a9918a20fe453883ea54f195c24e843f0142118a952c6a3254722fc46088a0a5430db41b0814b07814a7e8ef889ea53b1fcc466889ea53719dc94cc7470ecd4a5e17486a6a52b41ec949cfc3030a3b3a948c26705a14a3e2d7866d24b91e0693b88ca88ef16ac40a88190efa1e043fa888511360acc2f084770c6d4a0e3a3825125054a362ef928b8fee4a2645b88869133226431b528787ee1782942c889114e217a941c2db0eda49d41565281914e226a93fc31106f149f625e8526a3af13148eb47658e8e1d9293dc5770ae949e62c387070eb549de46688bc8ff3229c3fc52758ff2229c469527384361a5410f5271809a086c34a923e8f1f22743c745e5878e102215fc04d0bca0afc10e4353807a08ec0ec820486930d2436f8352820f1ea445d87d0820b041c08286eca4df0c5c1c8526d80761c043818130a4d710a424384b8a4d31b94375853aa4cf01cc03581030a0204aa932c03b02d201fa931c5e9085a49422f5c5b10bd61932930c1d90405497e381834ca11716bc2d983e8a10308f411d8296a0fb41f4840841b211541f6211841f20f94976130864ca49b097492640018016000427383dca4b708a411b9050a4a301349285259809a08fc03f5257820604a292ac3ad0d320ec2929c10302d204a2928c21f0056102a927c16d039d493634a82cea497013c216807ea133426434f908ca4930a3418452478b621c943765245867a0dd2921c3850305490607781ce815700e405547db91761f6a91dc04d247548fe11d804d03b2087a91ec2bb247148ee10f801500fd48e6026823d044120d645c88348f8f205446087c6a46f07a43bf52358cd61c143ae52338e8e1c5c3b65231886e01fa917c6f30e8e1c5425e922da44e1d54915c8bd24531e1c40988ab06f218c436b52278c42189c912c6d706f2488e45788b7102d48862c085630b41487e262858123f91dfe2bd83db0dee02842d485c310f61dfc90ec7eb107a47c431a8464a4371a6c24b521982ee05ec01652178892102290ac8cd10250e063a383110e2e0e048fb8766a42710fc231521187fe00b28a6d14b1d6e11548a6520f873e45528f8c66323e10df63a3868504b21dac8fb837ca3db16a437c865d23d948361b383bca4170c5c1a852098b5e173a903c63f0ec148163a3825506f920a646b83bf0f0b1e14414520388621ce20d0c137034148063a9862706f147fe26591fd888a15d28fdc6f50cc21d3a8fcc74723f147ce3a391f30f0e22f48f588150efa233c8fcc7690ed61b0c30f874ea3d70dec36491eaa3ef233c8fac8c1102947ce3a3881311960dec3678768a3e3028413e51ef861e0de28f6c1e90b85455e1ed9156a3d70df4313874ea3d31e7c45c8848a3cf1d1c34282510ece18dc4678899918222628f2c3c7084e1bfc38083eaa3c70b6c34283bb0ece478641091df919a232a3c1c78311a947760508190a3b7132c2ba51d9879a103a8ebc5850ae9475603980790611) (ReplayFast.packedGroup 6 0x4eb27c7c06100de005410d806b007600e401e89a1137a2a043818317041e0d441c982ff1306248416d8e971f1e061482450db88ea00fc9c78061002a01bc10d932b274a3ad675a81bd21b5478634684af0929436e37a90db0e8a1a1438b83670ece47841de4eb580da0c84037837500c201bc00a821b0dea3ad486dc9932756265a75ac03b00720d9c8338fab1d6a436c0c293a2a75719642f053a580c201bc00a821b265600fc9c7939721af01b4190806f06ea018400a821b134229cc446ca81061a0d9c2d486810e36083c86b835d0bee20442ef882b11194e8e1078910a6f7096493f47518e8a1d428f7c25923dd4cae306872122710a0e141864ca5e349dc10582d705594b2e34684af0d7949de30686890d7143663a79079a4ee4caa766cecd22a53f068c985bb22f9211645388449d9b16ec8a54dbf9f823b340c29078915f4bc4409481591921e141dd45e18e8a4b2c3a744d789ca4dea23ac4750c821b9c37486db0bc2183453e85f7007e4e3c538806d00d600ec01e806f00e220549cf897d24761c6c6dd89bb069e1cdc2878a4909ae278c86c891b274a1dc226bc6f70cba16a43a493a10622204c40b88cd116e21dc45785bd0dae137426b8dbea1b31b84373806d002601849d783a51236252c09f81bf1b8a14fc09b8a5e9b7707a49d54da983d243623b8c03b007236ec6d481851bb911d601f938f14e220549cf868f08ea1784306806d00d600f403780710ee24ecc4dd8703274648ec9d2839f21614ece4be85f727551dc640a939f12fa1a3c23a85e10c1a29f401f938f14e201b4035803b007a01bc03881e913761c0c91d93a3274a278c9d0881d1056235c9d9834f0dca1dc29d9c97d13c64e8440988cd104206f401c8365077209cc1cf8eb6a74b01ac01d803d04ce0c5c16a834f0356493a9d1c815273e11d401d803d275e4ecc40a939f12fa1c0c23a93af13c64e8440b88b7115e204c466887706221d242f0860d14fa1c6c01f938f14e2197434785f70b5200ec39b872d27464e9452486bd0b32142a9d7c06d00d60e940e753a9863e1bb21bcc74904b20de244dc8d7258d18de999939c88eb00f423a90bd007e4e3c53885e10bee20549cf897d08ea4eac4dd93a900d601bc036860d00e248ec32e868f0b5200ec01e93af0d7a18dc4f193a11026233443b85bf0dee292444d93b3873e0d2244dc73711354ebe01f938f14e217842fb8815273e25f423a93ab13764ea432e860d14fa16a49d793a4a7631c7c1d853af807600f49d6c317070a0d429d5c65d0b521be418683670b7e0ca443ec87d114e20129d4c65d0b521bbc38185bf13764e9e43e830d06ce229c4028328901b0e8c1c84475902a4e7c4be868f0bc2183453e803f271e29c4036806b007600f4037807103d226ec381923b08ea1af4406834f0dca0c5c4f193a1103a20ac46b93a88ee31dc49d353a9a6064e9e9638a90901b25f40f489bb0e061c6c2fb85a906ca1cdc39693a7059a1dc41338a9113c61d1c33e83112742206440b881d114e22dc4158889101a235c9c3835f0eda0fc409985230a7a297a9d3c71b12fa07a44dd865d007618dc4f1874906224e844098817119a22dc43b88af2746226c52453a38b521bdc2de86d70976137426b86ed06663ec244dc03b007a00fc28786eb073e0d4231bc06b0022018413383a5059e193424280c888eb17843068a7d007e4e3c5388815273e25f40f489bb0e061c6c32e868f0bee16a401d803d0d6a4e8c1a786e5062e278c3a482552742206440e88a71056222444d88d7274a1dc4548867d0eda4e1c31b83f1087a11d42468a2aa74b4e7c4be89e327422064453889b04aa1d2434782b70c9a10f431b867f088a28aa9d1c7370b4945d68bb91750a3640529d0c25524fd4e7e01c803d05ea097414c50d98df216a432e82db04a216fc13c888790f622dc3f548158bc2183453e899d0d0217dc01f938f14e216a438d820f0bbe22144438889118222dc45388150fee203c9ce89bb273e43644be885d85b621729cfc99d00d600e401e806f05ae0bfc156824f04b20a741c989e2a73b0c341b3835ca737191435e53998ff22062911d2230dad4a36340871b041e4a341585149919a1fca86cc039007a0a64127826124fe278a2f0c5e1007a37ac2f0803f271e29c471685bb1c7d42be34587708bc3178401f938f215e29c286bc03d007e426c86c85bb21ad44e634485f0a15f1c0c4dd806d007a00fc037836706ea452485785bb227117862f08a91272f1c7c9815395a42a20822f0c5e114564e4e34684af0d6d439e2d4803d007e427c2ef85bb21cd217612882ac8bc317842c48a5f10871c8c2ad87388bc31a0c3a3803f271e29c42d488430d121a3c53e899d0e261db446988d1114e22dc444885d0bc21ce42ad9393273117869cb820f0bc1210e34187470d6e1264506843f272a11ec4218847116e21d442e88d527321ce4388876ca733151c2ad856314be292438a927ca72b0fc49cb87390bde156c9ca53978e421c8c9caca7d27270fdc52f538f8b5e4e3a9c8c887116e210a9c7c6ff0c26173a9c6c5570a754e2e453887ca713158c28753878cfa17723c6c8b50f1a017a3ebc8510392207c3eb534f89524d3c02f535580be4d540f5538590f622dc461538382c601fa9c0d35f26ba1cf29bfc8630f6722e43d9537d8ad6)) (q (ReplayFast.packedGroup 6 0x44e62d89138a68b09749a242bf847a0afa938c23b24e149ce0269272a57f16bc95f45e5809e1792959c26125654b7e02592dea5571a0c955526184764982929c03b24a5498e1209262a4af00ec92b421b809a086a10ec04d0439087e026821e84470134111440b809e102a207c04f081d10260278408880f013c203440d809e10328ecc04f23b108860268220840700f410140af807202ba056c0390159078e2da81e287a316cc1e8412f807604ba095c03b025504a601d81288197012406540cf8092033a2fac5b10be9050602581408287012c0a141478096051a0a2c04b0289033602480cc818f012406340c980920322058c039016104b601d812c827f012c09f4131807604c22e8c5af0ba117562d785d48be716c42f945f18b6217c22f7c5b10bdd080601e8200841300f41044205807a0812103c03d040d0fa601f83e887cf00fc1f343ed807e0fb21f5c03f07d50fbe01f83eea3f71d148fd45d38b5e174a2ebc5af0bad12160248484a71f19949c7539f8cd24e7a845c03f2115479601f91e48ef31de400753af8e3e1dba9d2c0c70126025604a864ca747017c08e87a90f154e269c482e305d22f729c4cc8505b630c2996c40b0b660f3c37650ad899a133c01644d782aa00dc26b509ba0e244ac1db90fc908f0d9c6dd81e9215a176c84d47838cfa177a3b6c7470d0611fc3b68783108d1216076848526594df612e80ed01e60b3c91f8298a6eb120c90b53658db61b8439c532d812a0322995c049009a0b3a988c6ff25e716bc2e8873b048a397a95ed2bd0b12163c5df52bd975648ee2c68d4ea30b1bfc309873884f319740f48278a3031c8c34685b10c1a4cb27e8cfd1009e14f2873c5b50c92081414c45678e02159c39e488985fa222286dd147076e425a2e7c6ff2406173a86cc7230a7e1b7439e50d78e461c042ab873ca15f04f42af90ae888f009422393749fa31c8c29e8fd10a7d42be391853d0a7e10a47e8c3cf08111d0e38093888e831d0436c87429f8339f42d34eb59d923ef40c290749cfb15a49be4e5f8e721cec0b88374946315ac2d249418e02131437648cb9196061c0c48e5e91973f5c0c28ee2917f39f47bb818b20e922be7e88ef308e23f3244dcf41230a11c48c048898d1a12cc35e481d84aa49fc40e882b1135204e2d586810e36204a406c2591019204e10785de901b1a143c3c74521b11dc64e1857913951d9e01d803f11111d3e3c388128bd71bc432c85738e8a1d3a23ac5b126550ee61dc939f0d1e11d43a2803f271e15cc3b8880d139e25bc12a871724fe207441588d7258e1d9c53486830b62183439085f124ee287c35b85ef056a120c2f5480d88ea1dc41dc939f0ae6196437888af0e8a1964378874f117a2334409803d007e178485e880d0c1a3f02457d39f0e8a1d3c45e88cd1026178440685b10e423ad2406c9752742274a3b8c47507724e7c2b993970ee11fce0df8f748ee31d1401f938f13d629cc4c186590de222bc9d0457392820ee49cf8475007e4e3c01d803d1f1e15cc3b88703062e0d3c1b290d70fe61d1401d8039007a25bc48590bd1f863b3c139818b07764b9499e47f3a73e1d1437886590e9e22fc4608823007200f401f90bd1d9e17841dd8fc104e61fca3b8c475077225047c78573007e4e3c4d786590de21dc439085e113651dc623a83b912823e3c2b982670e8a00fc9c789af0de219643a788bd119a232c9cf8771101a01b403786df06ea1cec963860d13651dc696389b30b623ad22b9c2670d1e1d1401f938f00da01ac01d803d00de01c44de8a730e060c5c1a786590de2248486b85730dc61b8439087230e5a1cbc326923b1502298c35b850f087a0b5424c8a4b016612142be8a310eaa19fc1fb88c5108a11f22b9c267062e2484381806d00d605f40e787710c9a15cc3764f8f8e3e4b023f6c8a70fd925061dc806d064201bc1ba939f0746250275ac68f0c1a17c415d9276928300ec01e90b51f6e0c9489548898ac6142a3f9c60d12e90ee63f983b91c561b8498183ae87731fcc37085b108ea00fc9c78eb511120ee485783a91f1e25044c390d7870a438a4a0c5b111120ee41d489409f1f01b403581ce9283018403792bd0b6201ac7c78dfb041e26cc4a0839305fe25d448882db037e37627c7c5b11bde438c10789b287733e3c0de83b89d6b1fcc2d88475007e4e3c75a86e10b6200fc9c7930321ad1fce23a803f271e436c3f993110ec6018400a806f04360ebc99590e521ce1a143a28717041e1d9c53488cb0cb24bca988c7f3007e4e3c030801500de086c995888980c201bc00a821b1112439e4c989971d3b196437885e091131d1401d803d111226cc381831721c61c5c1a7839306ca478c4ba48898d0a00ec01e8713258e232c46988cd114e208444490e70e060c5c1a783651d3a06f41de50e7935e083c87350e3807600f484ec70324153a7696388d3114e22243898685007600e41078f931d3a439c829818512151fce3f9806100de005410d932b007e4e3c9cb806100de005410d803d007e26845398a81075e27ac2d486810e36083c871909d04b216ec93f93650bbd1fce030806f002a086c99593a3037a4e5c1dcc03b007a26844de8a810e060c5c340820f06a20d3c1c983651306094416d82ad07724c443f953a380c201bc00a821b26564e5c7c750498e06) (q (ReplayFast.packedGroup 6 0x14baa6fc7810ea1537607780b0a9b705840a254d981d203323dac7a90f69535e349864c901320243ff54d581ce02c2a69c6850ec9534637d94cf86ce0c34a66c11b0655527e32d949ea9971e643d654c980e60c1aa63c11b09e1153e985854ea98b04dc38e94be8a9f21a42a754c38dfa1ce2a60c66f072e1d729b0d361014d52fe1b3830d06bd51de1289476a97b19bc3ae54bb8e1e1bb2a5cc11306ca0d32a5bc6930e5210142f754b583d21be42df46cf8d9e1d92a59c685246552c63798750a95f1c243ae54ad8dfa1cf2a55c6270ea952a612e829aa94f097432654a583d20ca2a51c71f2943158c39c549f87b6170aa4ec3870dd9526e966864ca933204436b54978eaa1e043b45495826e051481d54938e521bb2a1cc693287150a637f9428a9231bd49f4548f8e3e1dca45dc0b51175523639085f4a9171bd43aa5489861a1bd4a3e546f862251baa43c13707ee14baa42c15f027d520e0ff85d0a903083c156547fa55e204a999c71b041e204c999835ca8fb16ac38d9366a60b1a1c982547b8bee17c2a3cc1ff0bad51de05a8687055d51d63c888bca8e70c4498c547191921d52a37c30d192551b6325829aa8d70c441bd546982ca0512a33c8070dad519611f8220a64306040bf838d2641518e38583e8a8c31c04286545f89861432a2ec3170699516e3938776a8b3163c3b554578dda0c7495a5035a06a065c7a8545582c204faa29c1ff28a319b42eb544f872a1d82a26c69b0c99512e25e84e8a89309841c85447862e1bb2a22c8cf0efa1d52a21c6590de21d52a20c26124dd50fe1c283b0a87b05b403f54298e4250a2a1dc7c1032150e6202848ca86f475c31e9278a86b0f2c1f354338e4a50c6348876ea85f19842b9542da3ee1da2967d2cf0a5150ae2fb83f10bdd50a6305941b8bde17cc31c8695257e506c10d5427898a1422a12c7810ae5508e34a85eea8430774100541f823613c43aa941d90b2231aa0dc1d90ba150661e38406a82f15cca0ad32706f5504e2b4860f0e7150462618508a81f0fa4284540d820a0cdc09443fb80f60fec2ac937d0a79502603d80770ad25022a05c4e51fb950260e785a4a80f19ac382875aa80b10ac21687388b9f185c2e753e18cd64f82a01c091018d500637e93b508721cf295dc43f25754ffe08493fd82c604fa9fdc24d0c394fe61248374a7ef0b441698265043d4fd60b48128a7e7099c1c853f1861e0dea9f7c091019d4fb60828128a1b7436c89153eba5be40ea9aec65b26b94fa63308754a7cf0f6c8d253e58f661dea9f1c70b24114f8638292088abf1c8c03c855f26c71d049b1873ca7bf1c143359248a7bb024498d53db812203229ecc10903054f5e34c93aea7ab158c3a053d38e32234c4689331267222c429393d18bee4f3e2a38740a79b11148eb53cb8cbe1d4a9e4c69925f94f1e2de84e9278b216443f53c38cbe1d529dfc259277d4f0622285830ae94efe3aa93bda64e49fa9ddc0ed01994ee634b92fca76f190c3b752bb8e8a096495d53b58dfa1cea9d2c24b0c394e1e014813ea6fb042409f44cf8a7a14ec267813ea6f317dc2de53738cb21d329b1c6ff0c394d761ed85bca67b1c7c946531781d60332982c2511125123e321848ea5c30f1c20552c98c721dba946c6970edd1de63bc877aa5071bf4924c5830eb511de3438476a48b1a4c964522d8e8a48b2900c7452401489e02493a4a3df0bcc9be50e78b5e439a857c065215d111e00c8446a3d716ac9b151e3896a4dca311c623244d23363a291ea91831d1c8f145cf8b5e173a45dc5ab251922e638c9316916f1a14941477f8cc61dfa3c1c5ab0f0522d63a491ee9167010c9bc48b18b564e1a455c24926b9144e01a8512914f1d1499e48a582c60dd2109c265042522763a392e0912b091492248838116490a43cc0f1249116f62d485bc823b00cc08e45dd8b5617720f6c03503d907be01a81ee83d700d40f543df806e0f7a1eec03707b90f8601b83e0814f00c405340a38062028a052c031014902a601880a88273010c09c41218066048205bc041016d02e602080b88177010405d4211808a0842091c033024507c601a81f0823f00cc08f43f9808e0fe23b4c7470ed1177e2d585de8fd323043f447bf91821efa41dc8c110752156460885490eb230443c4791919a1e42427c8cd1105202646688088f8b23343e24831913a20c23ccc89d0f311e9644e87a4906f2274427482f913a20da415c8b5105d1eae45a87aa82bb20ac0ae481190562042403c82b100d1fc641587f08f9b20ac3e647c390561f0a430c87510c1216643a8858908321d442047cb90ea1f2a3e0c8750f81224e453930490f7229c4524803916e200a42bc8b710ad21ce45b887a903f207c4394833903e20ca438c81f112921ae40f886a90a3207c428486d90e2224a3fec8710ff91f9643887e48fbf21c43ef482d917620b23bcc8b90ef11f8e45c886c8f7722e43f146d791661b5a3c9c8b10dad1e4645586d682bb1eec0ae405f8f26017a3c5c79100bd1e263c5805e8ef71e2402f400f8ef6003a9d9c3db0cb61bdc232809b053a07942e1476b8e8e1daa1bdc74906f50dfe3a4837e8eab1d143aa47538e8a1d4a2dfc5a90b7d17062d485c08b8716a42e152378cc648da90bc04f242d4dd60279374911319a4444537780964dda98dc0492635) (ReplayFast.packedGroup 6 0x50bc95192b0ab5b0c3438e8790a7d71014a5b95a10a8a17d49bb8241004e086a2ffc2330bfd2b4e569959915b649141d493eaab53058c0a253eb95a22a5c09b933d159a162c9f55245ab32523c56d4ad395a6566456d872711ce19cc33a86790eee4b6456a8acd0b6211140c0924495a756a4acc8adb0e4e2394473817f03024ab43768acb2b5a2b4cad5d3b70ae95676462887b0d412b4e1988ad92b3a2b3421f865307ca15dc2c08755159e231441f845d07b62b4aacec65307ca47fcace85772b5556b6acc8adb15961c9c24e928d159956ae35092a30ea956a6acc8adb0e4e0e2c3b955a78e221c4c38a8ad515a210142ad9532ab4b509494c55a383ea559aac9d21f159e0cc456c83e52b25568620287290a75566638b95992b422b3cacd921f1599566e2c7959aab430cc456c867707ca194cac9d5930eaa567eaaf88bcab3b17dca5b8ad50bf22b4e37f8ad2ab3705f454b559986622b64329867707ca1c5cacbd4250ec956563be8572ab270cc456c85791595502e8d3940b239556461fb902aab1f1114246558d8bf219d4958558b95b20cc637e8330ab130c0417490fcab0f03e417f5585a53218b41bf52b18cae4ac2ac1c68b25f91146228827a8663160c1985467a9f20c34a335379a86a0f9c1e3853aa40716f422e884110fd43061f7843324050cc69bc8acf15960f943ad875f0c72193c337866b0cce2abc5698ad707b60cc41ca8ac927420c4440c881727164dac2de85f70bf22b5439085f10e721cec105855b06ca2b4438e835c86632b3c5658ad307b616a455783e5158e07a42e1887711024e2c40390c10662156c56884bd0ede2b6c38a8747061a1e4aac0c24704110cc639c833127a710cc1f750c187ca1c4438f872315b62b443a384bd061a1e42198c7390e7a0d9412683310412430c27090c0a6f3161c2b192790c9e19bc3358aaf15a64de456381e927a6142428586e309924fd439e53d395a60f941e9957f0b8614344408113100e0c34197537995a61d7c1f2839527a62b241e9957f2742143440c833f27164de43a043e58dde1b0c1f28ad30de21bdc37c8ad9159e2b1c2b1858724f21d7c31d866f0cce0e545578ad715924e8499a88d727a655fc286833b0dda1c7c94d8adaaaff1b8c26387392af310cc1f453d38a12142c371833f0e790f961f28ad90cd61bbc92443e58b5e1bbc3798acf0ac61604262921f0a122b341f2957927a555f6305873eaaf70fdc955858911a6211423d53d38de62b3c2b186c70dde1d0486b873d0c162b4438f8ad507ee2b6c2c493d3255555e656686ef0de62b3c2b185090a1a1bd45638337067e1bb4391872115a2506456a83f722c555de33286130ba20d043a05395a72a0eeaabac841115155ce17483baaae309541bf556d88920fa262bc5eb18ad55a6123861ca8f304dc7fc4c578ca6315c3a9857d0afe314a62cc6e50695315eab486530ea615cc2bb857f0dde1bd461b956d18ae13140ff866d28f217441f285f70c16487c2b18c590bca3144a7583f718aa55be391853aaadb2f5426286530cee30fc12a9505087a15d2ab4c6532ad21d4c2b9857f0d861bd461b83930cee05f45ea8b5f2ad70ba4414c1bf10524a62ab4c6532aca15dc2be857f0ae61bbc37a8c3718ae55a46295567862e559aab4c5af062e487c262817f02fa158c4a08c5116be142428687230e420f94a0c948518aa316409b83f72015559e905834b02d204aaab2c6530ea5558e0ff866d052d558643a88a0aabf477c94c555d8bf216f2aadc6e30e7d55660be83b4aaaf4a7c3b255558bb64742aa9c44525ed554618b951789961bb2a41c66d290542b639895168277009c010813b2159553e0829544821b050c085c10d02161bb2aa6c08901ce02b2aa5c6950599552607481ab039d551e27e95448243139407e8120a91b523430e47d781c61f5c252554582ce04aaaa1c16d01d24c329abc6af0d521932419c5950d79125638685d6891f123c24a47fd8f161ff417745ff808a00d40e9935704221eec3ec877b0bfe07b23cec3dd10661e72aa0c437086a01f403d83750e061ce2a64c079299154fe183824904961d02a9ec797014954ee216840caa731b64371850caa6f1a641d58774aa6b485441083bca3a71a7c8e95357806a17ec2fc9356aa67132c29d4895912a0a62a98c10926ed54be27e952da9ca04ac3818104a54b194c952552b88321e32a94c07d060d549e32995258dea15caa91c66f0e121d8227fc4f509fe1bb22e2c5c507d1548608786ecaa3f03f408f47af83ba08123cdc23b04350176280812a80b7016c02c805d03d61f7c3d7879b2a3b047400380a2aa3714cc0a155198dfe1742a8bc72b0dd95456081812aa997532c08f5513811602b2a88c7df0f5d543e04180b9014a1e863ca87a0aa1b04743da8138aa1713f409555098112039c0645329a3be48549945507904620848fa91df265154163a49503112620644699328aa071b2c3699501a53253fe8fb837ea9fb0234a7dc0f301594a969528754a9f30c341b38328a61b00fc98654f78b920fbaa7ac3af018a0ec2a79d3850b7953c634684928c0f1e2c4368606a9df132c29f54ed903e1ee2856d0ad0a7d507e37a941ea9d71c4c96392af11614b8621392e0a9d31c5ca4b54e78bee1d02a72c16b0261538e3c08752a9c31c7409b81a508e2)))) (q (q (ReplayFast.packedGroup 6 0x145c23783f8adcb009c0a1409580fa01dc17f868f0611024e07580cb01260252b71c68d0d765b8631e8492adbf1a6c24854f7886653dab6ec0f101615b6e0759402ac7f034c04184732c7e47a425256d98c8a192c24b562b89ce58aab6bc0f32a255b5622d950e852f18e43228296ada71c8c2a256d181da032a918c24b2461178e04c80970c99121e2f1848708115b3e1929632a57f4afc10f56cd863200b23cdc1d90f355b2e0bf802ca6b305849ac483190620f723bbc6990eed4b3618c831b259909fe13f80eb244d512e2bc944aad9310fc22e56c785d250bcb62d2a30d4d5b0e17186a2ad83522c1869474ad7f1b74371873cad7b16cc2d886e70dc214ecb5dc42908115ae60b381ce8e1f142c284870f24ad0b4e333927885970b4c32282ca855f19ec15756b78dfa1d7ab5ac6dd0ec1576633595d8a40f49bc3849206ad67233c7a8d1f528d53d2e2c580b51e063d4428d8f4a8f9b06843e688d724655ab62c696acad6305840a084d30ae95aae462938b0b850fae2d985af07d5068eb5581a2aabb1944aae56af81d24f6ab56c89d03425aae3e588d4ad53059ca8a56a7804a00a40c151bb84b20e028d9cf51237611c48d9551f8292547ab52d675091d5a8e1f3967507921232436c86d0c0554862039641081504460889520ad43115c0c5969f8106034c0525671878a59c2b4ec46f2ce15a6e03c8075039d5a6601b841b26155a5e215807ead2b10a42448406ad274c2c4348550ad231c842f7568f82da0dd2b46c195039d5a2e98596898faa0722b43c37521355a1621983e6853f10e4b404295852a18fc14f56838e5a1bb2b40c16f26c120c6418854cacff17a410f567d88660faab3dc42d081559e610095d3040959de07780acaceb0f1c21383e6ace7037c22a80a4ace310541fc566f849a01fab36c23f06e959ae0d48144acd3020c06980b8accf184c33286b8accb042c0a056638856101ab30c1090285597e123924aacbb1294426884910561e7c1ee800b0171254e4a9895100fd1dd634b8774acb7040ca85552b808e54aab2cc013003601fa0eec1dd063d5936008801900fd0d0eb26812a820b0414095433586860cd4376551d8f2a5472b2bc45b01495956039807506660dd2b29c8ad110a4b12b28c0070149593e094964da4da0412b25c4fb07cd59263918721081504b60968337068a1bb2b23c1992c0159162588e7cac870f1c97084072c831a4c2f8408f867e494a046c08d011e1932b1fc473033602e2ae1c23b2b8558f60dc940280bb040c02e40a78106115405355f78cd257dab1dc5872c731c1c3af5361807203bc03f44a78836036422a808326c2129ab1bc2552651548e38b836726964a621e5c3992a450b161e583ec857319949c9427f85720b14326427784ee189c13f563582aa1384ae7d5cf023d542e0b5950aac67089c0e981eeac63093412285d0ac5f130c2ab87010a1d58b63da811e800b20bc985800507f1024e04982b9019558ae0c381078392041c08f523181f248c2b14c4370971589e14b829d01e202b2b12c5bf10ea2212b11c4fd2c3502a622a80df015158860738089018d587e01e80390539587621883e8ac37057c080812a8eef0eac3bb535583a64d526decdbd0f1158663c687890f2e54763d4951c9b7b1ea40914db9806600dc6de4da79b4e06146dc56178032018c05647b78f6e04e2b0acd0f07b6350ab09c6b527f5584636d960f8cde4922b06c1670261582e09c937f0a995826081812eaba3057cae855e58b5e16d4af25607a42a1ffab02c0210159580e2448408ac03052c09c55ff8dc21b9c29f55fd817e124aafdc24705314f1e32d83db278d57e671684e51c7557de17e86bcabeb16bc2d893fb274a38c2436c86d0f1557ce15387fc8c6f1c6c409820f0c6d23a647488eb00fd57c647288e700fd57be21783e8abdb0bec12686b8abd705a409855e9919e579e8fa837aa80b16bc2d8806900ce18729adc6e10db610dc9ad47bb8dc21b6ca02477b8f761dea71cc17b1c71579612282049c7305dc9564e319bc238541db8e0c9bab38c471c851b1ba9578e17a86b8abc309341ba55df8b5e16c4aeec07b00f21872aedc6470dce15d2aecc7050ec1520e3869482abaf18e431f82d0abab20bc43455d38cda4822a8dc1652a35574608081288a6f1c3c29b833721ad573e3d8886b0a9957361e383ea906320c44344539888a124a29bc5370a721bb2ae5cf33076e3cdaae4c23f043d571e080815f028557162f485ed0e71570e0ec8200ab7f0c741348390ab4f05f409f559b82d6495aac9cec1216609cc87d524581d2500a56bc6b30d5a1932569c64b04d24be42ba476bab162b4c56d817d152e1dac56887150b1a49143b44ad395a64e5c56b4acd87b6480a3b5cad315ae1dac56684af2b7e2b6c1988ad92b4e111456594390cbe2b5433e95928ed756fc56d833115b2566c3b592459596197c92255c18cbe2b2aadfcad32b062b5aadec2450411561e23a92772b7208f4ac355bb8dfa5302adcc6890c1a1ada979c6ff0c264bcaadbc5b10e5252eaadac6672b330e54a5754bb898652ea360c1e928cd1afe36086390d7d4916467877d07ca15ca45cc5ab11712b4eacc8adb248a0ea454b8ad309962b4409b84d3028e1b8c3b78697159a162c81d55b382c2050296cc69725b156c643d92b0ab5f) (q (ReplayFast.packedGroup 6 0x5d642e857978cc250bc16d82512f2e2312403c80711915fd634783b4a457094416d97868c471d14188871d0c4648ac2b957c786221bccbe357f3884a5a4aa5cc7031a7215f43798751118e1f0446487851186200ca678cbf297230cc0be8bd101421bcc2be8751118e1f040df8190a9730c5c1c9817d297206fc5e857f188d61a9abf7d6cd0dd95fb63798745097a1f92bf5c6310da60dfabe3c4bd2f8d5fa616b8298afcf156c39194eeafcb108cb4557e3837e0682aadc6dd2ab55f86211878cafbf04dc80757dd87b65b22bedc69b092552e61de94b9031d5f660ab968aafaf011402082b0afab1b7c372873eafa715e42be8b10afa34c9ca1757cf887e224abe6c33d07394aee32f868725755f2e3438892af930d9ca6657c78e3a48b2be2c36706555f0e026804f0be95f063258298af7f1b8c96057bd8e1a511abddc1f92f195ee6646948319ad5ede1719788af6b1c9ca995573a85e4b94ab9477b86be0d8418980450ef60842bd9c0370062119abd8c6f71b2d4a2e33c86a28fcb16ac945400f8fca003a9d4c02900564ea2bd7c49d2d915eb60888182af57111497657a9a42a51aa911c74906224e8438e9222af4f02f407d57a587b6365abd1c5ab0cfe224abcac6792f295e8634d979f888a1932bcec1ad039d5e6e34d848caf333ac42298eacaf2f1fb413d5795893a1a82945c71926cd177e156928b0bbd51ee3fc887b055a1a8c105947aa72b0964171939506fd5e4e3ef800eae2f17dca41513386325c5a84ac6910e4a17c27fbc24f11253e9e21883e69f3f44cc7cf8fa69e3b425478e819d1fed5c5e12f9716af2309741e4c5af0cda514c1e4913caf1f0ba41df5535837e54d4a35578d84ca08640f1578b807a00e414a5685889a1a9a2e8c4952d0a174289ed4532d0a520a759d13d08aa3acabc4c1bf077d5e1e050866304f55e1603c807305fd5e0eb1381f5256a4c82836c43f08c93afe7d98ebf030a41b2bc0c66311255dfe12482fe9e273c4c0ce8fea9e2f3fc40ce8f169e1f3c3c7f3819d20dd5df60c5906ca2673e9c27084e722655dee5e782e316d55de678c8ff3033a42427d2cf3920223bde0cd8ef69e7306640cb8f389f3f3e7c26f8fa4aeef3d747c1819d1dd95dd67428e43033a398abb9c1692a2951061c99440a5eb19e497a57719796083c5b5576f8b561c6c10796ecaedb5324ba4576b8b060f2abb4c08d0159589eb13808b05395d9e2738fa8aecb1e4443b43c987921932bb1c3c907d95d8633d86a2aebf182cbaec7210be15d6e08d8fac8fe7046c3f9575983f200b2babc3c907cd5ca61d29728aeab15ec69d485180be214425257538dfe182ca149377acea1752881c077220301ec0e74eb5a2063e5c2709100917f3ad445f81870312395a8a0d14126ee30ca436c42310d95d46027840300595d3e121973cae9b213c44f42cb859a0b2c34d93daae974754ba4c0f5039d5d1e1258308a2830ba416d8c869f4f45047d384e522695d16025804903755d0e07c8308a6ef0b8c5ef52f98dda04440c092f8a6370b3498d82d4a4d349a49bb8544ae83195c13d573f80f208fc095834eae7b03ac184573b83ca1752b9cd33125895cde2c692faa5db1a6c9765735811602bab99d2b1112e227ab98c6690d795cbe1ae82ad2e5b1fe44074c598db23162b95c5f70d455ca6133926e828304040a057278bee0794b9057258e2e477c90a92990c5a49fab91c2d70d7d5c8632c86f10b7d5c7e0c0817f09964ab4a2356c38cf65b0ab8ec44b00595c6e26884490ae95c66133831704325c5e0fa81e2ae2b19dc1749522ae27199c3378c14ae230b6c1288278a77b09649de85eaae1f15cc45e92150e2e49fc31695a4a5e34bc423a570d84ba19a4326531585c64c52b85c78111394b8e334844525c5068e342858f016a068c3b257098b065adab83c02304be589a746c0a11d194c8e33782612645589632885f92c4a594ab82c7f111914dc625a9370a68f1c7c9a35703aa4a4c9c45a56538bf2204aab8c30f2ae153862c594e0ac5716acb2954458ca65112abfc65328492b4e0a8962a90631074418410782a2041a096c169025909ae1358ad2800b011c00244f589ea55fa996c04f26595b5606996d4a8971bcca2556c78ca65b1ab61c6532d851f362c687ccaaef1c0cabb57018b1a068209dc06d027552160809484aaf71a0cabd55038c52540a2afc07b0abd439e31d90e6adff19dc969450782c6141a9acc04b26b1590e2139642814f036405355ed8cd257b2a87c0d32a1d550e12695428243053c09054138e42504ab77c0f12ddd171621b85c4890f10b42435207872a481a02ec16b00b959fe120967eac9710c4b2548b98cfe22e23c1c7130f0522ce0a488b291631c4c4584879849221e2564c76b15915ba607396e8ab9b109cae654538e1a514aa0cc42728314dd62149374a4e3076493845e5884e1792930c03d24c15bee17196faadfb0b8c40a9526a88b511496956cd86365b32a12d42525a5573e0aa95ceadf74e5445a56f985ea52a2b7bc8c90ea15bd60df83bcade7184c9c786892cea17bab78c61f0c4e54029a4c24926915bbe121828906115bb6456880b06b90d160b48131068a0412b75c0f30161224641688908a0f1c8c0a144f989f2141c37656e98112542434d80c6adcf1a6ca0155d58a2e5b9caea854cadcf) (ReplayFast.packedGroup 6 0x336426593c1322d646613297a0b22f339468086f32ff61dcc6818ccb322b1c5cc89c65f2b49644618686fb1159640e67f99031a01556e1b2955ab207194cc81590f8bee4d72c86d9030b061c8c37e855b280e167439c873d086e4feac81cd01320633fc3b98d0329c65bfac85c77d0ea5642645e91df25a9641e2bc8ccab207332cc68c57f15f51dce3938773036e06b4393855b251a6342b7ec3672df95feec818cff0cee19ec68197fb1891640ec818c490d0a64169cb8d02b20719cc315861f13a6275cbfd8d030d063364665844523b65eac71c99032e1a15dc24c8afb04ca2fbc050864d08c6199c41f8d01118a229ac81c0c5088a48641ff921a856b08f40ef82b504354d564228480844f089c9aa5901810602dac7fc28d2db963f62b786ecb1f7051409f8723021563e637e875ab1ef447c7ce84e5221d63d62c0859f31e7059c92b521d8142198c90e55d5882e5752c78c8c527855136133944c8007582c001854e898f142c26383e8afa35f449d058efa3ea1df493f86270ae557b617d95ecb10b1bccc0d577d830a5df2a78c4af29e104ee032813aa0eb199483a57bd8b5e5ef2a4fc6f7293d61163899844b07b1bccc1e535d8dee4d72a5ac65d29694c8e1cb9322aa870124aa154a38e02528ab60c6f52d814246c42946a9f07606407581ba9197232c8488f8303163a121aec31106ba4dea9dbc58326821d6c98086d9276d4d0631c863d26821dbac76c68f2f211746386971b0ba207e490c45ef8e4a17bac75d8eb0af615e457658eb95be15f464f58e9b1d215f42bc8b06b1d32ccc2bd8d26b1cf1dbc92a8772b1b301ecc6c53778f364ddac72c66d073d485e8ed91ff242d638e33597f6b1c3137c7e458df8996637622291ff2b421654a1c58db818a486ac6cc0730971635eb9a80a11d91635633a86a0a7c30f4c2fb93e0aa1b03f4a8658d3a3ea0de297ac65525e963462d287270a7a10a42665415a82a1d42c67cac52ed62bbab23d4ed2c8d6336aa68eb6b1974e143aa58c9878e0fa2af1c6690d1e578ac63c68f0d71631633b86a0a0eb1a2483a58c38cbe1964584549b8d1a526ab05c14f2c156306022804306c5158628685110ac20fa2be7c65f2f9d62fe2d4865b317b1d24342825911251d7e384875eb1771d2412a86571125492e33484450d1a12bc9659393091a0bec92558b988621442c5bc5f7272562d612e868f05ea0b32909c0a10cc6484ac59c53f0e521792c58c68f059d62be32582ceb15b199c96558ab8cce4922c54c683194d629e25785a2b14b111425796db29e1628e1889820b143136c26c8fc8b13f0974167543b8c7a190c35c428ba876206a140c28105161932c4ec57d0af22c32c4dc685237516b62d683130f21626637581e28807132c3949493080614ea9dfc57d277d625e33298958e1a5d62c49c0a11d71624634786b6aecb4d7425e9764b11f0964c43588d8d36529aa49c5b12925622e1e996c8a6034c043ad58898cd21ae2c43c37f310b4c9c3aa58838af25112abfc6772afd62062c69496b0ff194c3aa587d84924992c3dc31706a2040cab3587987fe0f42c3bc2731dc9506e90496752835100e18c84032431524e2659492b0eb09541c055ed848a0a5caf6435d841e205c9b5835cb0e7009c0c1542b887e1a84a15847ab0e3046c72b440589961012c37c10b028d217eb9c885eb0db4f0c3c092aab0d715f4a225869aa9a0a62a55d1f50efa52ac1bf58678afa5f1aa22c6772889566612c9858a4df0e54937863f2b3161963a482552f0310fcbc044058e521014ad095310a89618e0459676abd31a0c2c795e90ec9581eb03832eae4702841ed865d271620fc3f6935d08ce5e1c2fb84992e45540634282592a0150b6902858d285961862f18182b0bf57a494c585d81660b52c2dd21510ed6166343843f112d615e06281bab0ab191414d5853893211fac28c11b3095613e3329208b09b19a414c584b9186215c276571dae365c742ba5849a3be4854ac258478cd20a6ac22c67d2589610e3288892b0835fdc03f47f3ac121fcac1fc25d2f4160f62bc93c2a5fb476c32192fcb077028475554eda9da1642c1cc7270dd960deb1b87e6b06b1a0cc0958338cc651dac18cfc3231a139c8be5759afee5d6219cc3390dd960be217848ca903094416d9480b05b477c3f3582b899606dc29f56ebadd614e2c14c03d00760d42a3bc683087e54120afc6612e1d05060af81409cbb0284b0497351cb94ece16d94769fef20fc9c585a90cb63fdc9d95827a7a60fbc21786b6b04b3f6c8e484e52349608e25d85748daf1d1c36b5821ade25c3ac01c74923ea600ac0fc6852531607633b86532b49606e2be8750aa07205ca8146d78c621b5c9b393352a072344ac246318c62540ac0cc1bb0122032aa6fc68529be4a62977c68f25dd605e8b59815a2b613947db58138cc25692b86c68f2e196046216853c899b14fc29e84cd0811603e11e82feb01b06040bf92acaf5b178cbd6580b8e4e1dcaa94c0772a5160268498fdb030a3b92c03d1711e760674809580587121932c01d7eb115941d630486baa03312f43114f3f9e7e40640cb9074b00310bc1f753e5a7ca04e2bffc78507814fce1d393f28bdf1a442f754a78cde5844a53576185c65d82bfec43107dd5fee3938776aff30b8c33d86a6afef00fc01e85d6aeb3))) (q (ReplayFast.packedGroup 6 0xac62f2853c85570ac431682aaaddb0c3437d83672dd94e663409398b2df1a143c3596d85b64412cb5c6fb299965a608d8fc6b2cf15f48e75965830a3adacb1c697092d1e0e96392af0f0565863619298b2bf10a4205595d8bee22e2cadc6c90ae5610e38c9286afdf4c9cc4252b98e06191c22597eea45b12f438a86d686bb1c6c1ae46d38b52610a368c5a90cb24ae42f546cb917a1d4a312c6d10d8a1b2c369922c88cf4cd4464875288bf119c312845eb2b360f49c2949ea9ff1bc4b8747878f0e656436494feb2b34a643618786ab0b194c2b9555f861e56129ccd37b041e4e64156530f848e080a972c685261e4b9441086c32abd5ce61059738a50f19fc943595788920f42caac6fb02360cbaca9c57f0cbe522aca8d1df2535653e045802caf070e4cbc1594d83ca527aca5c091037560a6381803d00760d3a1a8c70306960d141a857838e060c5cc14978296970ba45a5573f84765cfa9bbc7250d2217bc9bb85f0b29350cc5e459478d321dba113c045044d4b96a1792e5261d65162168408adf319a4b7c55998e925662ca1d93f26b95e0ebc194408abb443c2dd90a8827b1b7436c855d027a14fac07c0eb057a603ab57c1ab2d5d65068fe8b1ca83b0f6cc1e941d289564fe9c2983cb27b1b7436c961b0256157429f593b81ca037c13d42e185c24c2ac9cc6dd0db214eaa78c44529e156c6ad888d2b26f1a2434a8c848f031e04919593581e2544ac99c251113164c60508ed0b25f1b64981592d8afa1d52a59c8d32965624e1ed9892b25719a414b86bcb2530f6c80a4ecd9d9a42c2c93c6dd0db21512c92c445036a53c2c91c4af2f551b3e3a38683087e224c40c88d30d9e0dfa42fc85f0a5d48963a383112449646e328857907b6646cc1e59218bf222e2ab7d56f27854aee2bf92bab23f54a4c8ec0f90971646e95497aeb22f17e445196c2b21b15e4c65935cb1ab17e4c6a5907917a48549bd58a38e2e628a9f5c69327d55e0e1c69782b20b106c9a750798d0a096483c9884b20700cc01b84f2a92b15f43a892e52de94f66c0f91f726f5340e94f92989a03231443d96c299ff158c67bc7010e7933be03d807919cb18743a04ccb8dfe332a66cc6130d7d332e345871f266d2bee0de85a08acb2bec6658cd9032234042b28ce50b065c6ca038cf707da4f9a66cc56519ca15ec6654c918d2e12320c8c1911995312604893d897df19dc5c4c58d0e2a1d924e8c48d03ab10ac20541918aca3394c1e88bd0f8a477c4619339118a21ec2bc81d517122bec0df819119b251644e88d032b064f2467f8c4913ab0b8c97a49d18aca33940ea8b8919de12f42c591cf212e1664a4a419183aa2e242b28ce5307a23243c288c70f8222f48ef88c5271615e40c88cef2e6e4cf4681419188d207545c48afb037e159467289d513a247fc1fd855b2d4e0f9c0c781910236045c050809f19222fbc89e8cf707b64d74a4f8233210646842cc8425233e0efc34f934ea9c7538cb9b58db8122060ac68c7230e7d4cde33286132cce46142e786b7266e1ceaab7d2a32ff155ae33b956aa42f16042628575243e1554bda92170bca4dd403b850b2d72167a384c65f0e11525667781bd03aa2e24a6d813729c240c22b2c5812ade340c97e956f1a0663440ea8b8919de525409b85652076536c2d0549599de0754a4a8b88acdf10dcb3758d183aa2e2490f8cd90b164bf4677556f8b02487c66c81d51712163c66594371a0263448e7470d9eb2065c81d41d58e1a55bc67281d5279a33620eac70d03aa4edc68141d583aa33bc386956f19ca0b4c67f92ab11a621ec6658ff717de19bc93c556faade332abfdc44531b555be38685832e361354a038afb19ee0fb4924c57b27cd475e08d857b1fb53fde17492f491531c54984470d9a0222a457d81bd0e1a340c665865f0afe1d4c46487852a6e31241df82e3272e33fa4ebc4c50b0215d2454c70d1a0622a467f953718924cf466c82e319964bd4450877d307a488467248a9b20a1c363868ccb19ca60f445e91df03aa33bc9558cd9088a1c544548c49018a53c494d8cfe91531c34672990930791dce06292ed243612b4205470d8e1a487c66c470d83aa33bc38a85890d06332c32f8765119e1df457d87098afe1d4a0eac7731a06075438b85831a0216046728ccb2ff6567cc1e41d58996475c234870903aa155428485e52add075626581770aea18f46658afb03aa33dc4e989d719ca1744097857b1922046c7ed470995f6075467b87050e161c346808ce52c123244c83827182360e747d941d5a3ae11a40ea84c30aaa09c436c853b0a7e179409e85810e1d09c60ea858103aa155426185b723ae11a428485e50a7a15d4ab681a9085e167a0eac5a90ee6340c3a391d72ff633947fb81d50e125dac6658afb17de10fc32d83db0af60284232883d1072210443988971152527c13892f50b0633fc3f0c6670eb50756c81869d19ca3404c8386591fee0c842d487731a061d1c8eb97fb288623149c5883f15f6332c9ae949f087e5f3c1ed823303aa1174232849b014207ac3f088710c093fde67292491a02641cc818c910ee6340c3a391d72ff6510c4628afb199648dc21f8bef0cd20e747fb52498dfa492432786673219475e8eb9903320a1c5cbfd9299119e1df48eb8d0119b247fc2bb93cb1995475e66c844523ae) (q (ReplayFast.packedGroup 6 0x46c5cd865f32a6230c42b84ed0a324b7c1eb462f822a157c0eb817f04e2144c90f8b311aca15f43178779025e32c408d8fb3070a3ef23bccd25022a075c2af8271088212fc289862f02fe0604b8d802d177a487c38b8d650de62cc42be865f0eaa231c3e088bd23be06fc2f0981f23ba360463a9719183d18be0eb855f022a09c4289921f1aca1bcc5de8441030212fc0bf92ad0ade349432f92df0c5e1c0ca2385e10e423602317cd65166215f40978cb12916046c46387c1031e06647b083851ec5174638a858d176a2da42a4c6f329bd144e289858d0b122ea2289cbbd0b1e353225fc9450b1a2962220c9470b1a296a1ebcdb52d810f5637292688563143428483172b6e0ac2138cbd104e213141498d8907aa1c0c18b95b70b02487c2aa850d0a120ac6a4282b087ab2f4413882931b122a2c5468351898a16044eb855502fe09ac31e864705df0bbc286850b0e161fea149c58b243e3582138cbd11aee1bcc5a381bf0afa09c465f811b031e1f0cb7b4271951a05fc5458181255a1c0c18b81e71aee2d1c2be8bd11b12162c6b08d8917a22d1c0df817f026e4b7c1388293070a0e4c7f48c3329ba39a416cc0a11a710a4e80790091fce40141da8599249e1a6c060853884e31c0c1b282711fce5514a2e4271870a407a0f3c7232a2d075e0be8114827b1bcc3a64115a1be34142af8d07027a160408a8b8b0b1a163c6788cdb31be1594666865f19ce1bcc2f04115a1be341409e858119ce1bcc666865f15fa15dc2af8d070e8e27641388703052633c438a84bd022a33e42d483db03ae4e2ca4f935d03ca08cc3aa88c31192215c9b593670f0a13c4a25830b0226045c2a48519069e0d94a6f85e1077a071c3bd41d78de663c208ad0df1a0a04f42bb8ccd0b02339c37998f10abe341c86f8d05027a15dc57e8ccd0b02339c1388703052633c42c487150cbe1d1c41f87ed26624b0c46181150a92145c2a581e729062fc405082d908c6117c31a83d32e7647c208ac7ed107e16dc25e83210de6197c4ee89d910ae512c27683d307aa0f5c08a811728a62fc405082d908c618d4317844123e209ec9b3822f03ae5e4c0f742d999b627744ec84992f56312c128827b32760b649a7429384e2437c682813d0b02339c3798ccd0cbe157c683870313be276c2ad84030bc21592138d0df1a0a04f42c08ce7199a2bf464999531186200c64986f328de5f220f3c5f70c1622c42b2409f8236654c46387c10326027404f818f1186215c462938b0de6197c1ed990d293e507c2798233084a079c25f84c102b21de209ed0df1a0a277c4ed855f1a0e0a4c66d858f0b122e2c6788ccd23b62bf431e857f027a0d4467385d104e10d46b8d91db0c8e192c31e84cb0aaa1c2c286835105df1554ae8925731ea14f40398482827b132c8ed971b13be276c17785550a261fec284813d0e1d1fee2aa84cb2ada01ec213925732721432289c5550996476c38184030a1255b42f2842f0a7a06a42cf42ef99f2132c4ef89db19ce5d8c1ed82ef06a31c8c95c42ef99ce2bf4649960932d10a4e86f8d050abe341c90f91ff19ce33c42c68b8b15fa15f41498271992658241384293a43e277c4ed971b243205ec8fe86e70dc61bac14981f906a263948fe84d30dba487cb8d89df2eb10a4e682921f19ce2bf42be89df13b65c6c90c91ff19e21c548fe86e719f20a4c1778bf107da3334b9a937685df339c57e857d0de6097cbd094df18950a4e6828cf90cb20c846738afd0afa074467887150de61b9c37186eb199a0b1433883db04de07d48618351051e0a4cc86910b1da208dc289809f0fb6537c3fd82eea1bf277c2af8d070b065c6c86f8cf10b1a16245c58cdb279a339c0bd921707964d1c67c83ed17e22bf466697352acf15ec9bbc3db32614d1e2c193c109a61b74b8d866b2eb1485e57e8ce71926582408d940719ce33e41f68ccd0af60f6c7e350df8b06157c68391ff23b6333466d858f17162bf486f8703027a1c143838c932a2a33e4673976307b615eccb450df8b06476c31e875a8abf523c2af83a90756312ca198565041e4edc682933d19b61a1c0d68afd21be22143be9221310a339a86fc71b30864b1467883f12f69289e37f860b26ed157e2af8b8b276e341499e8cdb0b1633c4666865f0e4e132c66d93b71a0a2e2ca1992fd2792485c2bb8c4b19ce2bf4b5380b50de606fc3aa88bd0f8a067c099853f0a8a1564204455fa67a523c51390df268e162c2af93b71b0d4d1e9db8bcea1bf523c9a383a716d20e141c5855f21be2ef2a87d2ad0e061bb426884c52b4600b286fc71d1552251c0c0894502fe4ab43a2871f12822ed4a1984bd329215f42d5820f2dda2de438195670dda48fc2b790dea68f523c1d3838527de5f7c2afc17f2866132c9a3813fa7fa157c09f4a2796362ea49db8d5f144e329c0df920d10461df4ca98d0e944f4edc6af83170e0628945138ba9074e0e140bf818127de4ab4cba86ed2a1e13142be8d42b2eb1c9cbefd2df300d543e5128181144e05fc95683170e062ea4b8f86ed25be35342b797dea077145c28d903a811b02b40588669011949ae22b84732a1d120e214926b0972120c3265697809e5a5acb9c20f308622148fa937aae5b19bc3b0428b81420a2c9d042b3a6325cb415957b58e4e132cbda8545036e54c2cb8c20b30b9) (ReplayFast.packedGroup 6 0x1d0c1708553041e16bc2d986190c820fa4373824d0c761af425b85b10b6a087c39b92cb219a52d46e392650e864d1c6b945538b5e16cc30c864107d21b9c126863b0d7a12dc2d885b5043e1cdc96590cd296a371c932874328ad0b866dc8df91bda37cc6fa8db7083a011c0aa84e518e6154c16f82e110d1371e2d8804b1506268caff820f14ca37e46e3851b1be952d6320824d0c761af425b86490b6216d410f82cd059e4b2ca5a94c183720ec2a5ac3a527b5522e32086490c760be416780ed0d7951be2d785b1086e584a9b9c24d0dc216bc2d886db27f64e049b95457a68e31caa25d4b530b655c24c2c983130a1fea9bbc77d0bd54dce320863b0d794cbe71b8dad1c5a4cbc9a3d5f91b85277632e89dca65f115468f52e58482087217fc06f00d60bfa6d2cdfd1bca09cc6d252d7906a0fe2961c6410c761ae295ac161039d49a640a85eaa42f50bcb829710a423632c2de52078cea19e46ae51f19bd638341398daca3af16bc2d890df80ee01d430e50cd8b6216ccca243eb88620faa861c69f1c19411e2d785b5050e403e1218202a00b1b8436d873a9f7b1cf421c93a49f7310e430e4faf9c26380c1db8ddc86a31a3c1a84f8585f2631a764c55b29853b166608b49023635e274dc63f0c8a1ae26dacdb51f0a06247304db5830e36d272ec0f52efd395e98e92af308936d60c58e869a631fa43fa4cb985c64412658d1c123a2448486791a51dca3d5c8e784730d3e09cc2534cada23a43341398ede994f18e4b704a8d807600e401e8f8d1d2a06148234a89807200f486798772241277e336860b2a312776379990c93b30b6c1748998900f155c39c47fb8c32186c03f477ba1260614a8a8fda89db1b6436e84ec8ef33d3c23c91ae8c5f470c8dc84711eb117ce027804b09965b4a2e8c44532c5173621f957a8abf1c8430585f28a8b1a4439297c2860b4bb41824441885610d424643ffae3648621fdc60d2d210f5e403832e87ab1984c9943518cd20bd49a286bd0166614a177c03d2cbd0ac6215951b0a6600a420342939d363ac411f821a84f7094499742718e2e4e720ebc661303e0b6c12892e511a6233c3f6877d04f606243a941158abe04540eb827105260ac46c3858d07ad0ac6158817d0a260d4417793c1243e160c1ea86dd09a257643b083ed0cde5cd41fd858d16aa624c5e143fb8af6455c6bd42b18b060ac21eac513243e0f52158c395286e05f4b0482b105de0d448eb83d59aca16345da43519552163459842ef9736163469242b196f21634658429384e2367c6c48b4702fa2f442c582931ac235dc2c193c10dba34e4b84940729820e546ca8c33246e32fa138c2711b3e1bf43918a8b151a132c2c191db0c8e515a138c4cb04e2160490f855502fa0bbc38182b085df275c323864b0c7a15542c084cb05dd09c62658351032a163c13884411abe0fec1ff8385071a15142e883ef0cda589c2e683d48ba30e140c084451aea34dc5a28a89099661e4b6585d12c1232f408d862f1b260f6c7d7462f8cda07dcb8345d18e0607d4c3d454586a2163c22083851a6e2d140ca8c312e6a02842a2870307a915166ba8b452c1232f408d8e5487ff0d440ca83fb23fe11146ba8b45099617441ff83d107de1514a20928f2c1232f434d811b037e3ddc2cc9245091d151669b8b45099630c4b9a80a10a8917460c08d37168a132c1f3862f18625cd42e880a10ce215162a287232f7915166ba8545168918be6ba8d37168a5104b048cbd023606fc7dc8f770b3259dc7dd84551cad17460c0817f1aea34dc5a28a8918625cd40508ec507b6364cc4a8545ac1261c465e444189964f042c18d431636343cb8d91db0af605fc31e8441070a0e5cc6b8c0a8883343c58d8d430ec25764381993d1aa60fb42208ca686a30f5c2c1835102fa5c6c8ed838515522e6c5da817f0c7a1d84aec8703327a2f0c1f68b7908830f6c08d8fae87af05f45e743518b06481c0be91db16f2251c4a28aa917362ed495a811b0af656fc1cb8e5d16a909c654393c11449075e08a855f03ae09c41eb844106a113b6025804f0a8912fe52186f3097d11062c7844107a912fe50392d714f10f56265818102fe1c8cbf3855b0096569ca99806d02c60fc4956873f0dda17dc18e83d529d65d446ac44418db21c0c220858113ae1554975870b0ff6521428544418e061bbc2c7874b097e11046568c9d31d6329c32f98df0e9a32e225fc58f16362c9c58698df313a197c3a68b3e88831bbc2c784411a86346cc6f865f0afe1d346b744418b1e62742208d0f31be34c437786ff26e634aa220c6ef097d0d461eb811503ae251c4a28aa917361104377870306a22de45da84bfb2a6230c40194ce88831c8c4a3817f128a06049568aa90996545ca23838b070e0d445bc96092eb62ed21eac31d24220f521ebc1d70abe04541388513243e18bc1eb84ed0a2605fc25f844103025c6c01687030b1a2ed4554857d255a2e6c2e8913d03f22d54b9a987b01420e1476445d18b1a2e6c5da993f0ba113b613883d70a26487c2b782710b1a110425f84ec8ba316345cd8703176a2aa42be874b1786527c0f2987b07120e4c2e886712f4113b65548bb50de615f45cd865f0eaa22f48ef818102fe4ab43819447258e1c845e443d78a26487c2c68bb5155215f425e86f30e2a05fc3a2812f16f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc717c55b0a7614fc8b591e52ba26052566c65b159938b69818afc9c4f389c8cd8471232d389e23c84732329387e6fd83d3268d385e2d885b32d7537c621b8df09c2b10549854df588324c2a6f9cdf31be9384e5908b2507ee2c4a708c421094a4d442a64e098a36153a6fac047008a37d26fdce2d1bf638b4845843326c9380e0a4950c8f331e640514dfd81ee073a6f8c5af0b621ad49d24def8a0a5aa26f6c69d0c3937ae07796b89bcf03bc0b781ce9bcb38fc8618e369bab1bc432c92109ba337546e7cdd10a2e14646e74dd19c5e148c6e8416182c259aa6e4c04b021237226eec6470dce49ea3d0c7a10145375e37086e70a83012c02785409b9b06240a581c89b9716c42d9995e9b9316d42d98039329d32de32d9202990f05b49fc4c5f81d2493a4eec16d2f3926160b697488b7303ac160963c87d706dca42435581fa4e8a170c049009a0b520bac5b902ea321c1f5835505c21b842d786db0e761cf412586190ad6261463e948b14e9261637086db05c21cec2fb8cff130a322462f994318e5261617086e10db61cf42b5873b049617dc31d83b919fe0faca4582f51cfa26145498a4d13ba284a643c2e108231b842d785b10db63ef439d43eb8b6216d411e821e82eb190432483eb1b9232dc0ba83b1082206e416744118822321a0bac17507d637241c28cb69b9317dc6434dc5b05226f26d7c0e92d7136961c2839c996f190432482cd0822389a61ec31117bf0954c4343eb86aa16bc320863b0b6a32dc5ef930f0d7245041f58e0897bf0d5465b8c3d0b6216d411182e10dd21b6c1a78da51b8a2f7c7018ded076a06c41ac8dc897bf2f7c6e289a1134645046d791f09b8b0b847184da597be26844d182e11bfa36948a08e311b5f059c07787fb258530f65ef85af18fa0b842da82071b9a30f265bccb706aa05d41708393187a0d9c1c28e12996f0d542dc8c890b5e31f432c86f1189e2f9618894168b7305d4b0885b9072a32dc5f283af22820c047014be5996e05d42dc839505c21b845f28daf08224ed26d7c6410c920b34a6082ce97cb584417086e117ca4ed265bc1750b720e54b0882e10dc21ba42d7863b0b6a1b6c3ad873b28021cf430d930f08220d3c0b5950b2cb2522c1d78e2a990f0b8480245b98b720b8470a4be5a3ae5d1a2dcce2b0b7226fe31d86db0eb516e61aa85b906ce0b8437086db137e30f44de8aef074a50049da873d16fa10440df85970dc21b6c39e8e312bea375c17c87fb06b205946e245b982ea58441cd44118b6216d41a6c241043d05d636d863b1c2e1d741708e110b720d9c17081751c22321c32086470c7626f499041758dd2384464385b10db660a41a5834d02ea48fc20845b98b72372c0db83b08b7336bc1708e110c921ba42d7863b0b6216d436d83591bde087c91f824121020d2c6f38e1f17ca32dc6608c970b725f426d7c2e106ce3842643c04b009a321a208d485190d0d562d885b50542088c6d783af1be2083c1708e1308220d541bc88190fda37746ce9611185e2d0c9158d349bbb16c42da82a1044636bc1d78df10b5e083c6c893bd082137361b381e91bc936be2d885b50542088c7198daf05420b842d88deb041e2a040ba83b5179a2d0c70981bf06b237746e681612e9136be15082e10b62411c6f5820f150205d41da8faf1c0649141538daea08f16c42da82a1044638ce6f883851bdd321e6e583591bdd10462b2820f189d0fae2d785b11906321c2fc8c7c85c30b8420883eb0ac64d9203ec07b00fa0dd21f5c3eb26c937ee2d785b32c3937e632c86f12d56510a6f9c5b10b6a5722541c51b2d25104654182e10c76104432086b9208e1adc07c82490dc255042d7936502e2154c53a4a8395060b849b24a8388220b84320863b150610d435b4a8382e237cc20882e10c8218ec2d885b50b661b6c35b86b90eba092407c821f2cb259341dc802d2d2e2a0c6fd85db1c6537ce1708e3e9bd72a0c10789a288231044af2833d1c4536e612497429b6f0cfcaf545539c7e38b42dd8dea882310442d885b50492087c17086e10dd216bc36d93650ad2156c9968e3f1c5a37ac6fd8e330bb616ec6c8441185c21b8432086490b5e18ec2d885b31c7e38b46f58e0d0b7629cc6ca8d910d3e0ba417193651c6e30ac63e81712a8247bc92c8dfb059e176cb018e3282eb05d40bc92ac85c3388c12682e12bbe0dd42d785b127f610dca0291d7261a1cdc373833f0e86104443c932e88230b84a0291d7049a577c9868375067e0cf419085af0b624fec21b84110e6e16d410f8deb0aa638dc7068db901ca38ec6fd8dc302aa0ba4113455385c250148eb824d2bbe4c3439b86e70e864d1c6bb42e18e6e0b84a3785530dc2190432386e70b62012c024804f150612442a08a33264a29922a9c5b10b6a093410f8dfb0aa637cc2d785b505c237e417a85b1049a087ca4586190e6e16cc6db967d268e17dc5258c191ada1fec6dd8373195d37e66f986190e6e16bc2d98db72cfa515a6f9c2e128de186439b824d0dc21b6c01d93810b49154e170946f0e6e154c6e3c0f50b4936de37385af0b66371a2a9c5b10c32093437385af0b6649942a98db71b8f0fa43a14db7841e35ca2a9c7370b5e16cc26a967d268d0b8630c87370b6216d4126821f0c821b9c2d7863b0b661af496584b707d24334a5a8dc724ca) (ReplayFast.packedGroup 6 0x5c9408a94969f8f079c34e939f12ae09c474e820b26d113664d682bd21c601b401d803f00de13648a1939f226e255c1ed99590af23f1c19283752269450e26c914309b2438c15e803b007e0f6c2bc8fc7228a4d464db811b122d451615e84d928de60f28a1c1e7134e3ef45035137a73e25727ecc6770d4513664d68fd909b226b4a8590e3226e2a1c3908695057a079c38b929b11a623449c5936b04e2082c2f8990f141944de7d489ad2a1625e415e90e30dee16a40f3874700da00ec01f806f06ea1c5c1868367253623449b398a1228913664d6950b21c616dc03780710c3a13644ba8fa914f913664d684d91fb3255c4dd8fa98cde63e226cd35103ce1c4c4d6950b057a438c37b803b1f522a1c4f186510bf20c3c36b950310e616f426e84d91fb13ea60f3867d135a438c0368039007a01bc1ba8fa90bf225e412e94ee9f5300ec89b83671f5144de15e803f06ce450c2739136a6a326b4a8590e3057a01b401d803f00de0ddc1ba95412a1a4d42aa0c03b007e2a1ca86c5f906ce450cbb39136aa174e7c4be94678cce63e24d6d0e3135a07a415e86f70b5201b40378375057a079c3a3803b007a00fc38b836728ce3e1c26e90aaa99f477c3ff49ad84de438c035806f135a0c244db82e9134e0af401f83db221d26b64d689bb0dfa199cc7c90e3057a079c036806f06ea533c4d992c711a64e2ca8585f726ba269aa85c68f0d6e16543a054cf8e42183472f49ada1c6197415e86f703ce01b403794cf136e0dd438b95a51d3a1a0c4d989a90c1a52dc4d389ad279e5072a67c2bd0dee50bca37c8bd23be4c36b7f81e6a1c70af40f3803d007e438c4d78705271e1bfc2ea8a89137626dc2fb89570de619dcad750e383ce00e401e946f21c625bc986825d0cee533c53894ef8cde537ea008298a99f3ef40f350e3857a1bec0f3803d007e1c1437f85d50c162a24871895d12ea25f42bc90cca8df079ca3794cf0e0a5c54a0254cf857a27fc485803b0072046c0508e60a987193c33389ff04de079c0358039007e01bc1848a6d0cee0ba435394c1a21e1154755549183ce00f401f87050dfe1754a0285f7246d51be01e803f23f6231443d946f29221bfc25fc4bf0bad5246a3781e72e2a29b225fc74b04de0af40f3803d007e19c425f86ff0baa15e42fb9237140d51be01f938f28dd12fe3a5826f057a13540f3803d007e19c437f85d50c1617dc25f92378cee4ac2544c03d007e2a2275cd491270a47b273fc2bd141a0f6c4be806b007200fc48d9237014226ec75c839f062e05f4c14894b249e06fc73f54b58cc64c4a15ec7670579522e390860d278d51be0f3866123f61bd446185e126d629a41389457841611d2a02c03f14e24e3c54350e3807a00fc986938f0bae19b44bc42bd857a079c01e803f14764e3c37f8a430baa175c2fb866d12ca3a5633b92b114934a7cb7f42bd857a1d9c5248e95280923fe2bf88fe9d2b27d447f81e731f2199c52186770cde259401c803d01423a540f4987521c5292615e87670aee510c2c18a48a8a31c843068738a80b17ac524540185ae548a15ec767117a477c0f387172532079c33986770d0619f45218a17147e11d430684af0d6e1afc31e82bd09254f1e38094a0a6d325e423a8974a1c726ac4e5936921c54e8e33285d2a61b4c344b753818e2e48929b4c9ab072a272a9a8c9db240625e28e2c4e52345143e01d803f0986155428750198b12406437786830cbe565a80cc581007600fc80c51a9807200fc77491a908aa4712997c03d007e1c2c33285d6a64b16a49b441e783ce1d9e2c08766a643197cc85530da73e29b22c2c03b007e1c1c26285850a214c2e32786590ca65fdc53652c3807600fc38198290dd6144280cc4c50a21079e9eb81e697cb1bcc80c4a8186661d720f3c1e715022f944c18dc58cde4a0a5f2ca4b12421c1453989bd246e2842540ca8112412a2637f94509503079c5258a910afa26f4a5888c3100653424a8c3db01423a8a0f3ca4b03ce2a2454886f3150229cc32c8951130647c45f289ea92a31bccbe889eb062e2542544c06b00de5dacc7c89830cce284449083090af62a220f3c1e70b062a42531c39521c5079e2bb8a4b0de62a045399443117a48540f3831728d627aa0f3c70302ea25444f597c703ce298a4a8c3211b8a0d94379817d124252544a852ad8e4e53ba93dc3f724f948464e7870513c5480e1cb90c2a3e30e4c8714bdf8cc22f7a3d0c08301a61e84c804a81807a00fc382938f2ea61bfc5488a8b15025fdc2ea86750cda17dcad78982912f16a444b87e704f147be37b93c6a3cb0f6c8f65197807600fc2aa850aa19b194c3a647058e0a638a861c25d0cde587a845c04d0092192c32182d4a103420449d8589126942062c6858f14351856381930d28a60c2433286153081411e21398c8a00b4a34a19840c8a0713dc28186ec9c671b7436c85812b5538be3818add0db21bf438086ff073a2bfc57a8af91c662bf4a9388c526624014580928d286638bc579856532422bda802ce3315fa1c0c56e86fd15fe3ef6a938faf917a38fe8ef96fe9c6738cc57984af0dfe2be437e8aff325e2c042f588bd23be1c0457a91711c5e2bdc2c687151536607cbd58ac89c5f1c0c36e86d91c5d38ce37f8af90e061bf457f992f160217ac45e91df0e022bd436e86d92556)) (q (ReplayFast.packedGroup 6 0x18408c899d0cce19cc341867d131a265c2d8979e91b31dc408c8061133a266433b880d12aa23841ca88d891c30464030899d0ee220344aa89990cee1c0c01d803d24162366c3a8988901b0464035806f07320c1cbc54771823201844ce8771023201ac038806f00da57c44c38061133a1c144c9803b007e046c7e483db13151dc62c2898e8ecf17dc2dd873f0a8e13ba315c6f330d5137608c92d512a90b9e183829880c313743b3806105ce47c418b982906ca18ac379861512c918aeabf806085cf18ac3b382e70af223fa173c62b05ce1bd4a2280608c571d9c03089f50de661ac47944dd8ece018408c84dd13160b944c744dd8ece018426e89cb0ee2143e379944489bb018432989ac85cf1d9c03089ab05cb1bccc4141c58efa5612030c061023226644818a43038a296428791970e1615dc53699092885071603089031486137438a921f203228920afc5770ea5018601f938f02be238426e811900c2261c4aa899303d204644aa874b007200f447283a31d19018647081c500c225ba0e2c15f12060184488990923f5057e470811900260714172815f12a90b9647084dd0026071432f868500c225bc4e782510f0d0186c8485ea802701840098011002e4cbcc4b41c5862e60a41b284dd12060464017892511b225544c7899311ca20342f588c90f0a231441f857f01421bc432f981324d20ef4315868305ce0b940e28463320a1192492c31730520d9426e892512de242c46080a10d865e5a492c685062e60a41b284dd0cbe240c3788e9d24d2569416d871512ca25d4adb896891c300ec01e88e10e0624941c9920a924b238401f945309ba197c08c89251312273c34286f12849249601f945309ba197c08c89ad29fe264a470c903124a2384342991509b9249637886f51221238626e865f120604644c3898f0dea4cbc4c985eb0bc222f44cb91df242a16c440692990d062634aaf92e31311203608c803b007e1c54b17899089bb240c49284dd140e23844d3895d13ea4cbc4ff86590232262c3428039007a5c0c4e1826129bd0fee34483fa89bb249408c803d007e281c4708495131627fc4ae86f10cb213741c9880d138526b612c996e924b240c4928a0713ea4cbc08c89ad062e60a41b2898b13fe0b6c93449ad9386198412a996f0232262a0afc99313121bc40af4925920604645038925131e26ac34282db2a4524964d3932f02321bd44928993285e07a449ec8c3125b200ca7c49258dea4cbc90b89fe922326ac99789ae9207046448189990de64b54467877d3036245a481c9030de604640378015043611d44cb803f271e4eac4c94903807e4b54467877d307a4e3c2f589fe91db083c13848e18cd22572314c03f271e11d453444bf8de6628a15ec30d2649079e1ed85791d71064637f85d48233079c08c8191273e47c425f82bd150e278c2ded6b32dfd0af608c819123e24e7c38182bd03ce1bcc98585bd2e1e276a2dec1e7057a3ebc26c44dd807600f4bc5834905ae0d9493444d98de6561225fc19102320e64861419189b2046415e81e703221bdc37984bf2422298c18b9405305213061b28614897f079cc3a97250cee1a0c33e889f280a5244a618a1f14da29a4306939283231364260830b02320c5c0c88705057a079c25f9875139e137447644bf8616046418b819103ce19dc33e84bf062e276c2de89d2897f079c34186770616046418b8191057a48b425f85bd0c52296225fc1e70cfa1c1415e8a69140612fc48846298dd616f4c6e8a248b7b1b9438186670c1a2a049da419183220af40f389e330ea48b433b86830cfa297c5438a2b230229f2260c1e709b2064408c8703057a130448d8a6311da61d4188867d245a2444a498902898313640c884c10b791856174934b2dfd16f626c81190e0601b40358061007200f401f806f141a39fc0508a71280a175430a82e91d5513060f382bd023260a41b284c10e0a298c4e784dd897e270a260c71704aa18c4c3a93a106225c94a9a92250d06205c99a922d104213049b588d7077a0d7cb23889c897f00e401f83db01423b520c8d42f117a477c330874b0232079c38b97d12afe1da4c0985e1022a1a0c25f84dd062e06448c089c889bb1c8c38195170c760ee225fc1e70e2e604c314862b2fa255fca1788bd23be1da408a86610bc2231443d84bf11921e14461936b107e046447081e70e2e1da42de820b08ea1594529973709b9238615e81e70e8e0c2c18b9367097a27322dec1e70e2e046415e982906ca0ef41b0819909ba273c4e689c30a32507226ec661057a05f446e893d125a15f498944bf82321c0c01e803f271e12fa26cc11903ce13644be82bd0de6628c4ac831730520d94470817d292a249226cc1e702321c5c15e874700d600ec01f80710e961c14531896f12b216a437b83110b06542c4bc86512dfe234c468883f26ce12f44b491ff12ba258425c83db093a5ebc26d8fc4823326b426c8fc70232160c4be41199f8e26b4871806d00de0dd47d5930d11a62344467938b10064dac8fa81191376480ca3589a48233079c38b86510cee0af437b85a90e8e0a8401c803d007e0c341b3827132220cac26e8119215616f475685ff01ba548a7d5d39f057a00ec4db8367122e046c7d54fc789b215dc4d682bd21c61bdc0f386592886230c45e936b23be3f1cb7f81e70e2e) (q (ReplayFast.packedGroup 6 0x644227970313b60ea48c348e183ce1374543865f089e1bd403580710da212e40c880110232032c01c803d007e37a485f8f211d2202d422d8945278622f4acc89db075242da446c06b00e2079c36884b9093a079c08c806b00de0c1c171911c8547195422787450dea0a8c2b945ef807200fc7a3845b1c910a8e24e86550d0e10fc035807103ce1b4425c819100220464065801500de231445e884510f61a9c35085f7111a11f46d883f130b217bc151821d1e45223624e86550232005403782a5054e616410d8df6908f1bd4c3f46d1a67a064601781e71516137454881191342113ca9388c510f65b0c2fb806b00de0c1c01e803f0da2064453946d1805e04644d084dd1522549c462887b2d860b8c31bc03d007e1572227c119130e113c01789bd0c6e01bc00a821b0d2e079c4db82e309ba26ec38f92d9134a4ef43d589af2ebe26ca31bc9a9002201ac08c80cb03ce26dc4c382e300de0c1c01789bd002e01c47999433224611e42049114889f079c4db8119130e0b8c035806f060e004403880c7125218dc4d480b5089d18de01789bd251a00bc38f89bc889f269c25c849d1e5d079e31b84dd03ce26ec3a28119130e00fc9c7860d135e0ee44d986f10cd21ac434089a712ae094416d97970da2113c887463789ba079c31b8119130e0ee433482ff12ae0b6c892463783ce04644c384dd007a00fc2fb8637135e0ee433482ff12ae0b6c2ae4637807a00fc9d141e789ba046401f938f03ce267453886f9077219a44be971103d224b43f541e7805e18dc9cb8a4b142200bc037806d00d601c401f938f14ea13740f389830cd20ee231bc03f007658bc380938f005e0464036806b002a005c037807104360dd423a840b108e18dc4468a748c6f01bc26e871f0772397c33485f700de046400a821b0d3a23846d486370c5123860378119002a086c31b9368908f01bc08c8015043611d401f938f09ba00f44c98997108e0ee4334895491b304644aa87ab12e9225e08c89d905c62552413c21b21290b9e08c806b007200f403786450d160b9a406c75b0cde0e6a3d5c25927311d9e37c94a489bb1dc426e4705841e610a2c2ce271e8e3d242378f4489bb1d9c2c28705005e01ac00b806f00e2137452589f514861c7c9469433142e12e451f84090c3a12742fc8ec9235a0fdc51a44dd8b0600bc08c93b713422a2c3b38a110dfa01ac037875b0cde260c18182dd09ba24823b3c705005e01bc036806b00e24edc53a44dd807200fc4a8426d8d1a12bcac740619f2e3a840c29056805f0464035806f005e0c1c3d5870504da1a143b382e300c2096426e880d2a0e0efc1dd882711b226ba413c26d00c20964342811900d601bc01783072652227c01e876705c600fc328855d2ec11376030837704da1d9c171811900d601bc01783070f561c143428763007a00fc1d790a321fe137444f882730ea25ba413c6510b765d8226ec06104da1a148ef963709b90186136876705c60464035806f005e0c1c3d5868500c21d8c01e803f104e298c406921112b20ebc85190ff25aa16ecad8482784da1d9c171811900d601bc01783070d0a209cbc5952311c1209e413826d0ece0b8c342952312ad209e3b3865704da0944171811900d601bc01783070d0a1d1c01c803d007e209c8508e9f21f237fc44b81e90b765ccc22789a6912f1eac3b387052e2a26ba413c26d0ece0464035806f005e0c1c03088e1104e225c90848e184da1d9c08c806b00de00bc18389a5112f0e1465c48278ece09b4171811900d601bc0178307007a00fc2ae8da88ecf0464035806f005e0c1c3d5870504da1a143a38039007a00fc536876713b6298c95989b712f2094432e81e913b23a248528897089e281a3b3c7ab0e0a00bc53686fd04da00ec01f8827136e1be445a830f1032205c091938b10ae200c36687110e2a296448b962f14864d44a66832f06ca1d9c9ae8a06904f1eac017826d0d0a2034c3a89788fbb19443429315253e4b1a3d5c7ab005e0464035803d00de1f7418390a88fbb01840178a8705c609b23d5c061005e2a1c13682e300c200bc543811900d600ec01e803f00de0c1c7ce87dd13761eac192897d07762a244138a7110f619442ae8fd88fbb0464035806f005e0c1c01d826d00c22a1c65c8763007a1c0c9d683ae8f5701840178a8704da1a143a3811900d600e401f806f04de094432b81e9060629c48878eab1c161bfc1ec88a1141a113c44c43d9807a00fcbfb85d50c9e5caa13ac4572211048e1879500805f09b447988e104a21a1416d8717303e234c3fc82ad2fae09ec46b878504de046417f803b007200bc01e803f21523e748878eab1c1623041df823104ea034c0418153030a479c22780a50f2e1eac3ee878d02460f64b1948f391c209b416d868500c223cc38988ff0cce1c14137811905fe00f4ac390a903d229a247fc69d14fa501423a971104161f9c8a4885c91e709b4470826f02320bfc16d869d00c22304c0f88d311ae1fb43c29711077e501438288d991b2242a472c6670dfa1d72470c26d0d0a01843b8897d0cd246ec136868500c200e401e89e304c247c414c94011375236601d81bd076e2a341928f9c8ee3199c941426d80c204644ce877111b223841cc826d12a9238633394ae84db018408c899d0ee223641378011002a0e544c4826d30ea) (ReplayFast.packedGroup 6 0x8a4021814f084a17fc3fe421182d6140ca96400f808a003c10843f98f4a20bc05c800b07f1174e01880df0f15153e0cd81c88193122406443c387860f9a27bc14f0a9d13ce542866f12ed13ae2618723271913762ee939108f5125600886e30e725afc126943c88a31314c79850c889f004491886b523a90f6620d842323310f5601980311ca10ee60b584f72a590ede33c887b108a1274a1542ff887e19e423d42e78b3a03dcb5c42a38e461c0440341e79f6e061476141918e060e4c1a5415fa0f604661db912e80e3229438198fa80df06dc9ff406d829e04e2035d1212dba3b9201fc4f30d8e13aa01ec267059900ee008807f2692092c39d4039802203e491893490e7500be33286132a31005e008804b27050056299951b0052102a009c6390c8a0a72008c011002e1c0c08c803d007e004c4c48015132612542ea94530cca00e44aa89992742182c40c899710f619d41ec40158022046400989890622064432c86f1282d004e035801500261c7c00882e72866256401c88d8802b00bc08c81910026004400a806f0076273c378821b00d6276c33d95af0bee4254151406ba72e004a01dc02f04a20b6c0c88119002a01bc01d806b0bd629b410d87ab0c5101ae00b88bd119248543c2837f07760c2c1b29828807709440c88661002e00ecab9857306ca22f4c14921506160dfa01dc02f0322198400b86c90de61bc41bc939514764cd41b288c902be4b0a017c02f007a00fc00b87030baa17dc24a866504a20b6c0c8866100221d144ed89c30cf60f64ad788a10d8a1df43f483d508a21d4a017c191005e5f4401e803f002e1c0c2ea85f7092a199436483791032182c998881314f100be01e803f002e1c0c2ea85f705b601b40c840138022064400b8703005e046401e803f134227ac035898305b600ec53980130baa2a2c2fb806d8cf60f64ad788a10d92634a035c02f002e01b4035803f00de01c4a298a7500770644008802f13d604649de89a08023064400b8703007600f49058393005e00444c18661124204644d08a110afe48ac3f680c7918a1d4a01cc11913b2225c4bc4011802e1c0c01d803d24160e4c0088119018e255401c89d8818f004400b8703007600f4905839305c60b6c4bc8039870a4b9a008c71f02fa4cf400b806b00da1c0c01d803d2416073c08c839305fe00e400881e7002e0464381803b007a482c1c982ff0072031c1c28ea0818f06141c28f96802301b400b806b0e0600ec01e920b00220464063839305fe01bc03895f111ba23e405a83851e51079e73b8f711bb2062ca23856f20b5064600b870309ba00bc08c803b007200f4548899d141a0ee40c8920b072625f448d866304a20b6c050922b1b42368c3f398591456079c38f92d883cf1374506801703221c0c01d803d24160e4c4be891b014204644ce82db077201b403580391296073c0df8e768323079c26e89e300de046400a821b133a00bc54887ab14fa4254305847503222a1a0f3c4dd0232267417182db150e079c4be43b9802e0ee426e803f28a6064454381e78cd2079a1dcc11905fd0c9e12897870e9e4dea0f3c4dd0771064626e8119133a0b8c34e811900d601bc18384dd005e2a44538869d00de01c40c8861d0d22137401793af1521064626e806f0232005410d899d005e2a4484a8a7d0bf2083c8694017864e17dc00b8191007a00fc0f389ff0baa174c36c92c883cf005c0f38a070232262c171832700d601bc1838636864f079c00b8a07064e005c22784dd141a17be6809526864f046400b898a8547274c2fc89ce85271bd4c47401783ce04640358039007e01bc1498017060e530200bc6d1002e079c51282930232263403580710972064403782dd0d3e25848d4943305450a4e368801703ce289408c898d05c601ac0f3811900de0c1c36881e700d601c425c911c802f0a4c08c81e7133219e422784dd133a1bd424e80172d8e2552151ca890c39005e0c880170232079c1498999093a19e426e899d0cbe113c00a806f0546231443d86a10bee209a151c65f2a49005e08c81e70526266424e867909ba267432f844f0dea01ac03886d1097200440658039002a005c01f806f043a10244cb8585054617bc23c8edd21da116c19345ef8232079c1498999093a19e426e899d0cbe113c37a806b00e21b4425c8011019617bc79183278eaa176cace42a389ba04644ce865f0dea00e401e8ed7218e116c3aa88c510f62a2435085bb13250a4e14982a2860711e488842938cc6094421f8191089e079c26e8293093a2a1c3a291fb118a5e8ca198a78852701ac0f3811900de223418180710da212e400880cb089e00e419382dd11c209cc1498e48864f198c128806b03ce0464037888d06061a1c21f80710da212e422784dd007600f47038f9b214e381419388992f02228446286a70ae62a1a151c88d03ce13744bc82a312f90a4e08c803b0072005401e8e5b1d223a9c19282a705250b9e3b7863905cd223644681e711e61374543865f0322113c01c803f2e06276c47f80b508e625141d48ecb08aa45ea47fc01100d6046436880cb03ce01bc47f8307070a5e2a47fc039007e3cf422a8e4691e7079c446844f00d601c436884b900220464065806d007601bc47088f31dde0c941ba8f3491e722340f380b5128a079c26e8a870cbe01ac03886d10972)))) (q (q (ReplayFast.packedGroup 6 0xd40198367061a1bec1964a17932a1c8c50b8a85230a4f1c3a0884314de291c1b286ef0e0626e401a8033061a0cb44028a21a716287ea4f8a0a942f265419785f914de1bfc4214a0d941628060188037087e195424e846092e72654514832f006a00dc5008a8512e629bc3288a170b8125ce1978a29132a25cc500c8db140229bc37f89eb10862a3c4be8a5c9403285c5004995932a29bc2fb8a29065e283450bc877109e22e452e867f0e3617741f88050941b17dc500c035006e170432d8a0a9363072c0e6807e932b17dc309897392e62a124bec97d117125ce37f8a29065e26544a48973151e1c7c0be95370e7a27844cd836506224cca4b9c32f12e628a24cac8bb13364f5c5478973a9d60fc41fb805114b922ee17188ba90d319f41fb858923d51b362c68137259e2e22278c64313ad0ae6c5796de80af17dc2ee40558c260ae2029d339097a5fb41ad852e80a31c8ca99400580a2014c02b8055006e00ccc8184f10aa21b344348837000a12a42fc85dc8a3b145c28e84ee927f00dc01985470ab613bc25e8a5c921f1bdcb1243d7806a00dc2fc85c0865f00d41978a7b121e160c500940731f2299c31e866f12e61dfc4eb8a3c865f0f5c4b98661132a15cc462883f065e288449f8a11140124fe49f890e932b0f5c4b9890f0cc200c401a89b10aca095413e87ed118a26524d8c6f513621bcc51e83d712e6243c330832f144200dc6fd8317114a29444a0871f14fe4aac467877d132b1d4c49fc57f14011efe0638a1087af28041eb8565127a299c3de89b10dea0cbc510865f0ae6231441f8a0d14211ef63368261072607fcb1343d7865e28841eb89950d0e09643de86c50d920dfc50b88188f7b0f5c4ca87bd136209641978a210d0e24fcbf587bf118a285e4858a008f7f24f453381ff2b0a1efa49fc93d14ce1ef44d894830bee07fc40c887b2d861efe0178a768f7b00d401986f5116a0c3cb0343d7806a00cc3df85650f7a26c437a830f07ae287a3dec7bf0aca24f4533945303fe19b412e80371bf600d4019890f0f7a24fc50b970d05ea1a3cc76844b05322804aa682d12ed21604a7d857f035a167c9338f8a942f0cbc4878a21006e29dc3298a010afe031c479493d8cb217ac3e1d385142d1ef60188033037e06360c687bd0f86485446488cc8f7f0cbc5108031006624f44d883932e520c5c9f9893f14fe516446787bf121e06fc0c6493d806a1bd449e8a1f8dea15cc32f8a00942300c401b906c941b15fc48740c7907e031a197c32f243e28f2197c4451402197c5068a770d1a00c401a8037006613543798a110eaa2314461938b107e1fb442b88030b86117c23284f114ce126431a86d504fa0cbc4b989b1091a59d4a294a17806a00dc37885c2942315f44874a0d921e28043298031006615fc503c7530327231c3e0819280e3058c0d88070802300449b947fb80221fea501c0112a1d27fe00892b893eb0044b4b43ff80220ffa4f5c0111995278e008933693b70044a4d44038022100a4ecc0112495274e0089218939f0044b8e49cd80224be24e5c0112e3d27260089370938700449ac49bd80224b324ddc0112d9926de00896ca936700449a449af80225912135c01104d526ae0088e389353004487349a780223f024d2c0111cf92686008935e91570044455499d8022478a4ccc01125b5265e0089258805b0044016407f802201fa4c8c14f1c11263e38181ad131e5ae4b5481672e9201dc03a80e901ee158cabb86bf1312183435e863f1322087c16793af076909d64cb827522321154885427588b609d24cbcea91d4e114c751499388aa39ba4c8c02b07d21604a13498f835a263c07480f513221c7c390898907620ed41c68385213a48fc1674991835a26441c29303076126464c780ef01ea03dc07481ad131226441da83b12df20e3484e82cf24c241d491f4991835a26243b7498fa72e06b44c783b113ba24a24c7c703035a493c1c281cf0ad64ec439e498d841e260a131c29b04c609840c1498b9d8609cc85a49898d165fd24c3c1b72fcd260ec21897da55e4aaa4bcc22128ca09043a049778ab616724bac5a90df20c34456496f8dce1b8c36e986e8f03072c518462d8c4e18b43c0875492d31344265840e843b1a64348821c92cb11cc0ce84a523d259a24b0c65f2add237602388dc8da31b443cd495d8cc230f24acc16b2a590a4e187829292af036c6e64227806a089a4aac65b2fb9254637993be92971c0cb9f49118ca224423a7c0970e9d0bfe24e82fe928b1964a7f44f589ea0b1208ec1490239032607680c883230c5c0c8401588560052496c0d3320124a6381945c924b1c0ca23434b8e060d2a490c1ab2489246e0b4816b0e81245e37b9722922319d498a47298e524faa485c7452f9d240e381987a91ff1c54a1644f58dba13d247cc57d283d23ce32a97ae91c3004421c824b26bd047607e811c85130a24b6e48dd81c638523dbc19d029203f429183f90f6d23663be91f5061e5494313837e914b1c8ca5d4899b2124f0a44bc71530412236008980c905f1bf43b048278c7218f42484807826e1fa61fb90288fcf013c025853c8f4b39ac22b90208f1740a4238902e8e9f004413496ca8da30044347923f0e421834af195c324c21c0c99b463782d654ba314c39f07460e1c1a7c703069d17fe008966e8a07) (q (ReplayFast.packedGroup 6 0x158c2c084c528c21c04a13921f0bca014401b80c7065e24f428e818d08a2245228ec5810ac61314a30921f006a28741fb85c121960d1c8b1418d8ac6160426294610e02509c90f85e500a200dc063818d08a355dc2e0418d8bca1d2c1978031144628141fb857f0a3a3b62063ca57127a293c01786132aee246c2798740806f158c2c08701284e487c2f280510ca600dc4808a1913ee15fc0638a00806f158c2c08701284e487c2f284c5065e00dc6fd8451031a1efc38f892531cd1efe2c08563098a51843809427243e17940288141065e19d43e187bf1bd60604a7d85a68f7f487c2f2832f00621efc1a387ef07ee3aea3f7c8f7145e24cc0df87cc8f8716042b184c528c201440a081250f861fae04581828f8700c43df834707623ada3dfc031006a3a3c749851b1cc906362b185810e02509c90f89d702fa190c9d7818d039a48820c6c7190cea1a7401895130d16167c0de818d0f7e0fdc2c48eda8f7f23dc4e389f10eff15fc196418d806200cc48f818d13d11a2e21784b888a31a742c08563098a518490f870108a2495c2e1d8d90b3d17062c083d689e709141ba43d78e02158c2289220865b4a6446791f50efa1d443649200832700140c9832d0afa15fc4f9432d91fa15e44784193800a0cbc0c988fd065a23dc99e891f0e2619f4acf94b0865b1bcc478865f14224aa43aa4193800a064c1968a4107ae285427989f28a3b0cbc01a80330a2a0fdc97090c91f96457c1488347074513ce32f87be87af00d401b80551bf228e2196c0310066194c5034193806200cc0c9988484fb19643e19442800b0cbc002827d065a00d401b8033250618f433786670cd613cc4ad896d0dee527c2fc887710fe160c9db91db23be213c42c898112ce4c7428e88b0865b09f41968dc512c50cb62c382d324f2501c33784f312da256c196887710fe477c4208a0112be4cf4b7f898084fb1dc42e1868b0cc60f5c37e8031006a4f7c3bf8a4114d6161cb1d85c110fe22043f8827d0c6a21043318037006228d423045c1806a00dc8f685c1136a17dc39c8741067e54e23bfc031006a0ba413b87eb0fde21cc420832d140228e490f8a1c8d1700c401a89f3140a161c1748277280e1fac4fe88730659170e3b88031006a00dc2e18a0505d209dc3f588730b06285ca0389fc8b8700c401a85c3293e1dfc44087f104ee0ba448a45c38b06501c1378031121215ecb9a8ee489df1a3cb3343d78ac613bc1eb877114810f5e1eb93df147113be2ad8547006a00dc019868b0dee19742e1887f10822164277803f097612f42bb89f728ce47f452b8a0114311a2e2b193df2ffa151c01a8037006627f434594670aee00fc484885724391a2e01b8a6b05d2443c0188035006e4314b778ed4800b0cbc46d80050a8e158c2ad8a4714ba1c644028a850d1625ec41e886914de015433289eb14522a3c1fb858924fa218446a86130d6e534c347899a90d3158c5238035006e1bdc32e85c3278a24fa41ec55b14ba1c642b18a470a8e00c401b8499095e282c5149397087e198c1fb8a8f08c2162441e933924f91a2e197855b14ba1c642b4856b11b619a44ac8a29081a0fdc43495e3133625cc4d282fb0d721afc345849914162a3c21f85890eda444c153898292e712dc17e86be90d3236c2b589591452158c523855b14ba12f42a385f70c361fec434899d2bee1a2c54749598cd222243fd9392900b158c523855b14ba12f42b4856b0a8e0cbc01b8dfb006a00cc402897b12e6234c468938b10ae285c2778a6f0df626e4a4181ff0e5625647c649738ab629742b18a470a8e0cbc50f883d141a25cc5144a1f897a00dc019887310ae4a2450b84ef14de1bec4b989b914526574a4148058d3a291c52e84bd065e1c6401b8dfb006609bc1748805145210341fb89950fd6215c99c84ef24fa1bbc2c48a25151e0c0438f81051f3126561748031006a09da402c2e9006200d44ca8972800b0cbc4028005243e291a4cac8d30fda09da1ebc32d2ac25632196c65107ad001699e8a8f11b626541968a6f000a287c54284af111219a42d2939325961fec17a81cb3149287e01b8a1710ee477c963400594de1bdc01a803712f619742e1887311460014ac68a84800b29bc37b8037006a25ec32e85c310fe21644208877109e297499e8a8f0cfa11a425789770aee282c00297b2865b265452e872309aa00dc6fd86ff12e62344467880323ea0cb44dc8a1f12f64e84aa889e0943f1c8ca4194530c2e4de24cad33d151e19f401b897311a6233c9c587ed266221ec4ca8a85142e29bc50f85f7256225ec33680371bf6204cc1f899a943f12f499e8a8f0e261d1c2d58031006a64444dc948312f60ba413b4a178dee55724cac03500aa287c5374973a67a4b1c5474805865e28a44ca8973142e29745158a6f0bf22a1451d8a4714422014469832d255626e454787031461288601a8a20947728ac5378031006e528c547898d2556266c46995e3107e25ec505865d087e28442308577146b12642ce4a2b87ee19fc5158a472946282c547843f0b122634955899b11a620fc4228a0108f62a1424c8665312128ae37f8a2b25562a3c518c71f0e7128ae25e83f70e32234c46888cf2662200c99c91f5250e083c4cd832d1372520c4bd93a113c22894297813702fa2522512c5890b162a3ca9b8948865b) (ReplayFast.packedGroup 6 0x2a260aa81491fe105660a581591ecd2a1e0238df4950b0b243cd4a818cda29fe37f92088f6b22cc3da951e94fb1354b3a4a7b808a01047844a79845a08e48254a77a0a208ac83241b1836256ca53ac2392fc129ce11e821a94e312f4366c7150d99117e04d845e8f6f11e43db479d9cea398c1ac8e7889af3d747f08fe52d9e3f8a0d9c1b329b1001e26b84e5000e00343ce4a6f882a11bc3db4a6d89ce116c0c58b0494d71ac43378308909711e44254a6994d229ac77284531da929ae22a8457234929a68cf8edf08b647024e7c62f08e611bc7a649bd8eee2aec4de8abf156665cc557498b931643f24ded28d156d0aae18b82ab15fe26f4bb58b0115661c5c4e7877115f9273e57886eb2536234c43d8ff727822bca4dec31705564edc57f42ab862e0aac580871711de273c45e91df2536607c44e9299258e2bf456486830aca2bcc4de84af28724bb457b858d1535273e18b8af10cbe1d4c18b88ef06320c6c3758577139d0aae18b86e505564a3457942ab8dca0aacca38ac885570c5c3728e2d062e0c64a198565041e1c6c15082230d0e11a434e865305c643cc86a830114d243ac23784792ff24a741554a698aca0fc42f292c528a64a24c8b8af88567083c2c583f70565299ecab802c86ff0954330995b06fd298e9e085832d69278e37f89e294bf0ba45eb4a5d8caa21ec41f845d27c21a8252cc6fb298d20f6390883c94af16842ce8a5382da03dc2ff4a5184ba16bc336864c86731c0c19c4a4f8d2a529a525d47f25a90ace05a868726320acc407863526a9291e0a7851b0aa1212e06987b68003114c20d80df094a2134425882b0f2a0004b2b4a4383b60802520c0332c31172607c86b52c510afe0ec82bf08661724930956d0501225e18786f5112d28fe381944e947b1a54baf43bda6860ef40a581590a5128e625e8a38910f17dc8f7427983d209e4443949e94774fc48fb8b88947315ec8f74a35897a1c74a434a318dee1bec57341e183c2087a48fc07b0252247a013c027025128be075807e945719dcc544a298b061682512c04d048201fa511c7210e792886823982f07dd287e33d86790cea319250ec4b1095a01fa50cc63d0c7201240278496939b2734834487d9d823ed40c2906e8ecf1d9c43e91ec942f127466345bb8b76101250ac72325d5284639198110e710b8631f863905c12836059876c940f13ecbfe49cb87b63de24c0d17b231e16ec85d4971841e311a452c5bb083e181a3fbc30d192d0b1e16384850c991d864ce86be880b2ff43b08c2912e22f8c37a898117da05f45a98abd0fee30ac32f99530afe229445e874d1836477c6129459080a30224b8cbfd0e0626045f68971114a306c39189ca914b26045f6817d16a62af43b08c290fee30ac2bf865f29c51d86452898117da0e143fb8c2b140e2f8c38185830ec218f40be91db157a2d4c60d8a0b837e5ab2503c583157a281c609811b064226045f688a5070a58247d9857b17f9281e452898117da0e14b1d4a058e2a525a4fec68d0a7126d6467877d310926064da8583130126d661489b518261bcc3fb98a3185526d64fe89b516a527fe37a98a293fb1fdc0ca8377076222924e6d9651f5926e618c8202914b229461389b9139a0e8c8aa49cd914a1dc461349b993721fdc6158717157a0c5c38187f7185625c43b88c291c5627f4609897b0cfa1a146128bdb08ea1c8410c89cc93fb1dc461489fd0b0246324fec57f17f926e63b8920e914b1fdc61587172536233c8fa877d137230a44528b5302fa23345f648a5957a1fdc61587172536233c3be952717c63d445f683170cee25c431581bf1826223445287cd183526e63fb8c2b0e2e4a6c46791f511a227f44dc8be324de51ac5f649b996a64dac3fb8c2b0e2e52fc4dc81332fce306a4fecbfd136a304c55e857b0b0646324b9c4cb3071033e06780cd004601d410d47f7a86630943b1939727ae4cf46138bdb18120b8c4f98bed02fa2d4c05a88bb0e36083c15585f70fee528c9448c13250e25cc60d49f385c61eaa4dad43713e630ac6148bfd136a1b2c0be8bec93e730a43a284c502fa2fb45fe865f0b0247f42ba8c09087a2af41cf857f1c3251ac8a7881907562f6c12c97ca93e30c3c1bf49e9889227fa4b9cc2b277230244b98bdb2b06309c9db92fd17fa30a42bb89c7893a1bcc4b049b9826e52fa4dac57f1579266e376850907a637ea4c0d467184e4edc2de8c2a92f7567cc424973a79230aa4b6c07306e9258e7da832521651fc633b825505d258dc3f89505113e5a12365c71706225c94b7886ca92bf1bec187922c8f0f09543c3495ba0621154739493f848e09341a7493d8cc64a5a48fd8b90a19245607997689213195443d9685112523f60a7855126fe01b23ced67308aa1e7247bcbd517ee02d45a648f184aa62ec40c927e91b70ba416d8c5a910316bc37f86ec90ff1a74ac44873870a4632434c66d2a31216623980ba909f1c8430586ff0e7521068bc90b90b76462a41ec6fd0c1a49dcadc97c3276a1ce421a81710071201639083fb0c1a0fc439c85470a4d1fc612a867705d260dcba044b3896657f23f7c24b047a44e23e1c653320e1d4a3dfc3e3024a00b228ec6130d6d1146391855b23090cbe380856303271c7c39e418d8c26520a01bc37124c900160c980370009031e07984b8806f))) (q (ReplayFast.packedGroup 6 0x164c0f890d08bdf3adc87544d79f0e0614745436f9d5e06147d04263a11a1e746d8826306de053465c85ef082a1e243ed81f109ae3dbc822884b1e0d17be82783591fd90dbe118822b207d098e2f7841520c107ee05393af0c8a18e438f94330d3a098c2b481fb276e0e7a0fdc70305320cf40fd81ff0c3a1cea131c385291d08760dc93ee82a7396c0a98b4a81c303846044153843a3c3a073c431286a281c7d386ff01cd029ea478263112a054c72a856328660014a47871f14ee029cc73421d9e723bdc43e40a7a75e191434e93d7060218e414e8243043a1c7ca4786412a520dbc13794c90b72165447b9433071656ec9fc856f215a2204760814d014e079c54b4a77a76e36921b7d435140e3e9c1b788812d4e0e0cb134153a67a2254a4782631caa158ca198df702a517be83190611e1a3f947b9884b1cf10dbea7b85ee82a750cc002948f0d3a4f5ca6493f9060248f41d485950b724ebc32086450c721c7c9db81ad029a09bc61481950082369414e856f02ee077444090ad2ffa029c0f381531c5a0dbc89540a798523a1c53b8795211a420c0538f1e912b523c13193d7267a1a7444a875d11ef05bcba44895835a1d76a94991d0b450c7e465831f2ef2066471c431f863e066c0cc81871dd50c7ebba818b2eed09d62bf857d1725098ea4793af0c82191431c94330e3e1a7413a84390e62044444a82630eba0e141cd8299048e18740fb831f31f922569d7863931f2098e13a873704c6523c6d2909a8bdf281c37f8e490e7509d69d786450c72523c38f82750dfa1d749da838502e222541cd427584c6523c9d786450c724f5c6d2829b04ea16547358ebb0bde38ac1d645ef82fa2f6a13ad48f1b4a098c99e869d0ad215ac2d184b900ea5a1a131c56311ee165c38f93af0c821cc4088933d276e523c72a863927ae17dcb57859b035a3694131971b1f4e601c5a58275173a2dbc2f78b5e91ef4cf42cd96af276e05bca4781ad0ac64ebc322863927ae073c6d2859700ea0a6c7138a7f041223da724c73726225ff25edd3d70e3e50cc43f403b8ad615a401d493397b624cc0c28e489daf57ec03f41918f7a55a40c84ec7a06243bc1ac913e9d833e948384ebfa2e6459c34f90fc9c9339b40cb8e488b97290c2e5864c9d773a3c0c28e88984b39ac5478c3d0d3e309275cc0d501b6393a75bc35920550d36011834c8673191431c829906720772758c1851d553ab618e802c9ccb1c0c73e4c25984a4232722ce6520e523de534898b11ee3cea1ecc18b1d11054e1ec968b1c8a054a754d0671ff20d648294aaf83be086a070c0e1155d3a9e81e90030d3e40c24dec69f232521fe43f89bc9d470d648974ea19dfe3cd41ac8f229d3f1bf4a5e403b8076019c1834e93961e127458e4e91848a5082747ceab1dd21a7c76f4e8d82ca5b92744cf9d1fbe1a7c7e94e83a382448434f91d089cf139c2298b049cff44847ce84e7221d15762ae91249cfb1bb439d83331cbd39ee17182ae9cef1a742d885af1f72379273ac0eb007539c6427923e9cd7426482e4e659d8e06147dd4e5ba0aa396c7ca4abf8bf22afa72dc1851d3d39560db946883c348fc0f0834e9c570e8c974876b28d238ac17190fb20aa06647ff430386063cba6facdf51de126e692f89b90691394e1c2839e9ca326ec92f4e4b8d320c1c7034e4782d65452020c043008139161ec8dcd2d15389e21894352eae15d2147cfa3030a3ac210ec1d904390a0e1478282952f389c54b43398c7219143208339053128be1258a2e9c7339bc0c28f689c5b2b9c5638add277a2bb2715caab2dfa2a62713caab154e2a6455285f90bdd38660c281871db138567c49043030a3a42704c63d28d9381e31c98549c0b5c6c2034dff9bfe3afc0c381891ca937fe73d977d1ee9306e1d481ba829b306c0a64df982ca04326fbc42b081937d60c281871c9537aeb3081ba9bd319dc9034dd98c7a5f026e6c41f08324652623cc471ee936f60b296609a030a1c1804c2bacf21ebc6804413985636f20a9d1ad08264672020c047008105360a98f5d029a3dca648c40b192130ae0708c2a9b7b30ac07280dd1d0536c601980350062394a613c48f085636c2499cc271e2924ae4958a011265039e2d993a88197038c021814b2d325a22044c0e70112032ca844b4b85c62d2a6d8c6971b47124c6d0c48f0886102a1ecc0e303921f4c3ea878d11ba0f6265cc0431971306e0a88c1a9a07105411349578332255a680c5b50dd9332e1e684069973011c0228ffa98cb1f6c0f74c5b809a08f403f4c47a0be0c9482041fd957a07f48234c3da0ba3ccc0cb900294f73d0c83d8197203d29e60198dbc94ef41f453d8a770f11054e0a9815102923f9253bca7914ed28be0248a2e985730ac06d80e31d4d30ae73b80df20b130266048f0b01a639da614cc291856037c06c8e4298573a0c0698f149853036c07180d51c9112469968490984f3fbc0ce9088984b3d3c0cb90309837055c0a58f5e9827090c124834e9813036c06a8e4497fb267cc4d8a9297ef19dcc6287171a052fb621983c7208e182c2044be38bd61bc4a794bdb9efa3d940cb8eee96a71a54be14a8982a22a2255ec04f084e01fa020c0411df92abe06b80dd1c85032e3bb80ca9323010c4c84a9182c65982547d03d032e3d6a546c19b032e3daa545c1971ce1) (q (ReplayFast.packedGroup 6 0x5d0c6dc824b0e7d3b7e21794349dbb10bcbab44918d1a18342484ec9932e54826d0cda11d925b8a6d0c68d09265b8c3068da09db31234b73848e8b970fbc2e5802e886710cc5124ed781920094b4a4e4d8e665a0a546ca8d1de52a2e7428a8b1c993b4e7a0901b032e41da764c42d091d3b1e07e960a8c1f183c39083fd284507de33681f69d7f06248384ebba39240e428d91b68a131b8c2844eb78d362942758c4c528c13abe3798cae810f17dca754085810e02144494cab8de61bc437a8caa9d5335147548c70984f19846134ea99ace26346b84ea184320b3a74ccb83170e0f6c5bf4e8f8b1247ca3c3c6530cee1e1a745c701284d3a2633087869d0f09543674d0186e63402741c6dd0dc61ce273ec7fb0e7100de01b93f4914b08cc4524e798206618273ac1e5005d39ce37895969ccb18f432186bc9cb35354b7540b18162232a72acfdd1dce061484b4e399c723fca6facdf51e31392e024804f091d39268db955521e1390e17b82f900fd0bf61cf82fb85f60bf403f4e2d8752602a715c57d0a91389e6cb8e1987a64e3a70ad321119d37e61c281ba9b9b1b2c6694db18cbe26b2681c71712f534061b8807e98a3182c5404c3d97062dcc5c98b630cbe0a4a613c659080930960119872981353747724be3b2861012075c0eb1ff10b0e0248e74856f0adc161864c97b7194cb629564933319dc33a8bcc8233046488246019d623e721efc60107bd1c360cc899882731f3c3e887b30f2a594409c4413a7b6077620981dd0e19153e06a854e97b315eca5a4abf8cb22f8a535c24b14d5291e20b8a468fef0c443fb44b38d1a12ca41ec6671079216606c88588fe319543f846d1809a1b421a4c0ef06912a5e2118dcc82b305440ac4a8f885e0f9a028c55b00a10ee637183b893b31c8c76444f78cf651ea13ec04309ed027e13e809e8007053c00149178af6245a281c0350a0500e621a803889bb19fc26e488991122762201c703080526f64de918694ef01fc4dd893e94db06ecba281090059287e3a986f33095057e0af9104940f390c0c58eec93a3425c0c48ee6939f487cb574999a386474c8914929868e376213ac275173a15ec5db48f791ee3a0a487d4072ff923de744818b1d1d23767ee818b1dcd22568e08fdb1eae46dc8909039239e035c537487f809e00b44cc83c70a211e763ce91bf1dc611548d1475d9c321d72425d29b253e3f62406c5b30b62191c32089d08fd75e6422b845b22611e763ce8ed308a63b723cec45708b6466a3bcc6390c7e0b3208fc151023d0bce17182e917b103ee07d8ed685e30bcc178807e8ebb39640c48fca8c6f19dc38b862faaae1a9a2ebcabf080913ee4dc8208894703b4a014349ac0a551214ec4350539039e5af8b990f562dfa01dc03b275e190438f8637275e00ec321816b25ee545201dc03b1caa523a044c4fb01cd00ee0449935007507760cd81991e09022699e803b0e3e02249d78641291e0d240ee84a30b2a18bc61285d68c5f1cc408887eb071615bc85645d783ba523c251933d0aee4f5c9db85d717562d843e182e317020e1487e45d780764cf42518595286637dc38f8089052d128e01d83490eba168c34e8569267a12e21a4c03b01de05bc0ee81ce852f273c3bc862e84c73edc0c3907083ef07dc2eb41f181b2039479941dd8076553440683492a6e00eca19876318365b5c613871f275e37dc00293b70c8a544c03a96d701e239dc11080d12e6a15dc0ca869d02ee15bc425873721be42b40f882972ac607720f8c5b704de0a441ce8321029a3aa476389cf03e2098c25195cb0f3a44ec80387b7228d212e73b8ebf1cca0e72406c03b06921f66a89875d81e6168a2f7cdb53011135e5478f1c88273fe484b819d1e3d0f6621a991c858f0b1c913437b870a426a1b7c39f2135037606e80df2239079e0f3907085573aec735429d81da12e20fdc0a70e0e0e720a9c02907d1029e406839c80771c7c0538703275e190401d81fb06de639c9eb933d27de42740f289250e6e18e46fc8563286637dc34e82ab14fe0a74180856f06f6054c3b582e3187a2a9c550890f15490dee2cd8e8f1d123a0c53683d90b0a29a4581436fa91e0ea401d871f28664f5c14e834906de16546ff887e86df1c7c9d786390c82158c05381fb05560d2439b8a7f0d3a4f5c14e8301032a523c99e803b06e20c842098e6b1d1e3a2475d8151043a03ec4d281c9003a1f44101898b2a390d260d6948e85571cdc21894352ffa0cd4a8c429d8e3e4ebc32080a7267a00ec9eb81fb06e218e4322869d05360a747259529323a0cd407a856f0b45098e6888c510f86330a113cb4d27422dfa0fdc03b014e1c0c1a4869d0e3e1ceca198439048e1874a47892927ae0eb40ff81ad0d3a0c0484d41f19f1a3e4c6818fce81d739cc0c28f6c8077029c3818321275e190499e943327ae287c6fb948f0e3e1d8c34e81fb05ae3404a9494c9060236c4c8e810d04de5dac1c9923d075a00ec0ca807501a20734075875d0ade1bb473e830b2caa17dc9d2814d0b6e098c0f882ab06f6206490a887b1042089c352828f8ca6195458742278f3a0eea0f8c14d044e3854147823103e21f643cf8ea10bde3b7c8e184792cd1089e6d8879d06de135c20a82271d3206147c8479d939e1e74118822b213d1e7665c85ef082a23743c4886f0fb6) (ReplayFast.packedGroup 6 0x358c6ce83f7152634242c089d7098a158c1ff91d928c2571ca3585fb10320e741cf93311e6a44ca175c09d008a0bac6838d3908d751ac2bf93272795119e25e83f70e322314461933126725fb445c984306b617dc9e7852a85d7119c66f85650ca617f467586f30afa1d5446288c3107e21ecbf682eb0fed119e2338de90a4e16ac38c85fd08d60c44791446b87ee1c6432987451e5e32bc5008d6d1456208c42d88851172610c2fb948318325f44174846b0d8e2d4a515c77d2aca15fc68f446b84aa3d3c17493a10d4e206423597a294031bc4c9098ef110917f62c085631d1648842ce81cd0d1517ee8b0915d0a32402a293c5271ae616042b18e8b1a6a51ac1e9857f103220fc47945278ca637a42be9885118a34d441f887b093a646c7fb88f30d42364412d8c2e88cf194c689946b0afe119a022c0450a4e34142508d5e8a4f011404e83bd19ba15941fb8589263a234c42282ff199d1286b5992aa877b1c547c34045813a0ef42b2804519b604541fb8f910b02275c8ec8a2b1999011604e83bd0aca19f40028a010b120fdc4be8e570bfa17ec95588d1267201142c486530e2a565c36386f30a4e14bc0a7878f09420bb431b4a01adfe233c3be95650afe330a1dec3bd1d1e2802515c57f2369280668786d78afe1b2a1dec7151efd027604e83bd1b1633d46a88d89089235a42be8f09118622f4401921529a24e8465a8c231efa35fcc8d8d28877b1b5c6a78d8719e61a0c18887170892359cc2498751072227c6108d2731d2195424e88f312aa63141e983bd1af91b5e36b8cf10892257e25f8d648edb1c4419646d7889216f43158ce084b70f4c1de409d84b602746cf84491af25d5425e8d090e92358c38e8f3919821b5c41f876d1a75223e90a97eb2b311db624e88f3254e25541e98c3518a2365a20fcd631a76195420f46d786221d2440c93a12fd630d43c98f7d2f61107e24e8679107e21ec47992a712aa1a841e98c351b2e0ef62fb8a80813b02746838cdf089233acc4288c5118620fc43d880329a2325c175ccd10afa19e4329849d32364a9c3508cfd2e2e2fd204ec449077a0274c338d76813b065436b86790ca61c842bf93cb093a23145ed883f10f60b8c47986a107a617dc04e83b70c721a5453f8c73323631f204ec57f2796231441f88f30cf2194c24e887b0d42107c2fb843f08c602741e98a0117b60ba417682e305d6230c9b58845117a17643b684bd3236180c44788710f3e02dc23e80470a2e017c08b8a1e8edb48543a28c7318321a54540975d1ada082c38e831106c65fac378851f0f211b5e5f28d1e877b2f946a3425b94561c54390825b19ba341434185890eca234c667887b0caa12741db97f90d2a313212dc4490e2a096c6af8d75255612f44af88d3197a34dc341863130ca30c47be86d71b25096e3908715032a4a6c46791f52742328c7c985890e2a4a6c46b878511a24ce4469887b108a20fc318843f0caa127450083b705fe4bd4a3b82af318a1db434a82eb05da096c05b8c710f4612f41de952a9f271c5494d88cf23ea347460084bd12be327c9bd8c5d0d2a09741e486d71a59328e38a8d45097a257c654929b119e47d49d08c0d1a8a328c34a825d0792355436bc6f706221b5a651d29b119e47d49bd8c68855f21ec3fc825905c65fe4c5e846d055d28ae515844919463e4666d8ce71f1326d49554ca38e2a4a6c467877d303a5594379857f198911263908ca308913dfe32986772536569446786c92bcd28ae5158f7f1f113e2e341897a9f131c5418897253146619cb7888bd0de21d4c2bb8f87148a35ac1ff81f92ea53e1eb59929a9eff28ac3908ca29efb07fc4ef4ca393ae131432197c313d128ae224871514564aac467877d11b262143848c9894573df4c10830f145625ec6514f7d8de61bd465144498ac61c042c089d702ee3ac422492531e393de66a28c691aaa12f412c85a91eeb1bdc9c0491f8ca64a6c4d688cf0efa315a2b0c6f33259112622484c50b02247c2b0956d2b36509a671c6f30de2338a7b9c2e917b53dc617a9345316a5c34aa6923f1bb1228e45197609edf146428b90269edb1a4cbae4f6b8dca1cf27b4c2e900d53d9e7fb9575254d3d96309802f1b721d0252cc3d314b13d7e8b590130a3245c2698d22b1a6252027a8d6ff299e53427a7c8a123ea4e82566c6f715991b3e2c486ce96a714bc1ac83ba8adb0f2c3908a4f16a615b44f44f498e421a541dbc655076d3d1e1fb84dc9e8b17dc4be4f418d2a5a4279ec0a72d6d3ce618886fb29a248a43ff499b8dc2266a79ac20b30853cbe18886530dea505a794d95111793c8e3a286f3097a51d4c424f21aa26079a78ec7210dfe55f278cc75d21093c5631292ba9e1f0d9c186976e9e1b1c7418893669e171a3c17a97309e13194c3ab4f07872e5cb275fcd0102bd377ea69982d245537067618ebf22d936ae6ef8dc1030a36aa4b1c96322513b6e8438fcd030a3b6a0fac39d073e0c640fa834e9dff0ebcc0c426384c645b2134c269063a078a77bc02b2cc5372e3208dcb092d3bce31e86430d6d3bc6381925f1ddf1b9439d4eed8dba1b8c39d4eebabae4c1a4dec9bd22093ba628c85171fd93b9e9cb93d72a7d3b960ac8a891efd3ae675c80d31e3d3b8eab294b11769131e26392dc93371b6c37486e7133536e612282008497)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269425a8edd0e8234042e542bb8e9216a432d86f707b60adc4008c20856f1a3c33482f52bc61af42fb8499196d02f61eb868f0e2a0f2405e86830b124aac21f88d3119e211499891f52fd6619415d84bd06a2107c2a4839f080a387415b45498d1e19a417a95e324ee599c2fb88b91b1d107e37b831130050d468a88351073d0aee60b866905ea578c93b85f70a9102f634783d70e2a1d245168d45097a3ce46548703135602f415d8d5b083e0adc6aa441f897a0c443a486f728fa205ca3540bd945a26ac05e8f711ab6207460643c98e2a1d246888d1d25560c4425e88cf1e7247d4c018c9f24fe4e8437b824f18020f24696432780ae0ebc1938d0919e633746268589131a159434489e707f611d4306872128321e6c4f1898119f50c9e1d78057064e32246c58d6304b21a1ccb9937b1a76367440c87ed0ff248ac978866918690c9e1eb841f1a9e31dc6938d67087e4dec193881919661fb4c5f922b1afa0634610441f8e921c5420f8c6918e24aac2c48311097a233cc018f3922a21bdc61d839f031a31ea20fc5ad083e1c543a48d4526f612f440c8f791e721fb40178ca9245607fc60645ad883e34422a4c8b91ae10c9e18788b51032205cc5f88031afa39d4caa405780ae0c9c1eb854919ea337c6758cd10cbe15f437987551186200c4629331107e10fc4f7868f0e8a534464b87030b5a0aec2b2846711720dcc1b885f71392578c35b8bf50cca2f6467e42bb88ea183410b945105761d822d6d33119a210fc4f781750d1e02f42b28f712f46610c5fa839f049e082c05098cd05a902f623a8217282651442b589a5133a390c05e8eea8a93152466a8ce10e2e3e2a2a4c7150a9216b42bf8e15255516b62bf865f19a6216c37984bd310a1d3447c88c30aca323442b83fb08ea1c0c27485472b8915266628f8b19850c9e1eb80570e8a0c9c6278cf519be27b46758cd10e3a1bcc2be84bd0cbe1d5446288c3117a1fb440185ad245653445fa8c970a92063467e45498de6197c3aa88c310ae231441f938b097a10fc1ed994312aa527c2748465093608cc0f5854b0fbe174a193c77f0afe152438a83268a93311467087170a911dfe66387150efd216e1e983db271e335a3bfcc3f1c563312193d3cb117a477c955981f1881015e193805707ae11dc6948d690cbe15fc3798755118622f4401921529a24e8465a8c232bc663b42fb8625b28635fa23bc6d71a2a15f43654057864e11dc1eb84490afe619c32f81750d1e1d146a3843f0e3a0c44312877f10b635cc33f83f700ae1bc46b682b78cca184c9c796670d6e3b7415b405797be52ac60c888500ae578a42dca4d0d1e183439095e313c630646b686f117bd1dfe6a381750efe3dc46b98c190cfe200612a928127411dfe526868f07f611d4306872128321b44af189e3073e3b346b6447787ae11dc2bf877f0e2a1a0c196477f8afe5f1c6e644779d1e619c6854327864e11dc62a86d718f111de1eb83270efe35a46a884771a511dfe6d890791a290c9e19383d70efe619c639477f87ae0c9c38a88010d06216c34187150efd216e4bd8c529003619c63044778de60272224d8671a3d0c9e224832707ae107c23b432787ae0c9cc338d468fef650c6ab43d78b02158c2ce971b1d623a2c1eb95772bdd112634484490e425f0c4f187f7083e619c40047f78d121c84be189e307f6183423a85b10fee19a4c4495b9056a12d46658ad688ef619c12c87451ae6347c38e937b041e197c23b48019a3e35b4378809c8fef619c6858c051a7e15fc378895c883f16241be432784b21c54342981f2652233c45e91f5119902762bf8f14808b011404e832719e6341401d841f2a6e313220fcd0519ba19e4a19948f0bfa159420f8ce9041e15dcc218ccf110a1274698883b10022fcc479895529a20f4c67d945319290c9ea9b9433064e361c6c189f318ed0c9e2fe94332a6e0c9c6af8d9932e63212193d48f286654dc38f87490076107c2bb8327190231a46388c5d0e3212f424e8f3918761c0c39c85f7117222148fa883b274223cc4aa8bdd07a6514c63d432785c64dec3d58819102e356c6b88d33107e200c24e832711e62554a688c2d07a6363ca298cba813b011404e87f719e2335433c95370bfa311467082e30afa285c5ed47f7aa6e523c2fe87f718ea3594bf7937a8fef00ec329841f0aee1d4c293d7a911790276022809d0e8a1c7c9d79537286617f433986410aca16ac38c852719b604546258ce707ee083c37984bd30865bb4b15888b19260c2c430870324fa1bb42a3896912f243a2293d4330aca523c9d786732a6e1c7c01d841f0aee149cab288c5266222e4c2199210bee25c4295c6ff0e71149e38c85ab0e8a31046618cd305c6083c69886f3097a4a945f496ed0bee17e4bdc409d808a50cca9b85fd013a149cc338c6f32e635ba293d8671a850276a4794332a6e1c7c01d809d083e15dcab288c5117a4cc490a852707ee22e42fb87390e821c0c03e839d081a06dc2fd4527b0ce4dec636441f835a168204ec09d30ce27cc630409db0ce3502022c045013a362c67a846b1a510276022809d1b0e16f4679409d808a027420f8cf1198e5bfc2bf8e14883f107c33e87130a4e1dfc69245278e263dfa20fcd8105d71c5c7bf4045808a0bac04e85271af2367c68497551af2107c40c946a8a4f) (ReplayFast.packedGroup 6 0x4f340bd976b0b061114b8d98f92e6a286405f8213af561dcc1ad841f0b4102fe34e8301017e450468f983b183102fe38a93d9017d05ee2c191fd2e121b7405340bf98a61fc45eb4057808a4edc02b80bf008a084c6758cd10af6160cb8d940731f20fb40bd8cfd0cde02bc1ed993117e9084e109825f19c2331c2bd85832e36501c1f693e719d9097e2c4858331f219bc31e89bf0dfa15d48e797350dc62374aa789d08427334c661857b1986334c2c1971b280e0fb49f38cd680af015c02240bf808a4edc022825f088e160c1e5971b280e63e4a3383ed0c7a193cb9a8575097602fc1098c331b2a35dcab38d3884275c6c1f6846508ee117412a82e90426122469442138af6084cbc344899a5e16a437b922288bb101460183db087e12742bd845d2f5220e223bcd13181e559c6ab44659a8e347c60c8d6d0cf210fc2d488f0817f5c6c1f6946731f20f2c05f84651af634946b29567183d1196b8d83ed28ce0f2c23284a11aa6302c6879615014215ec76844658c9e35ac68d8d432e2616a42c48e86817f63e4327971b07da0f2c33b83bd0892119431880bf08ee0ba44788f4f2fe111de202924917f5119668687f1180d112660887f11a29111e2c183638dfa3cf212fd4370089084e95b92a6817f46448e781ad13a1015e16985fc808b011499e80570426011468480bf018a0d8c667865504be487cbd584450ee65c6c2ca859909621a6c0628dcb004a02b425684992ff611945fb81e70bee246ca8a425f818a097c1b1d4f11a09097e667869b018a279c33b86552dfe234c43d97fb2f56100424c86a705ae09944e940bf80ae084c0228c4d1a1233cc90f8ce9097a1a1438a8ccf017e159412f8d05095e31343c08d3111122fca12fc57b05c619543ee981f109633ec46988d10bee1fb442b922b17e6520c5408a59192902fe6798d09189a333c38a89e70b6202fc136840113a6607c46987ed24562fcc12f92d0817f33cc6848c4d199e1c546828655303e234c43d97f9093202fa109c213267a0112109c057008a084c1b1426584ca3a82109d7ab095a1a6c06297fb009e111c2cc81ad1362084c1ff4447af565fec22284ad096212bc90f844908165c6c2ca80c50d36372c2328447015a013c1f8874908ee06dc2448d8b1b3a367c6bc871d097a51ac33a8f39103233049988d0129ce1772244c3f103ce545448d85f729d63d7c6c14477b0ae586c4e64465809e0e7c1ce8283313e3404931874088935eac257921f06b6031434d84452ff6372c22496d72ff61004027869b02ee274cc8c82192ebe19c4899812f03cd11261cf839d0506627c38195c4883f1a6c307821713610ff6767918d03163f0a1e4d67b091d0d8e0228363095a12c402b83c90b32166c8fe86dd17fa12521e4c04506c612b425884af243e0ebcba296d707fa54fc75f839d07910ff62ca8e47117d0d8e0228e4b00ae0d8c1fe81cd03960ebc20f84650ff654fc22481ab2a2614e4653848f0c8a0bbc14c44658e8207340d5951329e214e4653953f0c8a112470397cd053111269c4839f21ed107e2cb971b0356075424743fd808a487c1d787811bd654541ebd54d25290f26a89960913990d8e34987212f8602fc25683c913620d8a1e4c35b0e421844b20823f0e810d8e90f80bf096212b41ad83af095e111434987212f8616c4183836309125534a1485f50f362abc3268671052a0e741a8c70306a10d8e2228693092e06ec200961b002e05eca898a6d03ea27321adc6930e425f0c2ca89af06b60ffa05fc4450d261c84be1848d08020ff44e9835b13621a4c29c80bf088a123439097c30802274c1ad89a50b490d6e3908611042a590210bc2170c225d7202bc045267a015a193c2591cf50a36bb18a2080af011402b84af2f560ebc2578e4b0f0225649074057808a015c1468d891a0e619c90f8d76851b015c3a28045064e33d41ad8ceb0de615f425e94b1118a230c464887b10061e14a688c97051a334434d84452ff65eac2148499096227bc680835719fa213c528856517ea19d449e4357a83a4f44ca1428d99ea1c7462783af05c638a48aa9105077e0eec9b3839f051a4a4c1ab95c7203d0d6e90f8044864f015c022921f0ca60c9c6b483110de6505a1a8cd010e790c9e23584488577058c08642b7862251ac9a9836280af011402b82b719e2487c08a8ce7136a4bea15bd21f12be619c36b8d1a80af011433b921f00ae0adc6818ce0856f1c5415b97ab0932111434d8677303a1bcc6718cc514a215fc7b98bea856f4a6c46988cf10f61df4ac286f30dea338c6478c432d86075c2fb948317d5015e90f805708ed02f64d2873880af19dc3298715123e5694bfd804f088a1b2437986f50de2612445e87530aee15fc8fe971b07fe326468b86eb2f761dca022c045272e011402b80bd1a123374667843f19e6162434187150e8e27944f0869d07ae33a425e92ab11a62344422933110064ce4a688c950e0620142b283f7130622e423d927d0a5e083424d849f0a960d6c30386f70fc902f61938057017a358c69d843f1b161c7469d874907ae35e425e857b1e72330415b8c3504aa4e8433180a1103220fc48b8e2708c90ade6bc868f2f22365c37b83db056d02f619380570d1e0f5c05e8d4f14c2349c6b38683087e63a415d8d7d0b5e1994309938f2cce3e1435b95e305ee)) (q (ReplayFast.packedGroup 6 0x41a008c0f9086a26ca003d5db0022001c6eb804f009601d41d04007802e001c6ee8e1a802f005c2cc95db0022104437086db0e72005c4d5891a800f001caed80118b2e005a003d365002e001c37086db14a61cf2003d3650dc21b6c39e8017002203d437086db02da39f426e8879067e001a008d3650db61b8439e8155002e01d42d885b500221eec6f9855306420cfc19e95c901f5154e00b84dd82da578200bce23002e576a0bacb2716720f6c5864017802e16540ba86e10db61cec26e801708721b8436d856b058663fc6fd8de11c6e38f46d98dad08361154b1f44dd9c6205d600b8595002e1cdc320863b0d6e13740b880751bf60f4c37085af0b6216cc36d855b0ad21dbc0ea880d02ea38f42ff8de505860a5c2a98b168bff2cc42c48b1a89bb37ec1e986e10dce16bc36d8245067a30aa00bc01708231b6c370873c802f16942088169002d10463738dfb07a61d0c2d280751bf61b842d7863b0b621b6c39c935b002e37c49fd8163259657fc70b8dd1160e2cb41ed8b20802f126403a86e10b5e18ec2d886db0e724d6c2fb8df1049a4fec96584b71392385c00b89131bae241c47d88f50e32373c1fb843f09b90e866e8890682ab37ec20d841d1c69001e6fd8e3b083a01d46fd8e3b1c6e370c0038dac81f737ec1e98e3b268e38dc7068dc302aa039448f8a7881e703ccb0b85fe80eb01d407d85631c8d03ee03a86e10db603ec4cd89170e72295c39e40fb81f601d437085af0b621b6c39c873d26b609340b493fb1392160448b40fb92be169203ac6470dce15d42c1807512ba165c6d586e10c821dbc0ba855b0b2a203431d88f1018a420444680fb0d6e144c47c8de481f715a42b5873701f60bf420840fb8b2a165c32086490dd216bc31d85b11066475c30e93db127e03ec1d0495d92ba16644afc6db0dc21cf439c895f1bae01443dd801092bf1b6c370873d0e72031448dc16d0c8218ec48d924e92bb169403a88f10dce37ec1e987430dc216bc31d85b10db61ce439e935b1be209349fd92cb096e5af470b80171ba2160c37086db0e721cf4126895d1a02387c51b495d93520e8a03ac6470dce15d44ae855b0dc219043b781750b2a2034a8999352e6a01d4afb8e77018a144c71e495d8dce1b846e4853f0db6257c077895d0e79257eb6b85a492bb0314927491f845e08a46f1491bae921af48eb42b98d360ae248bc01b00ca04aa046c0f1011923e66f08dc3030a63fc6d646118842184214ac6450c7e39e2102ce07052a382494782048a871d642a148f19b4e376a34fd1d502bd0186030869f1b7d1d866fa8761140d236e8728ea3203d1d7678c875d1ef6062c74048bf8e0e501ca074207848e613c10348b58b621114a6b412f818a04bc2ad888b839a06a4391853d0dae14fc0278a11092913b650a82a309d610b400b412f825e156c062417b8ef24bba097ca29018a04bc0bd817d09d92186b178bed09d5217674d984c90b73efc0c2907682f705ec2a5951280f301e48de47e5845a2a1a276c39d03cd05ee3f2817b02fa10261cd970883e70e141cd417b8fca2174991817b10b607340e587e50cde03140d485830eb64c04b8d86df09da649c36b864b13a610ac4fa81f3081121760d6885b8fca19bc93c87e50b0658242d196d70bdd20e6391855b29591f960be883903521f9441c95d1073a213ec9a81e6907b618c40248398fba03123f2c0c50fca06a43ee4817873a4552402d16d1d86062c7db4801895e16723f2d09b1b4a057a3efd12720120d6486e40798d3e4732013c221044601e401341879f3a41740c391208fbb156c86c47818c7e4e6a3bfc5e925c91d860c481871c8104be39195d1025d19d622a8e108b7745bc85991592b2616ea0acc1590ce91d361ce89cc8daf1b6436e853e842b3f5c8e291c683e707cc10a81e28007010c001467595123b940a78f5c825f4bac09745d38ba63f9a318c47308de3cb2308c417083a4652307c79b24e24a4209dc13b20d517f61b3830d0bbb1c5c9b792d28ba73d840c28e6682773ec40c28ebc825f04c409794e50275172e262850c8a3745a428d90108b5b059c9f6454b80ea25b22a4d0571e22413492d95f28a3b0b8c1df435b8e361a041ad44a18e3249ea24fc68910790bce6fb82f28937199428e44898a2e148c8064477adae079a232c3cf081d11761c288be8893607c93a885c883f00ac20543bdb01e1afa1dcc4bd11f10d6e107830d06ce5cba179d33f081d0b16340948084270fdc4229331090265c4c2140c582fa011205fc69505a101160228057017e37142c1921f088a47f4a03930106b60b14b9a8667143203141098583088a4c0450c921f23fa0d6c36e8a690bde12c41de4213860233145f388db1cfd03162c18212817f01149db8057008a02fc26a858323fa1b7437198f9280e0d6c31c866f218239642f781ad306102fe05f8583243e11148fe971b0dba1b8c37387e11aee29146b283ff0e2a4f6463780c50d365fecbd58773323210a42588265043229aca9040bf817e111c2c183cb0772160c8fe84d531f2501c27a835b1432084c34e830105e639fa1dcc583079647f426a98f9280e13d450c821306b60ee21dec4ad0b3612521dcc69d06020ef48a08e7e86b71b9cb5483b90b41084eb8d84450425097eb048f20817f02fc9e68d690b060d8c1e58448817f) (q (ReplayFast.packedGroup 6 0x22e4a218b368c5b2cd459584edaf8e2c0214ac577052a18b432384ec852b2cd45958b1f155a27945a141738b4a01cc25b84b51a021d043fd86a90b02184c35798270e065144257840d06a21b8c06280c78ae22f7c1e892df0e9e0a540b9407380e6160406385a50aee122c02884290e46132c4da84990db612e43a6854b0b661d0439e88810bee1bbc3aa88c510f663145868b2732862ce23a6c9b516222d1c5958b1f13a6646c33c88c5167a21ec37f86a10bee210a36dc48b2fce132cad0813f036e17fe0be881689171c8cbf3870304b61cf40379154818f01cc2c085a500a25f9c214961b091663640638537025e4df229bc25b03cd122ebf385a500a210a426584b12b422844097813f821204fa12dc7230e061cf41998a88840f2f1c5cf83db1771063e2d7937d03b902be10384b10a6d01ce2bb80af00e616040c78b27111a1b6a0c7c7171e521b6a039c073015e2cd4556858116561bcc25e817d0c462c02039c0af136a16942bb8581031e065438b807304b62cc459386f33101096e24c96ff119e17fc3be825b086e10bc49c418f966a04dc0ca92df03ba40dc80f903b1dae50fc80540af818a063c05785810aee20cc42d4413a52a50fc0f3418f818a16940c7841284b7194c68087410bee2fda057c0c50b4a12642bb80af09162e7c5e88bad0b02197c9e58f67177223145ac991b107e21ec5e396c904b65e52245c5a5015e63640628860815f03142d284990aee12b4258818f173e16049e588c310062ee405794d116fa0d4468087210e820644502418f8b4a031425684b10b02063c165c3b12dae4b7cb5383e7059602440c181030e9a34043a0817314ed0b2e4788ec1073a0d4468094530dca1c843a0861d2bba545449f418f8b4a031425684b10b0211142bb96d725be077476b848b28062a343278753118e1f04165818f2c124a52165c3850592288412f418f84ce0d4468094410e421d0422782cb03c2044c0c74a219a02240c3a082470b8e5232430ca210b5f03b49ed441380e612e403d814508250a8e6b48d8919ea149c2d742078546435c12682068a6f285415188610a6e57420bdce552ee6451a003c00702f52f7e0039356852b001c14a4bdd800e60122d6c0070b590aee00382ba97b7001c9f64bd9800e39325ebc00732312d4e00392d095af001cb3242c7800e0b1a141c00705052abe00397ac821b001c0864973800e25ca15fc007057d2456003891480e3001c0384a8d800e5132140c00705010846003821084ff001c13f4483800e120a544c0072a2d276e00389da950f001c97745e3800e178a53cc0072f4129b6003970c94d7001c97144f9800e13e2049c00701252496003892494b3001cb274111800e0442082c00702090cd60038334825b001c0964343800e0d0a528c00715ad042e003810a948b001caa74a35800e42b227fc00709fd28ae00392269283001c4a04a29800e4972326c0070c991bb600386ec80e701cc0768a21828a077250bc653318928463918350940f5bfc5ff4537800e13ac86b8a1505460dc41b98a1d0a6e2182502cb5917a226647b94a039a26337c32f90909403521443049f581f62d024f7c6cb15e527b657187bd1645279ec3f8b4693cb03ec94288b893c319dc33e8d9893a761fc4238eae93a30fdc99d46e18dc22cfa4dfcaa3154e263454f49b58ca6197c58646dba7961b6a322c63f0c8a1ada373cc132e7915269c48e5a87732e7c5e98bc117722df432f83b889af1b9c5e843d5923e135c21281bf07aa15224d5c4452f35262636a84108c5b4e3cc61862d0de653a2485c6f3140918b65508b23160a2c8458997370b521bc434188d30c5a242a2dac6690b691aee33286ba8b6b51044c49782869b2e7c5b78b7f172616d45ca40af97722e3cc338bc0811b001caa6808d015e1afc1a682ce8dc31b842b249a9826e4b7c7fa499b8d962bf24c8c6cb15e126066c58971826e06fc7fa496d800e05a4a068e4c92d306fca3c4965951a5dda4afd2c10ed52576bca8a9e927361fca2186f31646229c5408ab8923f247c78b819b03323c0248fd035211d23e647c88bd23be485444e891ba8d6045247cd8852796346a47acb8f17822ee4c338bd2831f06fc0c748f1873e3b02452c4452fb5223637988bd23be2274c5181148bfb17f457648799f5e55922ffc8d1119e4dac3be85ff16665314576485fa296454c24a90b080c30184722485b977a2f3c5da8ee3117a477c44e97c7022920ce7d78ee2813f2dd45ca8939175e027c5dd480d8b1e48ea287caa11556143c5564345800e1cb41a24241977a2f3c5da98671715078612081e08f774a8cbca46e99da6553432046e7973e12745d646e18f862b5236dd565161919265518aa115562aa438a83c98de6607204bc00702225a9c0c180970122329c1e4432d95560cb454d46478b1e163458a464190b63b2a31dc0070ade52722ffd87f108e1bcc57145b5861e48ba2d9c6df1ed516c61ed8584879322d41e444ed95462a9c54f897d1559081e27690d68403081c10044498d0a11220cbc457032d16be2be8f088aa7026c75c42658d2a099210bc695042d137618b8a0280a71c74029427d8a3209f204fc57f013d125601a88a488231c6442f43a18dba12520cbc0df12c9055620b89908003062c00040fb8b1628d203acd171d3a346200bc0fd032e) (ReplayFast.packedGroup 6 0x184c30d87310e6e1cac517810d068623c40dd89b90139022e03985950ad215ac9cb808d0e96158c2ad8df70d7e336439887370e564f4c08683430116652c088856f14ce07d484d408b99b21afc39b861b0f021d2c147973101160e74c9587af0595022eb538737052a611c0458e50852b5a9c3958295059715bc51a42958dd60c6c4dd808b06710a3e3a5836e811b0ec41d7868f1e16390c35f87810ff60234bd3409d987a0d3404e9943170d0276655834d32862a945d2809d16cd097e3348a28840f3c2c0c8ca6d090a4d120c7c6ff0c1619b4a0d417b893a23ccaba86a482f3133c21496bb270e13320b9c4af0b4903ce1718a5e80e7160c03940e1a9a22024a6240af837e0a2a039c073272e01cc057948f130e169403980af02e603cc07041778aee16040bd40e18e3e063ca4794332a6e03842bb933d036e16040bd817702f22cca0bbc17716822c74cb98afe831f10a4802417b95b22b4456497c7159d05e659887c315ed05de370817705c6447c81d911482ef2c6ccb98afc82e7169403980af01e60114393982b301503cea9b83a91c5a1dd497381792da2306c6f581632992057a057c0af027601ca057c0af0b4a01cca198f8f09464cf407984b52b064b9c96f840d070a07740ac8aa281e7169403980af1f1e5b5ca4793af01c20e1470380f315522d2c87e40f38b4a01cc99e98d9031d02be2c080af0b4a01ccb6b856f01e604ea0acc5fb0912146a09dc71f31cd03ce9cb871f291e63644928da50686079a070c0f91dcd031e14d8548815f4cf4039c5a50aee01cc0578581018e2c745878b2916921a0c24c80e116665f9c0998b49091617f2070c43f0d064aac2c488d3107e21144aa847b16760fc41fb94291681031e05780730b022d2406385a4815f02bc09780c50b4a03842c08403025e1c0c3918843215e041439e80f30a6d0386057812f018a169425684b1142102be03985a50aee02bc5a4858101c22aac5878b1d1652126421f858f0d06516446988d1107e211499c895508f62cec1f88051285227d459940e19692031e25684af096211145a2828f0cee2c3c59484992dfe234c468938b10f64dacbfc893d318a1a9c56c8ac30bee0bb475b874130022cec68083db293e2bb42fe91a10a0609c2057c13b0b4a02bc02897e70852056425b80c714220382057c0af0b4904ee2d280730276160424c857702ee05cc5ce8bb717562efc341843f25561624469883f108a255423d8bc507e20fdca148bca82e720340c8817b2c125b5c96f864102e60ec20bdc37302f50646b6b95150c8250fc43e417b901a1d042e490da82ef1694039813b0b02126425684af096205dc5ce8bb7179e5bfc32a88d311a221ec40198c529a217dc5bd8d010e8105de2d284b1095e12b4039813b0b0205dcb0496d7082505de1a88d010e221c843a082cb06ee064422790db0b1a0454ab58c2082e72034b6b887d070a1ba209dc0731a7616046bc8bd30b4a06fc09d84b7096a12bc6b1817308a25f9c50898011b2e586c76289ca82e72f4c6c5858b1b1626a45e9413b8b4a04ecbf3815982b263649be4159b1be04fa09dc0731b162f4c2d2813b1ac663642c58145130104ee0398bd30b02169425684b1059601cc2228bd31b1604dc0df8d3b0b0235e42d296d725be26a47f48e631fe20ed40508ee9151a30d4b3a866d2f4a3faa04fc7191e8d01ce2d28073013e04ec25a84b71422261c2ff413b813e169403984b5096e04ec1d88a11102d04ee2d28073013e5f9c2b893ff0e8204ec35a909a818f28449ff87410d5e1aa4063413b870a0e24528815e813f04ec04f81730b0201cc2d284af096a12dc2bb815902fa0e74316857713de1a0c4c8865f2dae05dc0bd8cab284905ee8c2938f0a0e0f9c0158f652df23bfa0acc4af09321d042fb86130c1a1b6a09dc09f02e616042d28073095e12642bb813b0e8256a40ac8717040e0ec44c889ef087e1a0c1968647141a05ea103c1590aee15c42d78207318607745518aa1153e16244854207a30a19943908a87076a1dac4df817b8c8e3b4a0acc745166a2cac58f8aef155a162c37984bd0e3a04dca62830d1ba6526209dc09f0b0201cc2d284af0d5e184c35498270c1a17dc14a40c78ae22f7412f409f818a05cc2c085a500e612bc25a84b7018e1d04ad48207013e03861ce825e813f0384c0087412bd65b5c2b883b9013e05645438a6d0a86174c09d86b32b7a14642dd41598e2a0ed41c785890c8103863a095eb02b20d9434e9185271e00bc33287110e4259d4bab83e70da200ac65c96d70b5e5a9c6dc8a8704de09841da8a5101c20f541c7874d02f616247158b648e9b2ebc5d9898d16c50e3e5d08e2b16c1081e06387412bd656a41c7820707720e749ed8ec08773056434e96d70ae216bc7608da50746150c5ee826f2bc61a243568979081a038465c83d4840f081c1dc438f8e8257ac0ac869d271e00bc1e9967507ce1b441dc802b19725b5c2d78db91d8209bc1438da501c20f52063c6af0d521fec306840d018e1cb43998aaf071e15c45ef438f871e15bc5ec40c78d52184c35798272d7e031a0b9c58100e6169425784b5096e12642bb87031a0251443a085f70c2605cc36dc74d0e9e1b6c5978e9d16591d3e5898b0332862c5a3a6cb2b163e2cf458886f307b610fc65b46dba556234c46793310efa)))) (q (q (ReplayFast.packedGroup 6 0xa3e09a8d272b6a326c33393930bee36a402a8d2083db04d49db8d26826b04d469481d30e964f5c14a41d3826a34a40e993971a49074e58381d3026a34a41478b952b0a23243c297b71f1e31520e9c1351a520a3c5ca89fb0de61bc468a8d210e3e4cf4a5189eb258234342fb860b1a4a315445d8d22826b04d466383110e2e0a3c5ca98a32bd21bcc686921f1a2904d61568d25051e2e541678135117a477ca2c92c71a1a348c257860d0d7d04d6583828f172a047c64d82cf055a349438b85eb1a421ef45fd81d709de315208fc7170e8a1bd4186836705fa0c6ca1785eb0ae61d4430f86212532177446888d7026a200c9b593670f0a53e419582712dea483411781d303da136ca88811e86371c5c46188bd11924dac8ef8785297e22740cc920c85fb0d9c37a95230776187caca8822859f0ab469282d7059e315417a8bfb05fa326c8fd836710290bf616b82ad1a4a0b3c62a82fd0cfa348c17c82f713f61c0c4d2945085fb0a3c5ca871710522c1a167c2d70ec60a3c1508685076a0b3c5fd94412a46326a167c71703ae2c1a156d6ff119e1df4156952719350ab61478b952dfe233c3be87170b7a331c583956b0bd60ab45fd42cb80e6167a161d4672f1e3492156c7bd1a410a5614a8d2685471a1440c93350ff2235c96382ad28ae348a14accc718aa09644fc89fb13ee0c4493f8819266a48543fc887b11ae208414a8d2125aa34a44f58d2505c619ec329939513e6147419396c30d4e0dac0ab80d510d90a5662a93bd198d0a3e0be8045160d0906391870109861bb20bbd58b15920f940bb8ad1051e2b2c56a865f04820a8c3818adb12e60c2ca0b428f851e50cc56d4177ab162b241f2817705290a8eac583e52b8217820bbc5152b160cc456483e502ee4ebc311864330450a56c518ada851f2b24ac583e5314509065648ac7061e562c1f28acb0cbe505a116c46d2609089e468889c843b036423883f88437053c07e88b309c258b2100cb6d05c62f420fac781059d075621c8ef3088103ae29c848f0d260752046c5231745022e2c6901a80c31c34735401580c205f400a80730ab6022c01d80610ad6158c2ca946903ea02345dc8b2b12d235a2046c1f528d200ec0468b35178206fc838838520f5023632985470e9615dc25e80eb0a1e2e7c0469565283a1c0c18b88c5143e2f1c3f681130f7a2d6417480a104ee079484e834f0e5e18ea075c4bd0de6151c2bb813701d62c444f381dd1186553442b895b09d103aea8a80eb03b907d62bb8878837722f48ef92d2829b19dc38a9298821b28d415540ebaa9a03aa073c6c70d9902365cf808d16f9025e3748fe91ec6066c0c28ef92a9a39a2046c6f330a2654a045c061002a01cc0be8377022a158c2ad854728d2022c99e948f28664f5c04b808d164e2ed40df89a8812f2ef41c2821d1d81023697f8b6917522f2438292850941022e1bb8115011636245e88971168d022e3a5857710b6022c47c8b3081170ddc08a92fe80c3005403985630ab615dc03094330116031404b408b802a01cc030808b0e96156c2b1943328d215dc04683b10b2a043447a80e705450436419809da32241ec0cc901e81171d2c2ad8563286651a42bb808d07621c84120920f2cb61ba448d818f266a022c04e947081cf596c374858b021a1a4c1eb853880c3005403985630ab61d2c2bb8061018a025c38f933d0eee00ec58d81770dc22bf4cb98b30812f039c4cd8b4680c304ec00a80730ab651a42b1874b0aee0184046c3b1232241ec80f81990a1e19245e84061802a01cc2ad8563011a0ec4a34856b0ad216543a58577241e21e447a82a300c20bc4b2d96a72db61ba40ea848f0b160432030c01500e60ec42ad8563011a16548c8874b11ea0a8c2c5965b0aee5a9c0ea810d1356123cb1080610e621cac04b410d9a8e1bcc501408d876251a42ca874b0aee0904b2d85712d4e1ba40ea808d1236123424793352dd223244e6839f073a44f404e808b0ea9039e43c862c813b197c32c8d2a811b144c6b082410b163622045c6f30de235aa00ac01508ea0fec306872100e616542ad85690ad656e435f86690fde390cc07821b194e3bda03fc68d1b45017ea1a8880802b0054039856b0ad2022c721805f29e205f4b6d405f811a01cc2ad8df70ad615a404582fb1c8648e400a85630b2a00140be94692cb615c42b7807f013a1cbca34814d1c8648e46fb8cb9262e0becb6e8c290d3a017c2db90e501ce08b43038423083245fa02fd469029a37dc65c8c292ffa4a543b590e501ce2a5c116805f10e2083c30240e7a25a0d6480e409d8e9624941d193f90fbd01fe2b186130e621cac03f408d80e615ac2b4808b1c8600549cb95588117005403985950d7e1cc439b872b011318ec84d407fa7a615bc0c0863b07a256fc4db401580e64e5c2b585690ab616543a5808912b227f41cf844504da53d4205801500565a9cc2b822309661fec03f86bf04921f7a044c0730ab637dc9cb856b0ad2158c2ca869d0e9615dc046808b05fa390c91c82fb2dba027404486d90dca1cbcb2d8dbd24be05347c18cb92d4e4c5c6128fa71852080442f4089adba1d2c16b834301121cd415d82c31f0623c4b5380e71f4e4532044d6dd0e9615dc778873b01121bbc37f8c271b7a1d547c188bd262e4854478914d044d02763a593970bee) (q (ReplayFast.packedGroup 6 0x54b9a829107264acc5bd811b0ac62eda040c0452d4e03acb31405d801a448c82e837b11661ee440f954d1e6611cc2c84027801a12642a385a4801b003488e808101723ccc06e9121004e03247ce402781ba009c887800d00ba1672064c14901fa032408c40dd81723ccc0408027221e003488e85971bde448c88f8f9d033a14642108ec68173003449096af1356273c0139675221d0206013910f001a1354b548f9d01024484270911f086202e449096af0d365a8a05cc4d52d523e74891800d223a3ccc0f88a6f222a009c88784d52d523e74040912109c2447c00683c701721454b52966281731354b548f9d22463ccc0ce800d223a11cca7688b281035aa47ce8027221e003488e85972246447c21080811e6607c43db96752229020607481ab12425abc34d91012d45009e1e98081004e63dc2cb8e7e804f02047ce8149001a447401381710172553475580dd000244842cb91230916447a05cc00d223a05c4013841b1e6607c4252884d109220ac3cf83dd001602e40ce912282e311a4b578f3308e6448a064c18b29965a82040d1232d521354006911d004e106c05b8f3303e20674239965c804f115408c400d81ee166c2cc9123223e44840a785190192443c26f841d004e3e74040960b001a20c422d8119b0c63aaa064d1230b36447c28c8599224204641e381711f3a009c2129863224a3aac2e284870316178c10d8195033a03247994171816e3ccc08c80f702ce2af411283c7009e10bc2cc859b223e448cb54810331e61354c318eab0062034c13e8425224a17141778433090e178c01689bb09f2078c2f3864b23b6102a08cd1230b36447c28c814f0b32448407b9115082e009c7ce80812d5202dc26a8f332c16153423c800d25ae218a05bc9cf2d5102060ca96b8804f146427080fd004e573c0ce818b01010096012905c811f0f1cb4a402789c23b1a012c02715f600947ce85632ee500960de85a32246023c0129104811f054457d8435004e02dc047837b02322a448018e03023a148c3d491150fa2013c0e480d11a01046628a8e03200601bc88240b7a20a0c848918025804e01bc80192531f3a023c1bd854b00fa02dc45985150a32148c88f911502e21cdc39a872f2cda13cc08896431d9239fc2ea855d004a00ac43f8b22816f009c03790031f3a054404791210f661f3c2a7895701033cccaa68eaa804f009c08c81bd0642426c0f98fa91b49009e08c81bd2136009ca1f838524aa4eba013c119037a426c1c290f502ae023c1bd81b9036e3ccc801912301aa153c3e787d10f521f6c08e8f9d010250cca9b8103036e400c1b5835921aa1e6c0138223044242a419d81d1129607aca1b826f1ca502063cf9123075e0a844968859016e3aac88e808129f5023e89081bd030e062487e8eab011e040c1f5888302bd0fae87e81bd030e023c266900307d6057a266c1bd030e43f4047813302320e143ee804486f70dec801819922450dee0ca912303363ccc882810927fa02440de837b030512cea42954d0c01122e28c8e1089131e2c781446d8cce2a1a228c68f1392390c35e4439896e57da1f2c66525e505ce2ad817310860f940d486d682f3156c0b9874107ca05b439184b5095e12dc4cb847502f1104e2bc93e687cb156c391817310861b742a0832c82c7156c391817310861b742a083e502c650ec03991da82c70f942ad872302e6210c36e85410e820924bf38163139216921f2c17307ca50ec35f859923b50f960b988430e06156c1f241738ab617cc0b997e70872042420941a39a7634cc5ce8d1118ba1c4c0d1444f975a16c45e344419af24c746b844398ab6200430c861b0c1a25dc2d089c31fa1104ea2a807282e717cc30c861b0c1a156c4d881730b4a42bc4e4440d96922ccc58e898d16810fe62c288af09ca46ca1f2cc870e810f5ebff88d687ab156cc6843d189c215321dcd23f03b249ccb48436f8d02083c2ef434d9e4e0d6478243398c864eba198c55b00750cb603985a08403080490f90fd29925d24a8a884e864f042c500831ba7fa5f5217ec8810dfe1754ae997d5066a3a4216ec10b028d0b3e23f884529650ab61bb98e684b7156c12d42a38e462a2214ac6552f290a3e17482e317aa0a3c9eb8c02851f0ba414785bd17cd0a3e1748ab50d3a281c46b878505461c0c147829500ad0a8e0978be1169a0d9cb7a42958e460c5c544428f85d21c5414788cf25350a3e55a91f5051e51ac5f3428f82fa282c5a641edaed60c0202bc1351a4e160c09a8d27052a326cbb58bfb160e1c0c0f68d29051e3434341875f0fc20e546928cc700ae0ba412a8b952a0e5e2214ac1ed1a5204d46938295198e56ec5fd97150ee2349214ac37705290a3e09a8d2703da0a8c1618c9b051e3484add8bfb1a525c546dd82ad1a490b0e1ca9708851f0a3c1518267026a349c3358a78855b199cc5b42a3998e07b469481351a4e0a5464d976b160e2fec0228b95037e481490a8821058604d42c18d26852b04d46938321088d0a3e0f68d2918aa1a141478d25052a326c1719522852b349462a81351a4e5dac5fd82dd160e07b418090fd32da0e5402283b2851f315409a8d27051e326c38198aa851f04d469398ad05ae0a3c663829517f6199c9c985f728964f7c690429583da34a412c81351a4e5dac64d82a313e10a3e1478a6b17f5) (ReplayFast.packedGroup 6 0x12e41b783890b3e05cc2c0812a86df01a402680630972013c025834d0a7a0654033836f0a8a1c7c2d2924f26c50dbe0ca836e87130194031968c869b06540328063039e01341a68a090032018c0568065003617cc02b803b142616340b9856302550d3600c801d00c602b40ca804900960d341c48e4b2442165448b831e871306541a6801900c602b40268069097200740ca804b009217cc00d801903060ddc0268563122e24cc0b99081022a0cc424e8a3286df4204519858b14c90136031804d003a01940b180c5039d0846108925e809b0134027804923c10d6e2228496809b013c028804d2c2e061400e80c5126a24ec00e804f07f6250c91083f7122e3b6a026c04d003a17cc0629080830b012402581dc82e7007400d8019032a060c024804b1516259443e8185070a41da026c01d009a025e0b980c4809b4e5c024801d29e228cc032806700c601a44a9801b0032060c1ad8a130afe02b4025836f1e7e160448b89cd071201344d180b50c82025c0cc8f1086df0194033806300d24e5c4a9801b0032060c024804b06dd0f0e00e857f12610d6e1ad801b0032060c1ad801d02e601121adc771009e01241ad91e1145a018c00e8065039e013c024804b018a14f42cd829686b71dc4024817d129e53c4516835b0ee2163c2c58a932b0629821adc771003a06fc031801900923c6c05a80ad141e267c742835b014225fa1d5ceed0ae90ea633b862e874b1944c6a437b809e012c1aed1cb207646e21adc25d05ea1a3c995433ba1c20d64895430980c601a4a3398f9143212e2170c137202d080e46992aa83eb1a3c0fa404d809a012434782d483ff58dc44f923681573c9423890ec810309f4889403180c60194bce401d806224740408e9f010200c448e80630032007403388e3015648d410188e50612262a040c1ff05c223bc018891d00ca018c033806906b6238c1cc88e906ce020419d88cf23ea4fc2040c0810a8a0eac489835d02ed0d6e0ff82e111de02049d08819266a1fe446b833b0a8a0eac48982c502ed0cee02789232dfe24641fd92c712250b860408031123a0194031804f00ce01a41d483a5072e0e54491817711c623a416d82512e2a0d6c19d41ff8102006c00c9242810300c448e858303fe2464c7c808105c2239a0ffc0310ee22472018c03103fe237c0318065039e006c00c804900963b4c0c1836f870a3b02018c1ff11be00c4491858d0b1e241c47d87e71c9616548ff41ff86f60dbc48c803112465bfc467877d2a4e23ac8fa88d310f619dc329806300323a244a288e324fe2434127866d290607fc2fb80ad2fd23f621b7c36f009200c4491804f23c223ec34192d3119e47d43be88cd06f705f4477436f809e01248f088fb0062248c02588df0b1e0d34769943f1d810d360328063039d00c60189397123100c638f801b003200c404088e70eee060a040c69d00c6019c15082e3010100c699e88fb0e3e01244af817d11be02d4018433b92260fec48c43278aae1c044a0832714290ce6a9c945f0a1614ec3859046859f1c7ca56410f821e3ab40c142919e26066c0cc8efa84fb3cc4238911a84470c048a0800a843b0b6c560421b85c605da0f8c04502ed07169ca83bb0d92071441141eb8e0626ec37641d98bf22b320e8c71b05c6204c1b792890c4e228a0dcd6532e9a24420d0d1030815061e2c78683016a0b3a0b8cdf72a761ce20a1c44529e21a3413f92ca825b14f436b84c33166504208cc505069104260df946b0f8e0682080c30100150376a2a94db0e4e042a065c5570075032619c94a6817311cc79d4025820200940a140a98db21422018c0630172393c0648f3700ca019c9a680c91e6e006c0188ef527ea0cfc79d403181923cdc0278f4d00963c140318149019604743d387ad0f621ecc4358031249e065405488b2806300c40648f37009e3d340268f2700963c142a987e51eb61cdc5238f528197013c7a6804b1e0a062c0c28f571e3e3d642cc848f0b2e148c14b853d14350326026804b069902e600c80ac8153148c7ac4081860e002a02ec42d0efe17a420f402783b259fa012c5350a6204b2005c027004a002c0069002804f002c8018027223e165c2ca905d224644741bd80a9010202e4799847300ba14cc88a8415043a21bc2c840b9836a12ca040c0a9004e447c2cb905d0016400cb118f9d02a2165488e80e306f6448c0e487cf106a02042aa85590a66445423796712d3a0f0c88740a98a2a0206013911f00bb002c6de9002804f002c801804b0a8e01cc006c10903525152005c133001a4174012837b001644742ca9123223e1464013807300921f9c49d80451bf243f2013c00d004a002c88e8595223e448c28c80730fce241a005c00b001a1264012965b0b49002e006905d01c600942bb814b06f6383c7058f9d01fa009c75586010392041c3e787d10faa1e7c3d987950f5220b441b9601023a12f438e830d32221bec3c887931142214c02e8f33009201cc2a384e908361154065967301521f5c255800b0cae0f7c945405dad3e24b4b348083089a116498280a2804f3e74013911f2a9a0034891805d0a4a147c07e905d01c6052c1bd8e0f1c163ccc23980810392041c3e787d10f3e1f8c3d48859023a644446792d50b2502060068025224601742919115009e145482e849906f604cc87e80811bf2))) (q (ReplayFast.packedGroup 6 0x1a04472811f19320e541cc8cc517f20b6c3d5411f91ca047c02b883906ca23040918bf9072e331208fc321160a04bc5c98a3b1712331446995bb0fda1fe45fc93b32e22342c02a8d168193047c68e83051a36084c68f868f11ca3e3c0644213860a326412f8d1503a63464582812f1726163498e88d126d6531208fc3051932097c68a81d31a32346c37a811f17f2198410985e11a3d084e347837f05d6331208fcd1b0d1e097c68a830519320dfc66281d31a3209745a98a6d1a1610f433f817d1726531408f858b101e347c1d3821286ff225c9d78d1e860b0c14662837f1a3a0abc68f870304be34540e98d190e3e54dc16e928d1726342c0b881372b210dfe182837f172654dc66281d31a32346c68f867d11ca0e64c3a8bf886ff0c14662825f06fe4edc68f437f9a2a16340848b04860b346c1828d1d0cce28fc2b8846c860b346c1758d1f04be34540be8b9303a6346433e8b050e321a3c414807505ae599a175c3a725cd097e0b18d1a83a7346c0e993971a3d074e1758cc5093e34741fd9675271e345c378847504161834344871702c6074c12f8bf9285e60d422488bd1a16314c8ef9393095e085cb9b863d0d7e2e4c182849284bf0fec30686890cd2097c9c995b9079a12d420342eb893e3474157c2eb1a360dfc4a28d1683ff19dc0ff418f8bee063c68c87130cfa0abc68d85f92536345c46791f527422fe4a4183fe855f063c68c867d0e260dfc03a8d1d11ca0abc5fc839907fd0abe0c7881d1a31063e0c78d17055e346c24f8402855f063c68b82af0807251468e42af831e345c32885a90e4217dc1578c530d2a17c410587172dfe2344467936b23ea4e749d08c990ada2fe2157c72104b20b8cb7f88d309ee0abc3498d0a831f1c842fb86ff031e3474335941a831f0dfc68d87210f0e063c5fc437f86fe233c9638d190e425bca1bfd1f50efa100c68e88d906fe32640c68bf88807100c9f88c988807127c68c92c7119e47d4bb593a117f10ffe64c830f30bd05e637a9912821f05e4554840315560ffc45e91df021e5bfc556441f8b2e00520bcc10f155a05e40bb8403155664241ff417988062aac1ff88bd23be043c556889d021e2ab40bc8a9f0b12058c551417982f210b4553841f152a100c55583ff117a4854462938b088a27f44d580c30802487c55093a115362a1c0348a9d0cca0c74bc6994d154905e62018aab021e2ab40bc970b07fd05e60878aad095e2a7c2c48179154510b62018aab07fe22f48ef810f258e2ab220fc40315560ffc45e91df021e2ab496a92d32dfe05dc3418aa914da111454f44038b06371454a84031532043c55694672e2a2aa2201c4032ed62a52201c70331562a740878aad15521fc41618a9a87ff043c5568a9d0cbe60f455084030e060ffc54a88a70bd615dc5528563243e172c54f94852aee5f9c5548aa305d212742c4863688072a7432f952515310ffe0878aad153a60f4550865f07fe2a6c2f58573154a1b0c36494830c26612490f85f71552227c4ae43ff8e062a74c1e8aa1062e487c2628a9f0dda0ffc3908aa687ff1ef4552839307fe17e41ef8aa887ff0c5c0878aad258e25f44698aa327160904b9081e512050e6eb8d92f7098a1bb404c801885cf0b8c00541b98b0238cc2d082e70b95043e9cb810f15510326064839a821f1a749db8aab28662a9c09d8f8f02ee5bf417181b91532002c55287bd0601006600c810e83d700640f5432d80320cb2165c01905950fae00c845087bf00642da4073803201ca00ac0190029004600c801086a300641a843dd8032294a05ec01901790f0e00c89b087430064c3e4037803200da1c6c0191cf90e2600c8d0086f7006472142fb80320bea178c01905e10dbe00c89e2869b006452b430980322872183c0190f7d0a7e00c83a085230064b40426b8032238201cc0190071085600c87fa8403006426e419b803227a20c2c01907fd060e00c89ea82e700644ed413d8032100a063c019139102b600c89ba80d300644db4067803226ca032c01926c1018e00c89ae809f006414f404d803209aa025c019134d012600c89a4806300644d0402d803222aa00fc0191339007600c9264803700b400cc049009e0064247801f003a006c49a401d8032013c0248296803700742f980c48033006c18480188037160c00cc04b0032007c0268063009e0124034801b124e422c90d84b88037012c00f801b129e00c4032806700c601a44a9804d097224c490f89370de62262018c01f0785006e00c804d00c601a43ba84b88033007400d80190096060c1c2838d003e01344a3803100c6013c024806700d202b425c8931243e28642e888b514f2080432a8917126e298c4a18307018e15f409e404b809a0074031806902fa01143f384cb0b2a47f425c401f869a05cc725819b052206142cc921f009e012c29e89fb003a007c034891707ce28dc2bd82148523066c1a6837a833705cc02780490ba2006400e8063009e05cc0568a191c960124b6c804b069a14f4026801f00d2066c52d8a6513f622d490f8a55122e0f9c51b857b06de247c18f829109c6160c8668a6086df1664c12419b809e05cc725834d003a012c2c68a13243e29342bd819b0b323dbc8d885232065066e1a6804f0092012c48f8ee90a2e14640cd8efc82e70d34026806500c6006c00c8069015a) (q (ReplayFast.packedGroup 6 0x103a0a6c14d093a070c24c8655307a2c4c3a985770ac616720a6c49d118a094424c814d163e00ec0e182cb10f64f5c34e817705c65b0c00585f72a5200b43a04251893a05342ad8b1f09324ab400682ca829b05340e1c49d163a4edc58f849d163a1bf402d960f156d053624e80e79f5e60f458996ff11a6233c9c591f52a4e2b8402d8ab7098a16042b18e8b07a6039c4668af281cf1ef44928b170e421bc4aae8b1880b7053474a80e703861c54174867725a655fc30a842d11a62344364823906da0efc3f6887b26d663044ca805b263d070e0a680e7075a3a541748677120a2404524931f0c2a10b411c836d00b60efa0a6c3ad029a2ccc1bf82c32e2a2b920a6c14d01ce0c920a6c0e7021e19dc0a688d3119e21ec8fa931f0932021c9d08af1093a070a043c26f010d070ebd58af281cf039c71f882081cf0ba41d6825101ce2ccc1df81bd0cee1c5cb7f83c911a62c8443d8563263e126416540e78e2a039c1e481c281cf0944b8a8aed0e0619dc5c488cf23ea4e8457f83ad1d2a17dc174826f0d3a0eec1b283b301ce2cec2fc8b410e421cfc492854709761b32073c6771712234499c858d0e2a094474a85f705d2039c1e084bd079204dc29783f128520eecaad86771712234499c8b4101f665021e0c65705d21c542c683a904a2070c594921f1d25070e33b8b8911a61fb474a865705d21c542c683a9084660741df83bb132a1b1c36481c1038608e45c488d126d61c5436698c10f1d039e38a86770a8e158c5388b2901ce60721d9c19500164754ba48073002a151c2b18b3314e22ca2085c3b1021509469ef8195075a3a542fb82e904de1a743b183bf077606f41b293b500161d04372946907665c5412843b38ac6065416183b114f6391c3734251875a3a542fb867715ca2b9c38a858d171217e44688ae926d64ce4390825102ee1a54a11975d07e204dc105852f0daa4c62128c677075a2b945c488d30cae0ba412883b309ee1a4c57043ad85d23a542fb83ad0bf24b1c46b87850cee234c43d931f09320ffc4ec8b3b0dfe0f541b283c1037a074a1ffc3ad258e235c3c28e950bee195c17485e107761bbc1b283d4875b0eb474a85f705d219dc20183ff085a0efc1dd81bd06ca074c1ea84990dde5b1a216c677104620843be91df32c250ba201ce950bee27621ffcb1d296e2d021d9d45924ea4eca1d6c3ad021e195c2c78e950bee19dc38b971513b213041ea86ef0e06565c57643ad82fa1c8c74a85f70cee4b4c46791f5274238bc2ad84c10e7d0c960be810e80b7038cbf24009808608c41928a41023a016c3d680090f310ce60248073009505e61d6817915ee2cccbd4833882f305e49db8b34875b05e459a939716610e9e269801a82f30dfc59887711666015c0bc8b2d128a2bda0bcc37f16622bdc1d38e8915760eb4597871302f2063457243ad8c12520c4ff8ae4874f0dfc598868300aa2c521c6cabb29062b921bfc5bd15ed0d7e12a983286a301cc07c85a68673194c44f88bd2a4e13642f58ae516422cb41a88abb290617dc02b979506710d4645e84d91642227c02b8ff70673487c58a42018302080218dc18100350c1633b923285d7130c09695d106710b3e2cc8072858f0bd412e984c855f0b74a3494852a710ab62d196d7119503ce34e80f284bf566cb0680728427184c35d41f18a1a13d4285407b86a201ec1c6414781423da20a0c14128d2051c0a2896f0a1a142c014807b28c506ee2aa84c3243e160409694850671021e34e82e9020101be04381f100de3134043855b13b220e41a6888b00e501be0378c4f042631140b18c4b0cee05dc0dd8c568427021c28a81f0810f2d740378c4f0766021c620858f2321042e2c69190810f2d740378c4f010e31142c683b32321021e391806f189e084c62187010986155c12084eb142a1ca41f8810b0636021c2b2421380de313c26598df0aca19f4389817712f64f04626406f80de07c40ffc3ad291d01be03793b9188101beac18c4b08d2523c19880512fce50cc03781b70e825a9cca24069830201a20f6c87b107e195423186a701360b5ca5440f381e604020c7c07503da314c171869d02020326064825f198903260648d1f00ea048c68e818f03fe084a0f6c1231a3a01d40648d1f0e2e07b412f8bf92e2a32641ca9729172655ac582425f824656ec68e41ed83da233c8fa81231a3a097c66241ed80ea0324b7f8d1e824701d40648d1f0cee048c64c81bb2a4d074e2ad82ca8247032468f80752dfe23543e581231726074c68a8b05037e5c020e9c0c91a3e0abc66283170e060a8a091c0c91a3e0abc0be8cc4819301d4091803b0192347416783650e3e34540e98cc503da1ddc5c9871d026e0c441af880b23ea097e9d082139b8a2fe20f6c0750d3a314c17196fb001607b464c41d38d3a3e3cadd828f0201032638f8075024600ec34e933d03a633149608c5305c6002cc8f953f01ea03220e9c1d30e3e0ab20e9c123018a2c12091c12308d201d434e855b2792314c171800b323e371c7734123a772342a08fc0ed058d032600a85a680eb346c9cb81d31a32032462986811a3e1c4c94c88d126d6048c0e98d1f023e34741578cc5042601d45fc421383a603246298d1f1a321a04389929911a61fe4a4040758f7a01d2091c8ed1931047e68d80c918a6347c0e98d190e26) (ReplayFast.packedGroup 6 0x52e09c8def0b3904e619681390aaa391a09cd171065a41c4723813909fa168c280915b004a404c0cc971b2d2a598c79d84690fb245b47618dc12da904e619684fd0a02456c83880d522e2009480991630a461f648b68025202641c40cc814b1d8637044ab845b0271055e01290130e6e498c19d4025838200946de415184820f9a06dd54d03cd009606d800d004a54c42d240db836e4552012c00d065a003483880d50aaa54c4006816502a2145401280da82a3545423b402582ca0034838815702a244ac0128fb681b7065406d800d20e245c40e487cf0fc6164206dd17103b6070429981b322c611e406d41b38366076c23491710a66458c23c85af1e75076e006832d28d200342349171036a3cec239847922ce458c2148407065a1654b8d41b3801a11a48b891670b4a11bc0d940db836a3cea06ac0db01aa05ec76141c1801a0cb20d9c2b122c50576895823102ba42d20cdc2312255061e7db859922da2014b1a417baa9a3cea0aed12b045608d411c90e121fa0afc8b9415588d211c4b578f3a829b105c20e9163078e456a09ec1db050a4c3a093c2430061039e28096a881af219c2a840a3878e121c2e2967f0bd2077c9ba864c810708f40184071829200cc0218417150501469bb88ce801f01c400780d72dfe028c04181c301ce053434e88d3119e20fc99891f50efa60f4093813d0aee476c0be864b0c862bfc02897e706220de40da81a9036e05dc0e982d10852647209ec4cb0e4619544aa96c916760f4c2ad953305fa0fc42fb860b11622d02093c8cf0efa234c43d88450146020c0e180e7087e19e40a686550d4260f42fb8b330b12173423d8b4107e21c84a11817702fa0df457f40a38106003c0e180e7029a2ca4b7f88d310f6049c5908589014606ca093c6550cf2234c43d86a705ae285c2fb88cf0efa21143a3843f0e46132c2ad805107e259d423e82fd01662c8ca2186d331aa15dc1528b25030a09940bb408381ce05340878083024e163cb7f843f0cf2234c422847b07e2014206bc1c301ad049e0e18071001e035e0a680d701cd020e041810e8147003c073843f0cf20534093408381ce01c4051800f038610fc0a680d7030e05dc09e8083166504f60a680e7038601c400780d7087e19e4182812791a6233c422887b0efa11ec50b983d07e217dc7a08e1281af19e432a8b4916561bccc8d983d02f615e4b638b3d118a17dc562883f31162a02051c58f0b162cd2007c581038601c4007856301ce19e40518e8b0ac6035c59a9419098a3ac44eb818502fa192c580813d0632049c0cd96610e221c840ac946b16860d1c40c83f72e72078a09ec39d2ba2056206bc56309d60bac09e85e4814701c4007856301ce011c0518723064d028e0878701166a50642c58eb10736521439088071685011e2b18e8a801f003c2b185810499003e0e180e7029a011c0078b33255617344698b4110f61c841db86950365020e21f92ab0b9a061c469829d1681011e07385890b1e0c941bf400f81ce158c26a843f0cf2053432a83970e221c8498483a9000a234c468883f108a21ec9b5847b08fe285c02380d7083208dc2c08e8b01460f4c3c7815508c2056c041838d01ce19e40a685cd07ea0b8c2ee8361062a0c4c00740a38caa053407383970e220ea421f86792612234c422847f10f6285c23d883f11ae1c8400285630b023ac4745811307a61184041823701ae0e3402d82e301461e843cb81372a560db40e0815c871b17dc59785f91f7a016c1c68b2c872f0e5c1bf84c5124a3ef457243978ac61c0495588d310f6285c159c5f70e710a767a48176849b131439191db03360baa09fc337128101c609f80cb00e2039a0d9c9d502ed01c6380871f065e528c1a68073049a4f5ca19948f036616640388297142a05c20ecc2b3026e162c1fb898882f719543dd983c827f070c14e93d702ee4ebc31c813f0b320cc438f814d01ce15dc1cb9433087e0e645a082e302f6076459d417b8cf2195437f85cf0e721cf452285f7005a3e6c0bd84e5222d0e660e1829d27ae05dc0a680e70aee271c1cbcb2927ae05dc4b087c301e61bd437889ed15e90b0e2ce85a131b237f214ec331275e523c321859d0b4215d407b89dd2d7d094602d8ab88387160cc7c81c30eb205348b381ed8b2a0b3a0e1c63d0d3a070c0f6859b01ee12e421b8e830ae907b60e1869d276e19ac337863901ce10fc0a686550b42156c2b18569053a0f64c008251158a07b42c48aba84a3039c02d82e9167a2cac1ed910d1e5611e4b8d8407220d07b633c8ac52dfe234c422887b08f663141f885f72d22175a0e1c66f0cd6168ca6e859d0ac65ff4534413f866201ca073c0e7163a04fc9db8b1e83634f5c0bb413f81ce2c740a686550cee016cb7f8ab711a62344337887b26d65fe435081770bee04fc58c8695149e5d7421e820b04e22b841e583990aee07b209fc0e7163a016c55b814d2dfe234c41f865510f65fe40bb86770d4e0b5c35085f70dfa19bcc6a8b1724120f4c09f839715e6520c57088cf23ea27c431a8a5d0aee63e209fc66f105e52a42bb845e81cf04fc0738b1e827f06c4c0594330d3a5f9c4c3813e83631c7c0a6869d162a00eca1993af291e18e40d8859d0b4203dc34584b9086e173ca518b1708262c4a0d8c0150b32470c8de85190a2e40c48d781b10052))))) (q (q (q (ReplayFast.packedGroup 6 0x95401c80a10ebe0e5402281010e061d6c333864f0c720f2ca038121177a1b3c08e4121837e23fc145857b1ac904765da8ba90af60f6c1468e591da10406073810100721c0c3ad86670796047c08e82e9028e002cb9a91d52e9254546da411fae361c0ca038563098a0484a13411d8ebe0e54b8d811d01ce040401c83cb280e047c2b184c51d16048645f95ef2811047e20283ed249216f45f5411d81ce0404381875b0c7a1d7c1ca83cb280e0474202971b2682476c1d88b59184604dc97b857518320fb44b79928823b039c08080390e061d6c333875f072a0f2c174814700165cd4b5391d52e9236d4a8a8563098a509c2d3842f117d039e3af83950072039c022410180721c0c3ad863d0ebe0e540808107a3b60112080c7030eb618f408091db00ad0406080810707960a3c01c87030eb618fc31c875f072a0ec408e86770e2a20a42de8b7e823b33446018b9f037e4e8409b871d10360adc3e5820b30ba067a080c3cb051e1c0c3ad8667020100e61e5811d00722ad402d8107162100e6083811f023a1d7c38181c30eb6199c31c839507960c84a038121319e0ba4b8d91fd00160fb472c86e323aa29a401c824a82435bfc02d88d311a210145598ab9271616a437b935d0bee27640bc84bd01a9047e08e921f038504763af83950e061d6c3338afd07962b0412a9407167216a45869341168e0d7c58d921f23fa2c9c25d8f74823304ec1d841078e064d043ad40fd82ee086c10e40e784b61d7a06dd3d330021afa06cc01f0d7d0336066868d1455035e36f8eee811f05b4047407b8e0601ea06ac7491e19034e17181c4817711746ff40b984760ee205bc1b51891028e0ad97f2811f05bc677406d9ce24982033c5b30dbe1b94135873a80b3003c56f4027a25e3f0c8c4917d2306461c0ad84e5078a57548c840258b1a0d72010c66504fe41d200bc0e9035e4ad2004c54b039d0006004800101aa41c2000c009002e3cec06c916700b200048b580252026000c7db80fd02923d7cc03806d0f7221ac1e880b8802f55340048ec300b2037c8b3800122d6000c01290131f6e03f47af8186801300040128f5f0042002400b800122d6009480980031f6e03f447e8025004e02dc7604027804a601c07489dd22a900860048017000245ac012901300063edc0a4803300865a4c895800122d6009480980031f6e05240ae915b302e153443287a906d2048200bc00122d6000c210841d084a105c8b3915b22e6458c23b83dd22560094809835901464382004c00122d6009480980031f6e052400b802722c6105c06b800122d6009c8b180031f6e009480981490fa62134010907103923b048aa85b9001600240384021800245ac0018fb7002e0084270916d01ce1264000916b004e458c20b8155094a12a4007848f13562482013c0010006005c0108a7d302d0086000916b004a404c0018fb701fa573c3da8421083a109420b814d032a459c8ad917322c6171424380a321c20d648aa912b023e0f747604017800200947af4001804a404c0018fb701fa05247128e21000241c406a8021002e009c08381c90f9e1f443d987a91166047425e86fb061a0da4ad6912b0ffe1cdc194823322e5009e033802722c5019e000800322e211dc8b381e720e2035401290131f6e29bc0bd4027800600040f380170856009c14480f100ce066c85a4027802e002c1148237045e43848b980272169005e010800120e20354012901300063edc0a480330086023c79d801708ee079c8b380db22e21e3423987a3269e02ec171993521f9005e0478f3b0042000483880d5004a404c0018fb701fa05240198043002e0724b4584d50f9e036c3d99167116616548b8916d0a462b4c8b1967522b5023e010800120e20354012901300063edc07e814901a6036c8b3859508ee45c48b681c915a61f3c8ad87b311661454291808f22c5036e010800120e20354012901300063edc0a484150846106c8b1917322b60f1c06d81c90f9e1ecc459851502ad036e00080032c96098a069c021000241c406a80252026000c7db81490066010c05b968a804300040104009845208bc8708a8521690006012901300063edc0a48033008605bc2cd859722ce45b4069980701d24554490954d2d5e16e41648ec3100a11a400590e101be115c000822910a2456c20a842322c645ccaa182ef225642d44c5800881a7165c001883d01a6165c8b691710b36459c0d58f3b24d6618c76140d3821e165c0b780032482201205bc00301b500868388025202606648b84003816e04e401091672d52000c012859b059e58ec7af916d01a606b48aa40d3821e2efc2bf8134816f04e401280b7300d02e62cc916c8043008424c859d0272618c7619171004245b4b548025202614048ad841b032e02dc79d4021804a404c09c81032a8e45ac0a796a90a0a456c26a80b722e23d7c79d986301a63b0a001c139004a404c28a800322b600848b5814f31e65aa438184d52822618c761859922ce037c05b8675017245c2069c0d308e619d2073c59922cd00862aa96a90271000e09c80e7004a14f421383c70272000c76180ef0232167454794fb29ba53f41f4812d0046008433681730905000e012853d14fa04e40b380250a7a052c07b8abd044a45ac28a901331e65aa405b92eb1e76601c069800303fa109462c83dd22e5) (q (ReplayFast.packedGroup 6 0x4e5c0ab86bf0e6e057a044c15d0aee519c0b198e909aa4e5c0cc81590112066c2c690db272e15a42b587370d7e50ec74d84b7003e15d44cb82452e36464437581e300d20ec2044d3970aee519c046857d0af6426c69d87370b1a02220aec4d50aee519c9cb819902c663a40bd81592ffa15a42b585470b365a6c0e795150d7e39943c0829101d217dc39b872b0aea368437581730422611cc759581034615f40ae92bd12c5068e2bb819b0b1a1e74ac98ab482e713542bb9467272e06640b198e902e602342c6819a832f1384c7041598aee519c0b181970d1e16742d08801096e12d414f971b0aea101c0b096af07f6067c3a0861b0b924fdcc74898f1b4a05620cfc59d096a16841a6802d2875066ebe98b48833309d408741978aee065c2d0415f876a057a0cbc17b09aa0664c0084af096a15dca338163272e066c3a0860d0c3654ec4e183c3076a065cc74419b833212dc25a829f0aee0d34016943b0ae906662bb859c832f45d426f9188830f1afc35b86691cb903e60178245271e599c24d80f9096a3b7452883890502290a0bdc4d5271e15dcb8d8fa707ce10bc2ce417382ae023403f856b0b46379cba4807f272e519c2b186bf19b218349e9879d16122c3c0c78b0b16221bdc9d5415780fe15a42b58563096e031c0ab856b042a50ec03f94670ad215d4a898eed0712091442e83a282af519c17d80110486391c314408d8ad6055c0b99749011905ce0ab808d0ad6073c074807f2e36166c35f860d02c659ec2fb85631f4e4e3ca348e47272e519c2a3826d02cb225413a815b101a05720adc57f0afa063a046c07f2e36058ca3485631c8e519c2d184af0b5e5b5cb31831f0eba1d8413a8479011a38e20abc07f0ac6055c72382ad0ad62224058856905f619a493b939700fe519c2b181bd0b36618cb8d8fa702b5055e0ab80890ad601fcba485631c8e0ab20abc07f0ad6158c395834302ae5d2415641578ad6085425b85630e56058c398861327a618340ab939700fe519c2b48e650aea168c37581bd30c603a4248815b8f3a063ccb381a282af01fc2b4856b06f6022410a861b07d612dca3385a301d2394caeb408980fe15ac2b186bf2a2a0222058c68f2bc610e410a4089896e166c058407f8b06165c00a85950aee15a42b585630a8e058c044815716522ccc587807f097a0bec0ad415782ae02242cb80150b2a15dc2b4856b0ac6151c0b18b2916662c3c25e858902b62c741bd82fb00aa27f40bb8ac3167602cc34286f707b609ec27488550fe9055e0448597002a4e5c5a440898b2e00549cb85950ad215ac0b180c501120bec0ab8165257a2f4c6c5858b1ac505961bd96db13f902262b18163018a165c00a93970b2a15a42a38cd90d7e17dc39887370e5618340ae90db002a058c95e826d08160224b53415d9a7635e46c58a391b2d055e2b1856b0b2a165c00a85770ad2151c0b1815700ff4e5c5a48b2916662b0c5878715097a056c1bd8177116e1a14a69820b11a6234423a87f926722d0413d84a1016601fc58e415b99b21afc4438b3a82af158c2b595150b2e5cd443e8e530c8105562b185a4829700542d141478bf2212a09cc65d1ce501660a3844500b22bbc0aa813915da1bf4a338aeb2dfe016c4678ab123ea3c1cc468add26f605da09cc05915de051c0aa91ff15ca1c543a581572aa62b8c09c86f31002052a0abc15502ae2bac02c8aef028e47fc572810f17de233c3be921f15c660f456f4157828e05548ff8ae500b22bbc087858d243e09b4a7884af2cea55343ce8ade82ab05542c18aed028e487c13694f102c6005402a8ae32b9a2b9456f859715ce005c1ed91a72342146481241558b062bb40a3805915de2bac90f8ae305ca2b7a0a3c14715da2b7c007877115d5051e0aa8ae502c6051a0aacae102aa1704571415580b22bbc3a586f315be63acc36414d873a000202cd39715d64cf402c414795be003c575413982722b9438a8aed0de6051c0a5d81d15d5051e09c8ae515da052c0a38ae88297183423a856b095e22241de94f0828f1c54379867d0ad62224c098ab08273156c57687230de647fc26585770a7e5114c928aea826b10a430c86be825b5f9c0d481d282532c3c0078b4482431c7c295411d831e039e7d4973501ce06f408e85ee815f1c1c01c8bdb015e10bc054411d8072566c57d80e6820f00e4acd85a681cf00e4b9a80e731e600040f983fc81cf00e4073925324ae5824383963903f61d6c1c286670d3d039eb9a8db52126039c08e946701360284b848387070a041ca038039025e440c1f7969b0412101437e88410c3a1c843768a69023f03dc2cd829e823b00e42044107807263cc09794070203440c2b184c681cf302484940af807204a40988029099222fa01cc0390e061d6c333875f072a02bc08080e7171606fc1e58bf1199a0284a038cf92e36047c1f68ce707b615ec83f94dd1da102be08080390e061d6c333863d0ebe0e541e5811d0242041c0574121a76e30ca057c11d020200e4381875b0cce4d0408f8d391aee2f442bd80ae823b040401c87030eb6199c31e875f072a0f2c08e8bff23b6011402b88ff17350476381875b0c7a476c08080390e061d6c333875f072a0f2ca038045023a1014b8d811f07da492460a411d8ebe0e5401c804502021c0c3ad8667280e047c0908bc30b52) (ReplayFast.packedGroup 6 0x128c03b8c90808316349b6889c806f63a45904025ac921cf2011c0e7031e00e4b06801d02de009200ec023003900a65348adf16122ad40f4960d2d365d241048cad218a433c2738f8c804b53745348039280e04bcb4d9749039e082400580e9004a046c7ee8fd31f9239847c68ef504e611cc14784a6804b2f8416d828f186e327433393068047065cc12401da3923f540c594dd1dc1004e00287410c32186c1e186130c1a16ccba486ab0d62059c0f0834f24be04f41439785201e263c0118bd7263500161968005002603a4a7840138d1a12bc0b68215039e3bcc9768186800b0cb400e800502da085400985990d7e00b401b8025039e025c0b18365037a05f40bc85890e2a5abc0d6824905ae191403e870328a2226c207802b043e00a4058817707ae534a012c16d039e025c0258024806f085435f86670d6e0254bb5807c804b2c740be89ee80270cb40b68005039e025c9cb8b1f065a5abc196801d272e058c0b68005039e025c59a8599042a1afc1248e830026012c0128abd0e862cac2c18b4902fa13b2012c32d003a166414b4005865a007407a81cd01d202240128005021e058c1968599272e1afc7328cd90c1a54ec0fa80370e661cb416e829702c60d745d140378b06275c9e980370e264af414b838e806f2ee42278b9e800b009419680f501d200742cc808903ea1afc39981cd02c61cb416e860d000a54ec2fb8cd91cca03449cb801300ce01042c5858f0b06275c01b8d8a808301042fb91b3091222bc0a78083012602a413e8071045202aa054d113235643a411484212d25024e33f88b9251223445c440838b0246cc9e983f90c2235a4639878f07ee0b7c8894067865a03d400e85990d7e17dc66c8e65272e020c2c189d700ce358a041c32d003a166407a86bf0bee33647328163010616342c189d700ae35246a799431a79020e0128713065a03d4074801d0b3202240fa86bf0e6607340b1872d05ba1834a9d85f719b21e04077835d00ae2c546318d491bbe1da432d8c0711a619a414d984d2716079419e85bf0df23292012c32d01ea03a400e8599011207d435f8733039a058c39682dd0c1a54ec9cb8083012635740128d4a8127024c6418f4b1b09024e1da858f11350226196801d0b3203d435f860d01d205b4af08979131e3baa041c297174d019e6a387f71a2500de02b86251ad1007600e84b70b3900a60168e5d012a0b5200ec32d02da0854741819f0ae9004e0b48013059612dc25a80c7048a01cc0178389006e57aa009c16902c600741a495eb068a49b40958db706e255dc1a094510052031c00983ed0d7e3bcc0168e5d2e9210ec3b9840e802702c4af68013018e061a00ec0670e0200749e384c512d9007639686bf096e12d40f6801c80cf05a412480f5018e085477989d6809715dc02585630b3a020c033804b0ac615dc25b84b50d6a0e8474194608107019c02585630e0215dc04480830c261cb40f8813f0b59020e033804b0ac615dc04186be8113019c02585630aee169c041c4b7096a007601b87010cca4614b18801d2a7100de1c4870103e205a452c803702a602a2033c04b27aa33fc30985630aee02a4b8d95788097019c2bb818f012611d41fd860d2cea012c3a0856b0ad2022462d84b701e1012e2bb809308ea058c06c81272b7219a4c0794f1009603d417c80830b4d012e0938475047e1c84024804b00f6321a093c3fb08ea058c25a84af080e0ad41e68a5081b3024c2bb860d07f6058c35f8135095e3812049c0670aee519c04980d9272e35e206cc57701b215dca338067012635c40b18d671a8a3d142bb946702c6019c0498d670b12063c21f874702ae049c6b887190b561afc3a0856b0ad20dec17d8c71182e534c331930511a5055e2bb946702c6019c0498d671ae2063c24c84af1a8a10fc1fb867f272e35e42c4847b108a234c22041278126019c2bb9467272e35e406c8d451ae219f40b18d6707ee049c0c7843f0b1216ac75492ab1e16260c4698c1704162114c32848119d202cc0be81f505f20924927804a824f019c0c7843f0aee519c0b18d670b12126423d88450405041625a85c906f615ac3a040f181e229a2049c57700ce063c06c939702b6058c5928b2b1642384c5898093087e17dc08284992af50416033818f087e4e5c0ad8b2b02c62c842c4867d0e3216ac32f87450aee1afc3228e570eca082c46988451126120405982a902ee1a3c17b82f905aa01240258741035a261206cc163095e1a3413688012e360754205409380ce056c0b18b21272e2cac592897d1625019e2bb81590022019c049861b003e168a049c01102b215a42b5857701261afca1d8e9b096e007c04481850aea265c1229898812715dc008815900ce629c9cb85690ad6058c1bd80d90d661ab40498deb02fa0eba06cc1590aee004403385a2810748e45398ef707f5019e2b4856b0aee166c0e682150d7e19140c28127010600b403381e2811350ec1d5401182b202240b985690ad60becba4857728ce13540cc817b02c600440ab87310e56186c5178ad7020a26e427d80d882af15dca3384d5033215acba480110ad20dec0b180d71dda47f498b8157003e090c1a594692a2a03620abd7490aee168a06cd8eb1f4a311a008c5770022168a044c15902ba02240ab909b2bda1cdc06c415782b215ac04480b102ba))) (q (ReplayFast.packedGroup 6 0x8f466883210b6e27044e2816b17ce09346668085814a021412980cc849b0154076424b8ae6187c969424380964e3c01780f70c26179491f8e4881db2bc411e8cd11986003402b85892556234499c823d19a21c5c66182430aca03b4666800d00ae01141fb897d16fe17dc09b852d0a8e009a076ccc3049622f48ef80ec849708f4661816b0ca6090c2b285612aca15cc0c785770dde00341798057008a05041fb8b7f07620b82121ccc3048633340b5865315e203b4467877d2a4e1584645818f0e0617ac664860b0e425282076c23d19a24aac07642438c1a2bc41fd8163004e025cb539662847f1834025802700fe46320ecc20f0d02076211ec71f047a4c0c666423d8d3a0cc49eb832d00de0b8c005823b81ea54fa0d5c30d2f89041608281aa847340b44c99022846b158cb5442318ac63ac2115c73d07ba1ce2114c56f124907ae1d381ea844b250419b85ca80e31d14a44401d803a01c210ec01d257900de00e803680fb007403e4129803a04a210dc01d0819085600e89e0842300746d24209803a64da0fec01d2ef507ee00e894c83ef00744a441f5803a0e7a0f9c01d177d07c600e8c7683df00745d541e9803a2daa0f3c01d1585078e00e8b3283c3007457f41df803a2ca20edc01d1681075600e8b1c83a7007458741c9803a2d120e2c01d1979070e00e8d78838300745db41b7803a2f4a0dac01d169106ce00e8b8c835f00745e541ad803a2f3a0d5c01d1b1506a600e8d86834700746c9419f803a357a0cdc01d1909066600e8d9e832f007461a418b803a34120c4c01d1b31061e00e8b7a82f700746594175803a2e720b9c01d193d05ae00e8cce82d300746104167803a2d5a0b2c01d0ce1057e00e8bc482bb007459d4159803a35d20abc01d1acd054e74b85db1d49053e00e839c829b13ccb3681e2828f00740cc413fa43e16bc2b1859e827b0074bb84135a77653642d3413185420ed48c6412f870a0002096cb03001e2c6a04ac01d0129049e00e814c820b007409b8bd282031be436040f185b230ca073d9351399035625e86f701a9019e946872500cd038e389814681b30a8404340a58cae0ba438b884b0cee5bfc469887b263e108c46b878511a24dac3f697152afe02144ca8615077e1b2412b825306da0dac07198c10f121e543ed80a501b1037e00e83a2810b0ba432b86770e8e3a5430a96ff0e2e0db446988d1119e235cad287ed10f64dac3be87850d8a1b244ca9741263e55941df98c101be2424042818914ea54f2066c2e90cee3a5430a96ff06d60db446988cf11ae1fb443d877d0f0a4c7cab283bf0846071c0c4878918ca09da063d3a123ee2272057cb27001e063a00ed3b70ee20414066801c80731fac7599134805305ac2e1401d9b8a160c01c801d005202bc2c197350bdd00a600e93df1b8a039c07885830072043c0938a31018e00a48ff97090b4207cca34809c818f2ce4560817523da07a49d34029801e040200ecdc527be03c42c19103007258341f7801d024e5374063816f0b3600a2093c251164d031eba593df00721bf4c7c96b7018e18e40f9811d2a924a4407e8eb4823b05b4093401d80720474011816f0039049e511808e81db003402b40e79b8a160c01c946731f218f48ed805901ce2dbc0768c9c820f00340bc4105a7be160c066810501e20474006812681e3160c01c856305a61c1c90f85cb01e2495cc6c8106824f160c066810501ce015c2c180e700722e7c0708ca0820b2c443b88b4727be2cf42d485830072016437c800f243e47fc22293c116562cd498084bb0cde2b1417491e504f221dc31995ac819b05f4066844682032c4402d8ab481f31a74180821b001503de309807f004d03c6c79810081df0ba433b88d311ae21ec3c2931f246e0efc1dd842301c608e4bec40ed8cee0a3c02b8715105103660f7827680ef59d41f38edf00ee3b62068c07f00e502060408631060503362c1803881970e4c00040ad8d3a1604065921f05850036bf3800d0352156c196400d801a5f9a04cd7e7001a03348ed91ff02fa190c0db945b0132003c58885bd15e1026606691db01325c6c0978703015a0a8a066c1ed0259003600695310659031e01c8362815f566c063859d0b42059c057960c818f161c12f40bf8432006a033d3b90d2e1114b5380670a72657c2e840b18d36178a01dc03b065900ce0a48032815712140768a87019902a603991da812b0e7c0004093801e2c42019c04300660d52046d48528bd02260028cfe80bb1994347861300aa03e4b3381050d6d009e0028740804704bc0e791032d3601940448023065e4edc09880270b2e024ca47402783261d0437f93972866437a011d8f3000202240118027001a4362013c12f011a160c0448023039e440cb4d80652e9205141ce83a304c217043a080e9004e0a646d2860f11b5009e1ce83a304c203dc074812f220619a433683ef21be369405f802700ba236a046c023025e073c07b859c804704bc0e780f701d2440cb4d80652e92165c2b1813100460234049cda5100902362cb8805004604bc2ad94690ac6165c881839d074602348c883770a8e5c6c1f380eb00d2045420388f70bee1cc40fb81648047158c2cb890f06c656ec011405f80be0fba044c12f0011020e0b684f280fb362c6b38f51166501c66598cc10b1a2dea033d40327de) (q (ReplayFast.packedGroup 6 0x27c2029429185d004600b988529621bccac280111581005e0068031016e00846118017181e162c25e88bd0f8a230c99c8ac5037e15f48e781ed29c2470a00bc021000207d406f8317006202dc562857d037e111461188c90f0a5bd41df836505ae00fc6198223151a21cc0f681650d360b5c22284d50a7212340a580c12cea005c6d781cf069e05bc2e3940b00f21464753403f895e1a3435e86bf0cca300c2fb8be2804322f48ef84d5006251649639737001a301c60e84450d263ebc60f803f095e53c40108405051a015c1ed919e807f22f48ef80312e6e5164963800d180e307434984990a7211144b3896b183e0084202805707b615e4ca1995904662aec21188c90f0a230c42b81bf2dea0efc072934f0146045c01f40d59192235c8fc406d83ea249406f403181a62d6411e810f000201b419f80d50b0200545a780310c562d5206ac10f287e46342be8231169d01b6000823d012a0c5c006810f25be50fc0bf88db00da0d3c06a918d0b02551400a40d58afe2d32069c0af016f02dc0ff80cd825e523a05bcf8f012902be006809982fa024a046c08d1429004ec0080db2ffa004c2d34093808a007a029c5a901a9013e5608ab5243e003a00fc07b003e06d499e804f0251007e03d81d300a61d8c0068179012604a40ea801f0e42086c0ed81770b56072a049c07b00a6024c2de81c8812701ec0e9800d243e077c0bc8763003e015434694f10dc6057414694f523fa0f6c05b807f22f6405428c917680f7049c057809500a603340498b470096063458893cb167a23149de938b00f605da049c0cd015e02642348092819b000409380cd0e3e0cbc1998940819b013c006871f024e1c0c02980cd06621cf41b280d3036103360bc805317ca2c9a057c053019a02bc4ff8058819b02643418053003e012c3b640af8132025402980af128a2ce47be9483167e17dc4be8106815f026423496ff119e1df426c80af2dfe233c3be85eb013211a4007809516123df4a299483161617942fb897d09d605e204cc053012a03b404c812d0622628c38b89450de654040bb825d243e042c591409981da014c0b58577029e4cf45a38099243e03340bc414f81da2c6c58f83310e3e00040a7870303260d3439c416b81da04b402980ed267a2d1c2939564821719b453c40ed812a014c025804f0d962c7c02a80ed167a4ef40bb40ed895e3c2a027c71f003f058c0bc804b00a61d24085801f01da074c0ae804f0b52196c02c814f061e1be40b5933d036a1c540b685630b2e5ff48ab81de82db16a40e980050e8233dc2fb976503bd05ae0e981d5087e05aa076c01f0216058c0bc805301da2c240278059112e4e5c59e404f8e0600c402740ed82da042cc61801f02c605e40259443118a4cc40f380590e0600c4027873d0e762c0c2cd85f70c1a07849cb80ec8063001439b83710ad2166c01886be83cf012c0299443117a4854462938b0216630c0b18179112e0a4cab8817700f64e5c562404f99fe042c860873d0e76165c2cd861b009e29a20b6c4af267a042cc61804b00a6078459e9443117a48540b693a1158905b699e801f02c605e4029888902da159c06641e180a626b404a8f0b02ed007e00f84af059615ac4448094803f042c0b181790096007c58481d3160619643788755117a477c98192ab1621007e085816302f2014c00f81d5087e05742d4865b02d705ac0bb81cb272e06d20e5c43f0d06162495588d330ca079c78595e3093217dc306809f03b505ae3a482590d0e4e5c44982030369042e37f810a803f012c029865f003e05ac0bb89ad272e2c7a0b5c68f06de2c5ca2188c52716025403dc16b2e4e578a00fc65f0096014c00080950ea6053c45e888f02ee1a3c785816b2bc610e4123801f00f5042e9c7802f0c26461421893c70e760f94a1a833480a7014c58093970216095a029c255001a05e412987210aca042c57983f70b1207840e5825b15fa22a44be8e5711a217dc02993d515e9072e00681790e4215940858af303c22314233933115ea158c0e5425b84a6012c390856502160784121944315f1094e006817902162bcc71781e12556233c3be825504a62bf402594430e76184c57c42538216094a12ac10b15e600340bc92ab119e1df412a825784a62bf212ac1e1000a2bc42b1983d15e9072e0858af31c5e1cf43a087230bee22e40bc410ba67a2c0400681790396042c08741cba67a2c040f0809504b6095c12a81cb0b3a22242bb887915f9096e12b82550595095e006825503c215ac20f971b01d655242d14255a67a2c042578afd03c22bc490f82e515e9094e00780a484a30a9c781424d835a2ed4be38bbc826b043c58d8b3f166207640bb4073826a5364039424b835206b40cd819f03b2062211ec0df000105ae34786691e16245416340ed91722d0a066c1b517ca2caa052caf1047a33440b580cd014a332437880ed243e056ca2240cd999a08f4668816b014a332432c86f101da1c5c2f58e9d2b4a22f42b2868523be4604037889d00ae1634c918b7e814b08f4668816b014a322c37a957f199a00bc0f294f90ffe200c8ef88c3049502960b580a51efa2f9c07683210b6e08f466889c1138a021402a8ccc814b03b411e8cd10e2e05ac2b280a5290606342fb8ccd0ca6292c3c1884b00de082c16b869b04ba627ca7a82cc814b) (ReplayFast.packedGroup 6 0x20e3b181a9033e025c1fb8188808301040d484c5010624940e48721037e08543e640838352163404140418352071402094c4812f067c0cc945911a24ce43a381a9026e162c38e8721012e056404d852f07e250a40d182bd038a0c5c4a0409b833e0664a2c88d126d606a425d8925298a071204bc721035204dc0cf858b032a1c7426a84bd013614bc1f880970be9026e0d681a9033e162c0ac84bd026e1c7410580a30312026c0d180a70332516434188d10d9a4dac2a3836106ca3c72053c09b034606a40d6813702b212f40cf858b0416028c0c48f8f144d026e0d48159033e1bdc2d481ad026e12f42c5820b0146062404b871d01364c6440588ad0e8e4ebc0cc40a387ee19fc208409b861a0714381830b0136066492397bf0e061c7c16e81ad0352067c2c581370336033c05a8f0281370c340e28703041606b40d4819f02b212f409b871d28b21a0c46886cd26d6151c1b0872106ca1cf204bc1ad0b1604dc38e8691041206643b480b511aa1f2c0d34053835a05640d48097033e162c0294097835a0ddc0d48137267a06642c692df0762406a029d36b28e6082c99c81370e3a12f407d80530a5e06240d183f10abd021699e871f0ede50cc34c824a8107062c08481c880f304dc0f140658ab602a2025c017003d012604b8238808b09447fe4035a3fa010a019c24704d1002600080350ad200240e683c30b2e05bc4cb824504d20612004c033006a0e4c0b78008806b156c11a87350b2e029c00f8371008a00d41fe40459bce0a442ac80c4806700cc041833d0001010e2898078806700340198035046a05bc0be969b20920dd201ac01f008a0462019c03301ea092402440338b3600cc04286be8067012c15082350b36019485e8fc3001608bc01a918701ca0d9439a872f0e6e0aec4de9193203e108c02181490066181c24a87fd06461d9a032c2350b2e166c0b780c50046440cb4d8c5f012a01941bb83170e5e1cdc2b188f700be045446e8cb0809708d42cb816f00960314881969b00ca0ff2025ce5d0b2e002c8c6804b01f9025e3d2845b08a639b202ec02d036d00fe01f86690042043c0b193970286021c02e805701923e245cf405d807e19a40a18087272e0084087804b02c61c2445e91df01362f045dc8097178e017407b813116d9025ea0e83570a8e001201fc04b007e229c46288bd118e20fc8ef87c102c6000406f8703007e043c9cb809700ae2e7c38a81d725564b1c5af8087173253c4390860d042e030405e4097807e043c0258097007e012c0a581bd23b900862c081bb0096158c00280270b66250474585f70c2600841e98dd51775027e02591ce81371a0c9694097893212bc9098086810b1cdc00240519172021a023c087008e05d40db81f30e02158c24e92ab0b9a234c0d7887b0e420acc14a404780a22e7c087869d09ae021c2c0857f0ca65594462883f2d920f4c0234051812e021c95588d3107e24ac0878581098a4aac467877d09aa549c04d8b6f0e0601444be8b990ac61c847458225124a1ce478e96a72af1014695588cf0efa549c26a809b16de24bc2fb8051172e520c0428b4c80a30144955409ba556233c3be88d310f6211441f85890ca612742e682ff25ea0a542bf83f307ea08dcb64944307c2224430140979782021c34e809731b2043c02b857f0b02131424e86530ea6231441f96c907a6158c3874097810e015c24e8653021e15fc04b88a110761df4b649213108e510c1e98b5116ea514c5dd409780ae021c4eb844b0b02131424e8a1725ea17dc16b809713aa2d9204bc10f010e015c24e8653012e2dd4381857f087e1d4c8b288c5107e5b24231921307a6026c5a889290a21025e043849d021e15fc321864b0c7a10fc32983212a4e4594462883f2d92118c90983d301362d449f18dd906a6084498d4089a9a2043a043c1ef010e2e040448bad0d96043c2bf8b90811304ec043c089175207bc04b8b71013e2eb47c780cb010e00c204fc0891752043c0f796ff119e1df43848b90812f02245d481ef2dfa549c5b088bd1f1e477cb7f8bac8113058c5d1809701122e8204bc16317462e4402581ef0de660f425e88c310ae025c0138547283a13a470c8ba4812f07bc2fb861332862e92047c1630113158c380800500421cf2040c6ff0e060cb4047969b22060dd4672407997a236242c58d60805b4e5c00693d728664cf40f981fd03de06bc0d6833100e60cb40dc81c1005a057c2fc9921110a21d4036d35d02e900b6a19871f267a048437f86172a76064c115802d0101013e00880d3002e2b1201fc011012e05f400f4017801a0312008c031002e06fc0068abb002201b40188017037e0034010804e8023005c0188011037e00fc2628ab880db00440188017037e2ae201fc23d0062005c0df8925003d005e0188017001a004401f84c515723044b9b88cf0efa1c24091403f807e01b4000403f801a00c400b87212d5a2aec60e92c7119e1df43848056802f004405b8c19002e30cc01f8563011100fe05b80171866004460c800d1846008636c8581243e158c025948b284e17940a08eba802f00c405b801118320034611921f181e162c2c080170db2158c3909427185e17940a08806802f00c405b80111832487c6078c03001a308c2c5849d087e308c90f8c0f0b021c042b194270e720f4ca0c85f7157e)))) (q (q (ReplayFast.packedGroup 6 0x7dc02d8615077e0dac0e3886c800700f40b380810116000c0c38703062e01ec46b8785016a00bc05381f90156025c03a836500aa4afc05c8f1d0bda109c27f805e80ab02cc0d78055022901d61dd82d700e902ae02e871703d21e6c08e8448811f29e4043407b80ba1c5c969981f0d0607a40438445018d000e0b3805d0e2e0d9c46081e90006082c9ce936b00f5000e04b82670116017405981af0cfa548c16b8003015603ea01ec00101021ef40c383670cda0984016810f007a0e0c1da807b100653440e0824103e6023c53c804680f7017441288d107764b4cb7f92c705ae1a0c0d7808700f6033a01ec0810f7a061c1b3805d0e2e00f49ce936b104a23441dd96ff258e607c16b81af03d203c4067403d81021ef40c3805d041600f416b95230d0a19dc06481e8807b082c04087bd030e19b402e803d03d204f4342952305c6037201ec081021e00b402e80c9007a3d4434d81c1001a011a054d21f008d020604081b30b7a0172040c02d0762045c016805d03661c5c188950103d20ec40d7867d30ea0e04018824f011a03240548081247e61a208ec0b3027904661b38172800762c400140378d3a00da039c69d00e500860108002813f027c001408f811e000a01fc03f000503460688002822f08fc00141158486000a009c0130005042ec53800282131a74bb640538d3a014a083c801000500160028002804f009c00140ab8156000a03fc07f0005040634e812881fb1a74ba540fb8426000a07bc143000503d61038002806b00d400140f18322000a076c69d0dcd001e003800281cb150c00140e3831a000a070c69d2e9d037693b800281b709b4001405580aa000a017c02f000503564c7800281a7060c00140cfa0ea000a064d8b50005031e5438002818b1a740fe40bda9e2000a05bd397000502d69c78002816711d400140a9a68a000a053c6130005028e306800281371ac400140978d1e000a046c6690005022e3328002810b1a7418040838d3a4752040c2f5000501ee257800280eb1ae400140578e02023201bc00d006e033463c8b6d25be04dc1da901e806f000c03a858d0b1e07c4631921f18d61bcc01b805680eb000c0f48b650ca61c542c48087243e2d8c0bb857d1e521d5a01bc58d0b1e318ca22921f0afe00da039c23b06a254fa033c65101c5014e0b7811c808b166c115404387260802018c03102cd01060ca89a8806b05f41ef40298b520402001c00d008a00d403980031aca0114593804106ee04540148d7725f6233c3be870900e900a6022933d1f1e4ebc6a1804318dd000e90f85810ac63ac4001925731e600a2001c03500e6065426289250e3e1c84388870106ee045400680410b02158c90f82af1d623a2c0928003068e0e4c033866100f60f8cb9a8081026e0c6c134820b00a62d1c69c80f10afe39ba029c04100a60354ad288110d924c62040c03506ee045400680411b122cc402b970b0e1101ee0398195006a000c1c980670b021c0426289250e42003490f82f3055e1c7c3888377022a01ec02086610102366c6c680530271020609b80810fd23582040c1370082014c44e95a51d3a234436389d11aa5000e2c0856300063ac203dc00d008236246c08e9d1af501ce01a817d008200d41bb811500e62f4444e88cf0efa2e6c384810e80e701140378bb4806b00d40258073054207fa039c035008a01cc9eb8c6e80e700d4037c71f00e5010e0ec806e806b012c00680450082010c5da8bbd17a22e2c2628581243e158c7458897010e251401a9419018e2de45e1942900ce520c7a28bc88087003402280431aca33c46c4921f06221c5caf48d4c8087012c1d8800d026e4b7c03d8043203501ee022921f011635da039c4f10edd01be3488d6e80a71a0c33e8d58808b0114006806f06ee0454029804100e62cc4b85988480e7011403d805300825cdc467877d310a60f4586406f803e01042be804500a61c5c379806f022a525c30f897a80df011402984bf0081019e0088040808b003403d819500820114598857d2866360403383771f1e4cf408a8c751a9a083c05a806f002a5a6ca6c82211e4901be9f78f5480cf00340228041166233c49eb8c7512a2197c02b4045a7ae011400f807b032a0104c33806f00ce50cc66d81d90ac90116006807b032a3e3c38f933d008a50c409a404580f612f400680e1032a04dc99e871f1f1e0ddc08a9433008a319c61c8c7f0e0624941fb82dd08ca40a2022c377022a065409b871d267a3e3cbf194330f924ce42948547065a01cc4bc808101ba5db4022900080a70104041805329722d1a029cb47197e046c020857d00f6020c1bb811509aa014c00a960d1fb9014e0df80532c1a3f6a041c00d1b1201046839867168d01ee03d800d021e020c0428bbd0082619c99e8087097a1bccca48b8b1f1e2da499e871f177a01043a285d90e0a0fdc787888516f21df438193e902e20454008839322c102160878041010613545e89885117a02141268114810b477c44e407b80820034062817d00f5020ec4e804080a758247c04041801a01040d680c5039101060ca8041010a0662020c1a90b1a01043b18137032a4b7c1da901a808306a42c681950082020c0c58053044d020e0e481bf0352163444e81a90082056425e858d026e1c7446888d526721f2c29781a507e202cc041869b06b5) (q (ReplayFast.packedGroup 6 0x7b420f87110e42087c00380cb007a00c429c80f901e619cc4bd8020807b0c5c38189212a92317c5468053069e171c3a04007888a03dc05e80d5004e026c0038920804b1c0c1a7873d0e8200940fc87211bda036a00ec1332fce004c03c809900050026004859c8027004c09997e7267a005c0828003243e58240df803d042200fc00e804102f500f67bb90770b1a00f201fd33d002e000c09997e7243e00fc0e181570b1a06fc837403f802e000c90f87f28027487c99e8017007e000cb0481332fce0414021858d003a004c99e801702665f9c90f807d01ee041c072800080873efc1088fb4807f487c00b800302665f9c09b803d82ae046c0bd40398b3605bcaa480ea806b023407b4031914a07b408f91fc8023007c02d8fbd00b20e4c00840218042013a017cf9f0a1600e40c7402dae3601a2011d251080202fa009c16f0045000e001803f0006004c01680cd005e2df4a9388c3100600c40448bb88063000c01680cd005e004c5be96fd16da099ca9388c310061bd40d5811329f20794462887b271600c401a8bc7008600f45e64043805e00b4066801316fa000ca9388c3118a21ecb7e8b6d0dea200ca7c81e50356044c1338031006a2f1c2d48701117a1d1439082171cbe17dc55f83d32c5e2f04ad684bb0e8500f600186f500e2557425d83d30e8500d6001865310d2277c33685f713322e7c14a86a30d42021c16b849901620a64b3b81548063004c11e402f80260034018802f0e2a2dd2018cfbd000500be33b802d019a000c32980132536569446786f30efa2dccab285630aee015c054402d8026049a014c2a100e60b9a009c013005a00a409d8b8e805300343b18029005a004c001957f0de602a45c1402d805a00bc37191fd010e0334006810f000600fc054815b2aca231445e883f23be5bfc5cf8001254e0e4c018402f805a043c0018925098a134c0ad8043006200fc174802100d6002c041877a805b003400185810002005401683930062008401f402d8026000c5c296a7012a2e0c052913d07da2e1c74c941d234e1464a6d902480430ba407e800a8027004c1bb81268027043c01080130622000c0ad9414802700840098031000600b408798a308d62e7c05680e2805b0084009803106ee000cc51806f076200b49de8b6d007a03d2016c00331462f1a010c0030de61bd437886c90d86004c018802f005a5bc44d6802116e62ddc5ad866d04ba29e40068047007d00860018013006200bc01686c90d865bc4a819289135a00d40018021007b0034054403580061bcc3788bb1001a2d8c33694831efa2ebc12e8a790bee01445d9402f80061bcc37a86f1002600c40378bb116e6034c7be8bb313e62d8c34c9790805b000c37a86f1178e2df4336945329063df40718b9f021e0f4c2fb8bcd0e1215fc0e888c516da20fc12e88f3011d00a601f8002802709bc1bb80948007000c0af802f03820204016800d03e605d41ed84bd0052061c01a810f028e059c050801301a2537488183ef1da9004e00991a4805f00b402e800d243e160410e809e8053017438b874712ea00a44678031011a01ea016c00302be020402e87170e8e4a6c467802d030e25d425d802f035e00f40e087210e021bb418e805d030e5c5401882610e2e4a6c468936b04e2082c33b952305ae0314aa5924d042e55341c18204807b017438b929b005a061c1b3830d11a2200ccb5810e805f017438b929b11a24dac0c394bf119e1d1c4ba80ff04e21be41b3830d1006234c43d933103f607dc03385f9074a083417688b1082a14849f28149065500b60168081062e00bc12080a8805f017438b929b11a64e2c001815f038200f40d7802f0bee01b201ec5f900d900be01e802f010100f6040802d076a07a4a2080d902cd00be390870302220c5c37686951e825d741e782190635000e001803d02ce017433b87172536234c43d931f09320ba432b884b0bee4cc401781af00aa082c91f92c52a320fc431c863d02ea3fdc246808680ab017438b80032536234c01e816710f6015402f805d0e2e000c94d88d30ff200f40b3802f035e0b140f4867710f64c7c24c82e90cae212c03a82b902ce0ba402e81fb03ee05d4a6a8153014203ba03ac03d0006059c174805d2e2a061c38187170cae212c2fb86772536234c43d931f09321fe401781af058a07a4040826700be01d4042882714f10216041831701c203b4061826902060c1c095407594fe175441380e10015017e040805d0e2e000c94d88d30ff200f40b3802f035e0b140f482e90cae212c33b887b263e12642fb9715030e1c0c02a805f08860f1c54685d500160384653405f80ba1c5c001929b11a61fe401e8167005e06bc16281e910f65c540c382e90cae212c2fb80550d3619dc98f8499010201d4492872325c2017c005407580ba1c5c001929b11a61fe401e8167005e06bc16281e910f65c540c382e90cae212c2fb80550d36020433b931f09320c5c371800b00be109c0a8964280bf1c0c53f85d50c7a03842494055810e3fdc0ba402f800600b401e816700ba19dc38b929b11a621ec98f82e90cae212c2fb87f90e8e00bc51e8f6d076a07a4042808704f63804116402f8bb2017438b80032536235c3c288d126d600f40b382e90b6e082c950816700ba19dc38b929b11a621ec98f88d70f0a0ba432b884b03f6) (ReplayFast.packedGroup 4 0x640a6801a800f00242b4856b0016049c00b81ed000e00b200bc445000a019400487310e5615ac005812702fa2b5c00185a30ade28d41c5809c8017111400487310e56044490f8e47000a019400585a30ade249402598db2d4e03aa005c00903da018c8fe86eb127d0026002832c800f12c41848a2500650016010800503da12b4258829f23f900160028127003e005cb538c25088a001c07480911db207ac8819648800f0014006801f002e5a9c29c848f0d260682002c17d001a0084b4d9103000a036c01a802701464944003823c800b0024b4d910302c207b40c0817f000a002c08489851356008c09788da800b05840028003037a4cf417480250002032c108801d203d00960cb96ad02d100260108005243e618cb5484452e3647f48ff96b1020e1b7437180770056011400e80090092046401740218ab6165c0104005800a156c20f8021ae3600e2002d69b000a5a3c2d98021267a5afc8fe81ed004a0ed48c88029006d009600691032d3600140c0817f088a1a6c54689ab004608f4097944905061de2010c005006a08f2002d21f2d52003418b969b2206008401c806900560014012402b80d2487c00680392d52440cb4d8317088a009401e83731bfa002424796490451008618b870322065a6c90f96a9088a00ac268971b0dda))) (q (ReplayFast.packedGroup 3 0x445884007815e000c0ee80071b7a0b2a003d2df03da061474685a0800b001c004800500fe042a003c00b000e00242b4801303da12c48fe83891dd9004e222800500ca00242b596610132000c003801300c23a9a009c005088a0194004856b2cc2002c90f8e470ad24cf4009817d062e006460988a501820ce2009d661003e024c1d8801901ce0bc40fa400b8012005c03f8005002a002c2b5844500ca049c0be81450006001c2b4933d00363a9c00980788037049c0be93f901ae006413388a505e20b0406f83908033000c1da96db14f5005e00285a30017049c0be817f0302001c004856b03da5c6c8fe804d1dda) (q (ReplayFast.packedGroup 2 0x67480f4001801a000401d80b6800302bc0008007000a16bc165807f0b45000600080af000a001c2d782cb01224f74a848009184a007cb5398db024e07ac081872b0555002600280af001202bc1c38005000e16bc16593dd2a12002c2b7965b0219002e00280070b5e0b2ca8480bb027e391a004c00f0202) (ReplayFast.packedGroup 1 0x578001001600240068161000a5abc00183b1000d002e00480af0275002600080af001a058400296af000604bc003d1911e86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38237 : (runProg 6 (evenMask 217) (s38237,get4 s38237 0) p38237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  intro h27 h30 h31 h32 h64 h77 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R Z7235 u111 111),(R u1 Z4 1)⟩,⟨Z911,(R Z4493 u102 102),Z911,Z911⟩,⟨Z1803,(R Z5136 u102 102),Z1803,Z1803⟩,⟨Z2679,(R Z6457 u31 31),Z2679,Z2679⟩⟩,⟨⟨Z175,Z3783,Z7466,Z175⟩,⟨Z1103,Z4706,Z1103,Z1103⟩,⟨Z2003,Z5305,Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z6786,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4013 u78 78),(R Z7655 u31 31),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z4825 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2177,Z5579,Z2177,Z2177⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6912,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4185,(R (R Z7779 u31 31) u111 111),(R u109 (R u77 Z645 77) 109)⟩,⟨(R (R Z1473 u13 13) u31 31),Z4968,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R u112 (R u109 Z2375 109) 112),Z5807,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3335,Z7078,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7266,(R u65 Z28 65)⟩,⟨(R Z968 u91 91),Z4533,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),Z5163,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3827,(R Z7502 u30 30),Z248⟩,⟨Z1129,(R Z4741 u78 78),Z1129,Z1129⟩,⟨Z2040,(R Z5362 u102 102),Z2040,Z2040⟩,⟨(R Z2880 u64 64),(R Z6820 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z464,(R Z4046 u78 78),(R (R Z7684 u64 64) u128 128),Z464⟩,⟨Z1288,(R Z4859 u78 78),Z1288,Z1288⟩,⟨Z2204,(R Z5674 u102 102),Z2204,Z2204⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6953,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),Z4250,(R (R Z7811 u64 64) u128 128),(R (R Z728 u13 13) u31 31)⟩,⟨(R Z1551 u78 78),Z5002,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z5981,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3384,Z7121,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,(R Z7401 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4573,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1881 53),Z5224,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2742 117),Z6713,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z317,Z3875,Z7541,Z317⟩,⟨Z1163,(R Z4764 u78 78),Z1163,Z1163⟩,⟨(R u57 Z2093 57),Z5417,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2911 u128 128),(R (R Z6845 u30 30) u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z541,Z4102,Z7723,Z541⟩,⟨Z1328,(R Z4896 u78 78),Z1328,Z1328⟩,⟨Z2239,Z5712,Z2239,Z2239⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7006 u31 31) u111 111),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4373 u102 102),(R (R Z7839 u64 64) u128 128),(R u32 Z764 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5028,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2583,(R Z6158 u111 111),Z2583,Z2583⟩,⟨Z3456,(R Z7143 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3722,Z7437,(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),Z4616,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1947,Z5258,Z1947,Z1947⟩,⟨(R u53 Z2762 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3978 u78 78),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u32 Z1190 32),(R Z4788 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2149,Z5542,Z2149,Z2149⟩,⟨(R u121 Z2936 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4146,(R (R Z7751 u30 30) u111 111),(R u68 Z577 68)⟩,⟨(R (R u27 Z1366 27) u31 31),Z4926,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨(R u112 Z2279 112),Z5749,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3209 u125 125),(R Z7043 u30 30),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4413,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,(R Z5076 u102 102),Z1736,Z1736⟩,⟨Z2639,(R (R Z6346 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3496,Z7188,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R (R Z7248 u30 30) u31 31),(R u1 Z13 1)⟩,⟨Z916,(R Z4500 u102 102),Z916,Z916⟩,⟨Z1814,Z5142,Z1814,Z1814⟩,⟨Z2693,Z6486,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R Z7476 u111 111),(R u65 Z202 65)⟩,⟨Z1114,Z4716,Z1114,Z1114⟩,⟨Z2010,Z5312,Z2010,Z2010⟩,⟨(R u117 Z2833 117),Z6794,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4025 u78 78),Z7661,(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1234 u96 96),(R (R Z4843 u78 78) u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2183,Z5586,Z2183,Z2183⟩,⟨(R u121 Z2979 121),Z6933,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z667,Z4198,(R (R (R Z7790 u31 31) u64 64) u128 128),Z667⟩,⟨(R u77 Z1481 77),Z4974,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2418,Z5813,Z2418,Z2418⟩,⟨Z3351,Z7089,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7275 u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4545,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5181,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3831,(R (R Z7511 u64 64) u128 128),Z254⟩,⟨Z1141,(R Z4747 u78 78),Z1141,Z1141⟩,⟨(R Z2055 u48 48),Z5371,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2891,Z6825,Z2891,Z2891⟩⟩,⟨⟨(R Z487 u78 78),Z4058,(R (R Z7694 u30 30) u111 111),(R Z487 u78 78)⟩,⟨(R Z1310 u30 30),(R Z4866 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2212,(R Z5679 u102 102),Z2212,Z2212⟩,⟨(R u121 Z3039 121),(R Z6973 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u77 Z732 77),Z4270,(R (R Z7817 u64 64) u128 128),(R u77 Z732 77)⟩,⟨Z1595,Z5008,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5994 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,Z7126,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,Z7411,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4582,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5230,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2748 117),Z6725,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z329,Z3879,Z7548,Z329⟩,⟨Z1172,(R Z4770 u78 78),Z1172,Z1172⟩,⟨(R u121 Z2119 121),(R Z5526 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2918 57),(R Z6852 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4113,(R (R Z7732 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1335,(R Z4903 u78 78),Z1335,Z1335⟩,⟨Z2244,Z5719,Z2244,Z2244⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7013 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z780 u48 48),Z4378,(R (R Z7845 u64 64) u128 128),(R Z780 u48 48)⟩,⟨(R u65 Z1692 65),Z5047,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6186,Z2602,Z2602⟩,⟨Z3463,(R (R Z7151 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,(R (R Z7444 u30 30) u31 31),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4674,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z5266,Z1977,Z1977⟩,⟨(R u117 Z2783 117),(R Z6755 u31 31),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3986 u78 78),(R Z7615 u111 111),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),(R Z4794 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2157,Z5549,Z2157,Z2157⟩,⟨(R u121 Z2943 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4154,(R (R Z7760 u30 30) u111 111),(R u68 Z586 68)⟩,⟨(R u27 Z1396 27),Z4933,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5760,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7049,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z882,Z4417,Z882,Z882⟩,⟨(R Z1761 u102 102),Z5104,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2649,Z6377,Z2649,Z2649⟩,⟨Z3528,(R Z7193 u31 31),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7254 u30 30) u111 111),(R u65 Z20 65)⟩,⟨Z940,(R Z4510 u102 102),Z940,Z940⟩,⟨Z1818,Z5148,Z1818,Z1818⟩,⟨(R u124 Z2701 124),(R Z6494 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3794,(R Z7483 u111 111),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1119,Z4730,Z1119,Z1119⟩,⟨Z2026,Z5335,Z2026,Z2026⟩,⟨(R u117 Z2843 117),Z6800,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4030 u78 78),Z7667,(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4848 u78 78) u102 102),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2187,(R Z5661 u102 102),Z2187,Z2187⟩,⟨Z2999,(R Z6937 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),Z4218,(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),(R (R Z676 u13 13) u30 30)⟩,⟨(R Z1495 u125 125),(R Z4991 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2423 u45 45) u48 48),Z5856,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4550,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5188,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6642 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3839,(R (R Z7522 u30 30) u31 31),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1154 u31 31),(R Z4752 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 Z2065 112),Z5386,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2898,Z6833,Z2898,Z2898⟩⟩,⟨⟨(R Z492 u78 78),(R Z4076 u102 102),Z7706,(R Z492 u78 78)⟩,⟨(R Z1314 u30 30),(R Z4872 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2219,(R Z5698 u102 102),Z2219,Z2219⟩,⟨(R u124 Z3092 124),(R Z6979 u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z737,Z4293,Z7823,Z737⟩,⟨(R (R Z1602 u91 91) u96 96),Z5015,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6077,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,(R Z7132 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3696,Z7421,(R u4 Z148 4)⟩,⟨(R u53 Z1027 53),Z4601,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1933,(R Z5247 u102 102),Z1933,Z1933⟩,⟨(R u53 Z2754 53),Z6733,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,Z3883,(R (R (R Z7565 u64 64) u111 111) u128 128),Z334⟩,⟨Z1179,(R Z4775 u78 78),Z1179,Z1179⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5531 u102 102),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2926 57),Z6859,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4118,(R (R (R Z7738 u30 30) u31 31) u111 111),(R u4 Z557 4)⟩,⟨Z1339,Z4912,Z1339,Z1339⟩,⟨(R (R Z2267 u48 48) u60 60),Z5724,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7028 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z811,Z4401,(R (R Z7851 u64 64) u128 128),Z811⟩,⟨Z1706,Z5053,Z1706,Z1706⟩,⟨Z2608,Z6214,Z2608,Z2608⟩,⟨Z3470,(R Z7160 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1077,Z4686,Z1077,Z1077⟩,⟨Z1984,Z5275,Z1984,Z1984⟩,⟨(R Z2805 u102 102),(R Z6761 u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4001 u78 78) u102 102),(R (R Z7629 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1209,(R (R Z4814 u78 78) u102 102),Z1209,Z1209⟩,⟨Z2161,Z5555,Z2161,Z2161⟩,⟨(R u57 Z2951 57),Z6897,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4168,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u68 Z592 68)⟩,⟨(R u124 Z1435 124),Z4941,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u109 (R u77 Z2330 77) 109),Z5781,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7070,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z890,(R Z4469 u102 102),Z890,Z890⟩,⟨Z1765,Z5111,Z1765,Z1765⟩,⟨Z2661,(R Z6414 u31 31),Z2661,Z2661⟩,⟨Z3534,Z7197,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7261 u31 31),(R u65 Z24 65)⟩,⟨Z956,Z4517,Z956,Z956⟩,⟨(R u4 Z1828 4),Z5156,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2709 124),(R Z6553 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3803,(R (R Z7488 u64 64) u128 128),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1125,(R Z4735 u78 78),Z1125,Z1125⟩,⟨Z2030,(R Z5353 u102 102),Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6807,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z456,(R Z4036 u78 78),Z7674,Z456⟩,⟨(R u121 Z1270 121),(R Z4854 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5667 u102 102),Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z6942,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z712,Z4238,Z7801,Z712⟩,⟨Z1544,(R Z4997 u102 102),Z1544,Z1544⟩,⟨(R u112 Z2495 112),Z5864,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3376,Z7111,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R (R Z7289 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4565,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5204,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R Z6678 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z303,Z3866,(R Z7535 u31 31),Z303⟩,⟨Z1158,(R Z4758 u78 78),Z1158,Z1158⟩,⟨(R Z2079 u102 102),Z5408,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2907 u128 128),(R Z6840 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z515,Z4087,(R (R Z7711 u64 64) u128 128),Z515⟩,⟨Z1319,(R Z4890 u78 78),Z1319,Z1319⟩,⟨Z2235,(R Z5704 u102 102),Z2235,Z2235⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6998 u30 30) u111 111),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u77 Z745 77),Z4305,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u77 Z745 77)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5020,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2575,(R Z6130 u30 30),Z2575,Z2575⟩,⟨Z3430,(R Z7137 u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,Z7428,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),Z4606,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1940,(R Z5253 u102 102),Z1940,Z1940⟩,⟨(R u53 Z2758 53),Z6741,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3907,Z7586,(R u4 Z341 4)⟩,⟨Z1183,(R Z4782 u78 78),Z1183,Z1183⟩,⟨Z2141,Z5537,Z2141,Z2141⟩,⟨(R u121 Z2930 121),Z6865,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4134,(R (R Z7745 u30 30) u111 111),(R u4 Z564 4)⟩,⟨(R u27 Z1349 27),Z4920,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u112 Z2273 112),Z5743,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3204,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z840 65),Z4405,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5064,Z1726,Z1726⟩,⟨Z2613,Z6302,Z2613,Z2613⟩,⟨Z3488,Z7168,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3776,(R Z7459 u31 31),(R u68 Z171 68)⟩,⟨(R Z1098 u30 30),Z4694,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1995,Z5284,Z1995,Z1995⟩,⟨(R u53 Z2809 53),Z6782,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4006 u78 78),(R Z7644 u30 30),(R u68 Z379 68)⟩,⟨Z1218,(R Z4820 u78 78),Z1218,Z1218⟩,⟨Z2171,Z5573,Z2171,Z2171⟩,⟨(R u57 Z2955 57),(R Z6908 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z639 77),Z4174,(R Z7772 u31 31),(R u77 Z639 77)⟩,⟨(R (R Z1469 u30 30) u31 31),Z4948,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2365,Z5788,Z2365,Z2365⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨Z899,(R Z4479 u102 102),Z899,Z899⟩,⟨Z1787,(R Z5128 u102 102),Z1787,Z1787⟩,⟨Z2667,Z6430,Z2667,Z2667⟩,⟨Z3540,(R (R Z7201 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R (R Z7237 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z913,(R Z4494 u102 102),Z913,Z913⟩,⟨Z1805,(R Z5137 u102 102),Z1805,Z1805⟩,⟨(R Z2690 u60 60),(R Z6458 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R (R Z7467 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1104,Z4708,Z1104,Z1104⟩,⟨Z2004,Z5306,Z2004,Z2004⟩,⟨(R u53 Z2820 53),Z6787,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4014 u78 78),(R Z7656 u31 31),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1231,(R (R Z4838 u78 78) u102 102),Z1231,Z1231⟩,⟨Z2178,Z5580,Z2178,Z2178⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6914 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4186,(R (R (R Z7781 u31 31) u64 64) u128 128),(R (R u77 Z646 77) u78 78)⟩,⟨Z1474,Z4969,Z1474,Z1474⟩,⟨(R u112 (R u109 Z2377 109) 112),Z5809,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3337,(R Z7079 u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z7268,(R u65 Z29 65)⟩,⟨(R Z969 u91 91),Z4537,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),Z5164,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z249,Z3828,(R Z7503 u31 31),Z249⟩,⟨Z1130,(R Z4742 u78 78),Z1130,Z1130⟩,⟨Z2042,Z5363,Z2042,Z2042⟩,⟨(R Z2881 u64 64),Z6821,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z466,(R Z4048 u78 78),(R (R (R Z7686 u64 64) u111 111) u128 128),Z466⟩,⟨Z1296,(R Z4862 u78 78),Z1296,Z1296⟩,⟨Z2207,(R Z5675 u102 102),Z2207,Z2207⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6965,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z729 u13 13) u31 31),Z4252,(R Z7812 u111 111),(R (R Z729 u13 13) u31 31)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5003,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z5983,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3385,Z7122,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,Z7405,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4574,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5225,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z6716,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,Z3876,Z7542,Z323⟩,⟨Z1164,(R Z4766 u78 78),Z1164,Z1164⟩,⟨(R u121 Z2112 121),(R Z5521 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2914 57),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4104,Z7728,(R Z543 u91 91)⟩,⟨Z1329,(R Z4897 u78 78),Z1329,Z1329⟩,⟨(R Z2240 u111 111),Z5713,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7008 u31 31) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4374 u102 102),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u32 Z766 32)⟩,⟨Z1659,Z5043,Z1659,Z1659⟩,⟨Z2585,(R (R Z6166 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3458,(R (R (R Z7144 u31 31) u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R Z7441 u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z4618,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,Z5259,Z1948,Z1948⟩,⟨(R u53 Z2763 53),Z6749,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3980 u78 78),(R Z7597 u31 31),(R u4 Z352 4)⟩,⟨(R u32 Z1191 32),(R Z4789 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2150,Z5545,Z2150,Z2150⟩,⟨(R u121 Z2937 121),(R Z6878 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4149,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R (R u27 Z1367 27) u31 31),Z4927,(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z5752,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3211,(R Z7044 u31 31),Z3211,Z3211⟩⟩,⟨⟨Z859,Z4414,Z859,Z859⟩,⟨Z1746,Z5082,Z1746,Z1746⟩,⟨Z2645,Z6350,Z2645,Z2645⟩,⟨Z3498,Z7189,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7250 u30 30),(R u1 Z14 1)⟩,⟨Z917,(R Z4505 u102 102),Z917,Z917⟩,⟨Z1815,Z5144,Z1815,Z1815⟩,⟨(R u124 Z2694 124),(R (R Z6489 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3791,Z7477,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1115,Z4718,Z1115,Z1115⟩,⟨Z2013,(R Z5328 u102 102),Z2013,Z2013⟩,⟨(R u117 Z2834 117),Z6795,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4026 u78 78),Z7663,(R u65 Z427 65)⟩,⟨Z1235,(R (R Z4844 u78 78) u102 102),Z1235,Z1235⟩,⟨Z2184,(R Z5653 u102 102),Z2184,Z2184⟩,⟨(R u121 Z2980 121),Z6934,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z670,(R Z4206 u102 102),(R Z7792 u31 31),Z670⟩,⟨(R u77 Z1485 77),Z4975,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2419,Z5816,Z2419,Z2419⟩,⟨Z3352,Z7091,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R (R Z7277 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z4546,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5182,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3833,Z7514,(R Z275 u78 78)⟩,⟨(R Z1150 u31 31),(R Z4749 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2056 u48 48),Z5376,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2892,(R (R Z6828 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z488 u78 78),(R Z4073 u102 102),(R (R (R Z7696 u30 30) u64 64) u128 128),(R Z488 u78 78)⟩,⟨(R Z1311 u30 30),(R Z4867 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2213,(R Z5694 u102 102),Z2213,Z2213⟩,⟨(R u124 Z3086 124),Z6974,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u77 Z733 77),Z4274,(R Z7820 u111 111),(R u77 Z733 77)⟩,⟨Z1599,Z5010,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6018 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R Z7127 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,Z7412,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4586,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5231,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2751 117),Z6727,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,Z3880,(R (R Z7551 u64 64) u128 128),Z330⟩,⟨Z1176,(R (R Z4772 u78 78) u102 102),Z1176,Z1176⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5527 u102 102),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2920 57),(R (R Z6853 u31 31) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4114,(R (R Z7733 u30 30) u31 31),(R u4 Z551 4)⟩,⟨Z1336,Z4904,Z1336,Z1336⟩,⟨Z2246,Z5720,Z2246,Z2246⟩,⟨Z3158,(R Z7019 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u112 Z791 112),Z4382,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u112 Z791 112)⟩,⟨(R u65 Z1694 65),Z5049,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z6194 u30 30),Z2605,Z2605⟩,⟨Z3465,Z7154,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R Z7448 u30 30),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4677,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1979,Z5268,Z1979,Z1979⟩,⟨(R u117 Z2784 117),Z6756,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3988 u78 78),(R (R Z7617 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R Z4795 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2158,Z5550,Z2158,Z2158⟩,⟨(R u121 Z2944 121),Z6884,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4155,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z4935,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5775,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7050 u111 111),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z885,Z4418,Z885,Z885⟩,⟨Z1762,Z5105,Z1762,Z1762⟩,⟨Z2658,(R (R Z6398 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3530,Z7194,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R (R Z7256 u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z944,(R Z4512 u102 102),Z944,Z944⟩,⟨(R u4 Z1822 4),Z5151,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2703 124),(R Z6498 u31 31),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R (R Z7485 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1122,Z4732,Z1122,Z1122⟩,⟨(R Z2027 u111 111),Z5336,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2844 117),Z6801,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,(R Z4032 u78 78),(R Z7670 u111 111),Z440⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4849 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2188,(R Z5662 u102 102),Z2188,Z2188⟩,⟨(R u57 Z3010 57),Z6938,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z4230,(R (R (R Z7796 u31 31) u64 64) u128 128),(R (R Z677 u13 13) u30 30)⟩,⟨Z1531,(R Z4992 u102 102),Z1531,Z1531⟩,⟨(R (R Z2425 u45 45) u48 48),Z5858,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3359,(R (R Z7106 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7283,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z4552,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5189,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2734 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z281,Z3841,(R (R Z7528 u30 30) u111 111),Z281⟩,⟨(R Z1155 u31 31),(R Z4754 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2066,Z5388,Z2066,Z2066⟩,⟨Z2901,Z6835,Z2901,Z2901⟩⟩,⟨⟨Z493,Z4077,Z7707,Z493⟩,⟨Z1315,(R Z4874 u78 78),Z1315,Z1315⟩,⟨Z2224,(R Z5700 u102 102),Z2224,Z2224⟩,⟨(R u124 Z3093 124),(R (R Z6981 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z739,Z4294,(R Z7824 u111 111),Z739⟩,⟨(R Z1603 u96 96),Z5016,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R Z7133 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3707,(R (R Z7422 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u53 Z1030 53),Z4602,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1935,(R Z5248 u102 102),Z1935,Z1935⟩,⟨(R u53 Z2755 53),Z6734,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,Z7576,(R u4 Z335 4)⟩,⟨Z1180,(R Z4778 u78 78),Z1180,Z1180⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5532,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2927 57),(R Z6860 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4120,(R (R Z7739 u30 30) u31 31),(R u4 Z560 4)⟩,⟨Z1340,Z4915,Z1340,Z1340⟩,⟨(R (R Z2268 u48 48) u60 60),Z5739,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4402,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u1 Z814 1)⟩,⟨Z1712,Z5056,Z1712,Z1712⟩,⟨Z2609,(R Z6221 u111 111),Z2609,Z2609⟩,⟨Z3471,(R (R Z7162 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3757,(R Z7455 u31 31),(R u68 Z168 68)⟩,⟨Z1088,Z4690,Z1088,Z1088⟩,⟨Z1986,Z5276,Z1986,Z1986⟩,⟨Z2806,(R (R Z6763 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4002 u78 78) u102 102),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u68 Z373 68)⟩,⟨Z1211,(R Z4815 u78 78),Z1211,Z1211⟩,⟨Z2162,Z5557,Z2162,Z2162⟩,⟨(R u57 Z2952 57),(R Z6898 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z595,Z4169,(R (R (R Z7768 u30 30) u64 64) u128 128),Z595⟩,⟨(R u124 Z1436 124),Z4942,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u109 (R u77 Z2339 77) 109),Z5782,(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7071,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z891,(R Z4473 u102 102),Z891,Z891⟩,⟨Z1770,Z5113,Z1770,Z1770⟩,⟨Z2663,Z6418,Z2663,Z2663⟩,⟨Z3536,Z7198,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R (R Z7262 u31 31) u111 111),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),Z4520,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),Z5159,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2710 124),(R Z6554 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z228,Z3806,Z7490,Z228⟩,⟨Z1126,(R Z4737 u78 78),Z1126,Z1126⟩,⟨Z2031,(R Z5354 u102 102),Z2031,Z2031⟩,⟨(R u117 Z2848 117),Z6812,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z459,(R Z4042 u78 78),(R Z7675 u111 111),Z459⟩,⟨(R u121 Z1271 121),(R Z4855 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5668 u102 102),Z2198,Z2198⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6943 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z714,Z4245,(R Z7805 u111 111),Z714⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4998 u102 102),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),Z5865,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3672,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4566,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1865,Z5206,Z1865,Z1865⟩,⟨(R u117 Z2738 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z306,Z3868,(R (R Z7536 u31 31) u111 111),Z306⟩,⟨Z1160,(R Z4759 u78 78),Z1160,Z1160⟩,⟨Z2083,Z5410,Z2083,Z2083⟩,⟨Z2908,(R Z6841 u30 30),Z2908,Z2908⟩⟩,⟨⟨Z523,Z4088,(R (R Z7717 u64 64) u128 128),Z523⟩,⟨Z1320,(R Z4892 u78 78),Z1320,Z1320⟩,⟨(R Z2236 u111 111),(R Z5707 u102 102),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7000 u30 30) u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z756 u111 111),Z4306,(R Z7834 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5023,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2576,(R Z6134 u31 31),Z2576,Z2576⟩,⟨Z3439,(R Z7139 u31 31),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3718,Z7430,(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),Z4608,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1942,(R Z5254 u102 102),Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z6742,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3966,(R (R Z7587 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),(R Z4783 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2143,Z5538,Z2143,Z2143⟩,⟨(R u121 Z2932 121),(R Z6866 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4141 u102 102),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u27 Z1355 27),Z4921,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5745,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5067,Z1729,Z1729⟩,⟨Z2623,(R Z6310 u30 30),Z2623,Z2623⟩,⟨Z3489,(R (R Z7169 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1100 u30 30),Z4701,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1998,Z5301,Z1998,Z1998⟩,⟨(R u53 Z2810 53),(R Z6783 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,(R Z4008 u78 78),(R (R Z7649 u30 30) u111 111),Z384⟩,⟨Z1221,(R Z4821 u78 78),Z1221,Z1221⟩,⟨Z2173,Z5575,Z2173,Z2173⟩,⟨(R u57 Z2956 57),Z6909,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4181,(R (R Z7773 u31 31) u111 111),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z4950,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨Z2366,Z5803,Z2366,Z2366⟩,⟨Z3325,Z7075,Z3325,Z3325⟩⟩,⟨⟨Z901,(R Z4480 u102 102),Z901,Z901⟩,⟨Z1796,(R Z5129 u102 102),Z1796,Z1796⟩,⟨Z2672,(R (R Z6446 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3546,Z7220,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R Z7238 u30 30),(R u1 Z7 1)⟩,⟨Z914,(R Z4497 u102 102),Z914,Z914⟩,⟨Z1808,Z5138,Z1808,Z1808⟩,⟨(R Z2691 u60 60),Z6469,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3786,Z7470,(R u1 Z181 1)⟩,⟨Z1107,Z4713,Z1107,Z1107⟩,⟨Z2007,Z5308,Z2007,Z2007⟩,⟨(R u53 Z2821 53),(R Z6790 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4015 u78 78),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R (R Z4839 u78 78) u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2180,Z5582,Z2180,Z2180⟩,⟨(R u121 Z2977 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z663,Z4188,(R (R Z7784 u31 31) u111 111),Z663⟩,⟨(R u77 Z1476 77),Z4970,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u109 Z2380 109),Z5810,(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3339,(R (R Z7081 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7271 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z970,Z4538,Z970,Z970⟩,⟨(R u4 Z1838 4),Z5178,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R (R (R Z6567 u30 30) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,Z3829,Z7504,Z250⟩,⟨Z1132,(R Z4745 u78 78),Z1132,Z1132⟩,⟨(R Z2052 u48 48),Z5364,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2882,Z6822,Z2882,Z2882⟩⟩,⟨⟨Z476,Z4050,(R (R Z7687 u64 64) u128 128),Z476⟩,⟨Z1302,(R Z4863 u78 78),Z1302,Z1302⟩,⟨Z2208,(R Z5676 u102 102),Z2208,Z2208⟩,⟨(R u121 Z3036 121),(R Z6968 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z730 u31 31),Z4258,(R (R Z7814 u64 64) u128 128),(R Z730 u31 31)⟩,⟨Z1593,Z5006,Z1593,Z1593⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z5986,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3386,Z7123,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7408 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4576,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5226,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2745 117),Z6719,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z327,Z3877,(R (R Z7545 u64 64) u128 128),Z327⟩,⟨Z1165,(R Z4767 u78 78),Z1165,Z1165⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5522 u102 102),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2916 57),(R Z6848 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4106,(R (R Z7729 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1330,(R Z4899 u78 78),Z1330,Z1330⟩,⟨(R Z2241 u111 111),Z5715,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7009,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4375 u102 102),(R (R Z7842 u64 64) u128 128),(R u32 Z770 32)⟩,⟨(R u1 Z1663 1),Z5045,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6174,Z2598,Z2598⟩,⟨Z3460,Z7146,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,Z7442,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z4620,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,Z5263,Z1949,Z1949⟩,⟨(R u117 Z2780 117),Z6750,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3982 u78 78),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u32 Z1193 32),(R Z4790 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2151,Z5546,Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R (R Z6880 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4150,(R Z7755 u30 30),(R u68 Z581 68)⟩,⟨Z1394,Z4928,Z1394,Z1394⟩,⟨(R u112 Z2281 112),Z5757,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3232 u64 64),Z7047,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,Z4415,Z864,Z864⟩,⟨Z1752,Z5087,Z1752,Z1752⟩,⟨Z2646,Z6358,Z2646,Z2646⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R Z7252 u30 30),(R u1 Z16 1)⟩,⟨(R u27 Z926 27),(R Z4506 u102 102),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1816,Z5146,Z1816,Z1816⟩,⟨(R u124 Z2697 124),(R (R Z6490 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3792,(R (R Z7478 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1116,Z4720,Z1116,Z1116⟩,⟨(R Z2024 u111 111),Z5329,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2835 117),(R Z6796 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4028 u78 78),(R Z7664 u111 111),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4845 u78 78) u102 102),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2185,(R Z5654 u102 102),Z2185,Z2185⟩,⟨(R u121 Z2981 121),Z6935,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),Z4210,(R (R (R Z7793 u31 31) u64 64) u128 128),(R (R Z673 u13 13) u30 30)⟩,⟨(R u77 Z1487 77),Z4977,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2420,Z5853,Z2420,Z2420⟩,⟨Z3353,(R (R Z7094 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7279,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4548,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5185,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3835,Z7515,(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1151 u31 31),(R Z4750 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u112 Z2061 112),Z5378,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2895,Z6831,Z2895,Z2895⟩⟩,⟨⟨Z490,(R Z4074 u102 102),(R Z7703 u31 31),Z490⟩,⟨Z1312,(R Z4870 u78 78),Z1312,Z1312⟩,⟨Z2214,(R Z5696 u102 102),Z2214,Z2214⟩,⟨(R u124 Z3087 124),Z6975,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u77 Z734 77),Z4278,Z7821,(R u77 Z734 77)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5011,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6026 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,(R (R Z7128 u30 30) u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R Z7414 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4588,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z5233,Z1928,Z1928⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6728 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z332,Z3881,(R (R Z7556 u64 64) u128 128),Z332⟩,⟨Z1177,(R Z4773 u78 78),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z5528 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z6854 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4115,(R (R Z7735 u30 30) u31 31),(R u4 Z554 4)⟩,⟨Z1337,(R Z4909 u102 102),Z1337,Z1337⟩,⟨(R Z2264 u48 48),Z5721,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3179 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u112 Z793 112),Z4386,(R (R Z7848 u64 64) u128 128),(R u112 Z793 112)⟩,⟨(R u65 Z1698 65),Z5050,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2606,(R Z6198 u31 31),Z2606,Z2606⟩,⟨Z3467,(R Z7155 u111 111),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3750,(R Z7449 u30 30),(R u68 Z165 68)⟩,⟨Z1070,Z4678,Z1070,Z1070⟩,⟨Z1981,Z5272,Z1981,Z1981⟩,⟨(R u117 Z2786 117),Z6758,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3994 u78 78),(R Z7620 u111 111),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R Z4797 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2159,Z5553,Z2159,Z2159⟩,⟨(R (R u121 Z2945 121) u125 125),Z6886,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),Z4165,(R (R (R Z7765 u30 30) u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z4936,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u109 Z2326 109),Z5778,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3237 u31 31),(R (R Z7052 u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z887,Z4419,Z887,Z887⟩,⟨(R Z1763 u102 102),Z5109,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,Z6402,Z2659,Z2659⟩,⟨Z3531,Z7195,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7257 u31 31),(R u65 Z22 65)⟩,⟨Z947,Z4513,Z947,Z947⟩,⟨(R u4 Z1825 4),Z5153,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,(R (R Z6530 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z214 65),Z3800,(R Z7486 u111 111),(R u65 Z214 65)⟩,⟨Z1123,(R Z4733 u78 78),Z1123,Z1123⟩,⟨(R Z2028 u111 111),Z5338,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2845 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z447,(R Z4033 u78 78),(R (R Z7672 u64 64) u128 128),Z447⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4850 u78 78),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2189,(R Z5663 u102 102),Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z6940,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z705,Z4233,Z7797,Z705⟩,⟨Z1533,(R Z4993 u102 102),Z1533,Z1533⟩,⟨(R u112 Z2491 112),Z5859,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3373,(R Z7108 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R Z7284 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z4554,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5192,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z301,Z3854,(R (R (R Z7530 u30 30) u64 64) u128 128),Z301⟩,⟨Z1156,(R (R Z4756 u78 78) u102 102),Z1156,Z1156⟩,⟨(R u112 Z2073 112),Z5389,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2904,(R (R Z6838 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u27 Z505 27),Z4080,Z7708,(R u27 Z505 27)⟩,⟨Z1316,(R Z4875 u78 78),Z1316,Z1316⟩,⟨Z2225,(R Z5701 u102 102),Z2225,Z2225⟩,⟨(R u124 Z3094 124),Z6986,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u77 Z742 77),Z4297,(R Z7827 u111 111),(R u77 Z742 77)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5017,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6101,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,(R (R Z7134 u30 30) u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3708,(R Z7424 u30 30),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),Z4604,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z5249 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R Z6738 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3885,(R (R Z7577 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1181,(R Z4779 u78 78),Z1181,Z1181⟩,⟨Z2136,Z5533,Z2136,Z2136⟩,⟨(R u57 Z2928 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4122,(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u27 Z1343 27),Z4917,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u112 Z2269 112),Z5741,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3183 u30 30),(R Z7031 u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z817 1),Z4403,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z5061 u102 102),Z1717,Z1717⟩,⟨Z2610,(R Z6222 u111 111),Z2610,Z2610⟩,⟨Z3472,(R (R Z7166 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3763,(R Z7457 u31 31),(R u68 Z169 68)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨Z1988,Z5281,Z1988,Z1988⟩,⟨(R u53 Z2807 53),Z6780,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4004 u78 78) u102 102),(R (R Z7642 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1212,(R Z4816 u78 78),Z1212,Z1212⟩,⟨Z2164,Z5558,Z2164,Z2164⟩,⟨(R u57 Z2953 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z637 77),Z4170,(R Z7769 u31 31),(R u77 Z637 77)⟩,⟨(R (R Z1441 u91 91) u96 96),Z4943,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5784,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7072 u30 30),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z895,(R Z4474 u102 102),Z895,Z895⟩,⟨Z1776,Z5114,Z1776,Z1776⟩,⟨Z2665,Z6422,Z2665,Z2665⟩,⟨Z3538,(R Z7199 u111 111),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7263 u31 31),(R u65 Z26 65)⟩,⟨Z966,Z4529,Z966,Z966⟩,⟨(R u4 Z1833 4),Z5160,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R (R Z6558 u30 30) u111 111),Z2715,Z2715⟩⟩,⟨⟨Z237,Z3823,(R Z7492 u31 31),Z237⟩,⟨Z1127,(R (R Z4739 u78 78) u102 102),Z1127,Z1127⟩,⟨Z2033,(R Z5359 u102 102),Z2033,Z2033⟩,⟨Z2859,(R (R Z6817 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z461,(R Z4044 u78 78),(R (R Z7677 u64 64) u128 128),Z461⟩,⟨(R u121 Z1279 121),(R Z4857 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z5670 u102 102),Z2200,Z2200⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6944,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z723,Z4246,Z7806,Z723⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5000 u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z5868,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3380,(R (R Z7117 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4569,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5207,Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z315,Z3873,(R (R (R Z7538 u31 31) u64 64) u128 128),Z315⟩,⟨Z1161,(R Z4762 u78 78),Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z5413,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2909 u128 128),(R Z6843 u30 30),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z526,Z4098,Z7719,Z526⟩,⟨Z1325,(R Z4893 u78 78),Z1325,Z1325⟩,⟨(R Z2237 u111 111),Z5708,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7001 u31 31),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z758,Z4310,(R (R Z7836 u64 64) u128 128),Z758⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5025,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2581,Z6138,Z2581,Z2581⟩,⟨Z3451,(R Z7141 u31 31),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R (R Z7433 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),Z4613,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R Z5256 u102 102),Z1945,Z1945⟩,⟨(R u53 Z2760 53),Z6744,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3974 u78 78),(R (R Z7588 u30 30) u31 31),(R u4 Z346 4)⟩,⟨Z1186,(R Z4785 u78 78),Z1186,Z1186⟩,⟨Z2145,Z5540,Z2145,Z2145⟩,⟨(R u121 Z2933 121),(R Z6871 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z569,(R Z4142 u102 102),(R Z7749 u30 30),Z569⟩,⟨(R (R u27 Z1363 27) u31 31),Z4923,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u112 Z2275 112),Z5746,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7038,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4407,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z5071,Z1734,Z1734⟩,⟨Z2634,(R Z6314 u31 31),Z2634,Z2634⟩,⟨Z3491,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3780,Z7462,(R u68 Z173 68)⟩,⟨(R Z1101 u30 30),Z4702,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2000,Z5302,Z2000,Z2000⟩,⟨(R u53 Z2817 53),(R Z6784 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4009 u78 78),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1224,(R Z4822 u78 78),Z1224,Z1224⟩,⟨Z2175,Z5576,Z2175,Z2175⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6910,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4182,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),Z4951,(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨Z2367,Z5805,Z2367,Z2367⟩,⟨Z3331,Z7076,Z3331,Z3331⟩⟩,⟨⟨Z905,(R Z4489 u102 102),Z905,Z905⟩,⟨Z1797,(R Z5132 u102 102),Z1797,Z1797⟩,⟨Z2673,Z6450,Z2673,Z2673⟩,⟨Z3550,(R Z7224 u111 111),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R (R Z7247 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z915,(R Z4498 u102 102),Z915,Z915⟩,⟨Z1813,Z5139,Z1813,Z1813⟩,⟨(R Z2692 u60 60),Z6471,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3787,(R Z7471 u111 111),(R u1 Z182 1)⟩,⟨Z1113,Z4714,Z1113,Z1113⟩,⟨Z2009,Z5309,Z2009,Z2009⟩,⟨(R u53 Z2822 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4016 u78 78),Z7660,(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),(R (R Z4840 u78 78) u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2182,Z5583,Z2182,Z2182⟩,⟨(R u121 Z2978 121),Z6932,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z665,Z4190,(R (R (R Z7786 u31 31) u64 64) u128 128),Z665⟩,⟨(R u77 Z1479 77),Z4973,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u112 Z2386 112),Z5812,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z7084,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7274,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4540,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5179,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6594 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3830,Z7506,Z251⟩,⟨Z1135,(R Z4746 u78 78),Z1135,Z1135⟩,⟨Z2053,Z5369,Z2053,Z2053⟩,⟨(R Z2883 u64 64),Z6823,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z482,Z4056,(R (R Z7688 u30 30) u31 31),Z482⟩,⟨Z1308,(R Z4864 u78 78),Z1308,Z1308⟩,⟨Z2210,(R Z5678 u102 102),Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R Z4266 u102 102),(R (R (R Z7816 u64 64) u111 111) u128 128),(R (R Z731 u13 13) u31 31)⟩,⟨Z1594,Z5007,Z1594,Z1594⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z5990 u30 30),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3412,Z7124,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R (R Z7410 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4581,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z5229,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),(R Z6722 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z328,Z3878,Z7546,Z328⟩,⟨Z1169,(R Z4768 u78 78),Z1169,Z1169⟩,⟨(R u121 Z2117 121),(R Z5523 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2917 57),(R Z6850 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4108,(R (R (R Z7731 u64 64) u111 111) u128 128),(R Z545 u91 91)⟩,⟨Z1331,(R Z4900 u78 78),Z1331,Z1331⟩,⟨Z2242,Z5716,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7010,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 Z772 32),Z4377,(R Z7843 u111 111),(R u32 Z772 32)⟩,⟨(R u65 Z1689 65),Z5046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6182,Z2599,Z2599⟩,⟨Z3462,Z7148,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,(R (R Z7443 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z4673,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,Z5264,Z1950,Z1950⟩,⟨(R u117 Z2781 117),(R Z6754 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3984 u78 78),(R (R Z7611 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u32 Z1196 32),(R Z4793 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2154,Z5547,Z2154,Z2154⟩,⟨(R u121 Z2942 121),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4153,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z4931,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u124 Z2284 124),Z5759,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7048,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z873,Z4416,Z873,Z873⟩,⟨(R Z1760 u102 102),(R Z5103 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2647,(R Z6362 u30 30),Z2647,Z2647⟩,⟨Z3527,(R Z7192 u30 30),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7253 u30 30),(R u1 Z18 1)⟩,⟨(R u27 Z935 27),(R Z4508 u102 102),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1817,Z5147,Z1817,Z1817⟩,⟨(R u124 Z2700 124),(R (R Z6491 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3793,(R Z7480 u111 111),(R u65 Z208 65)⟩,⟨Z1117,Z4729,Z1117,Z1117⟩,⟨(R Z2025 u111 111),Z5330,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2836 117),Z6799,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4029 u78 78),(R (R Z7666 u64 64) u128 128),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1242 57),(R (R Z4847 u78 78) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z5659 u102 102),Z2186,Z2186⟩,⟨(R u121 Z2982 121),(R Z6936 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),Z4214,(R (R Z7794 u31 31) u111 111),(R (R Z675 u13 13) u30 30)⟩,⟨(R u77 Z1490 77),Z4978,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2421,Z5855,Z2421,Z2421⟩,⟨Z3355,Z7095,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7280 u111 111),Z35⟩,⟨(R u4 Z982 4),Z4549,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5186,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6634,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3837,(R (R Z7521 u64 64) u128 128),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1153 u31 31),(R Z4751 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 Z2064 112),Z5381,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2897,Z6832,Z2897,Z2897⟩⟩,⟨⟨(R Z491 u78 78),(R Z4075 u102 102),(R (R (R Z7704 u31 31) u64 64) u128 128),(R Z491 u78 78)⟩,⟨(R Z1313 u30 30),(R Z4871 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2215,(R Z5697 u102 102),Z2215,Z2215⟩,⟨(R u124 Z3088 124),Z6976,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z736,Z4290,(R (R Z7822 u64 64) u128 128),Z736⟩,⟨(R (R Z1601 u91 91) u96 96),Z5012,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6066 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,(R Z7129 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,Z7416,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4597,Z1023,Z1023⟩,⟨Z1931,Z5234,Z1931,Z1931⟩,⟨Z2753,(R (R Z6730 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z333,Z3882,(R (R Z7563 u64 64) u128 128),Z333⟩,⟨Z1178,(R Z4774 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z5530 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4116,(R (R Z7737 u30 30) u31 31),(R u4 Z555 4)⟩,⟨Z1338,Z4911,Z1338,Z1338⟩,⟨(R Z2266 u60 60),Z5723,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4398,(R (R (R Z7850 u64 64) u111 111) u128 128),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),Z5052,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6206,Z2607,Z2607⟩,⟨Z3469,(R (R Z7157 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3754,(R (R Z7450 u30 30) u111 111),(R u68 Z166 68)⟩,⟨Z1076,Z4685,Z1076,Z1076⟩,⟨Z1982,Z5273,Z1982,Z1982⟩,⟨(R u117 Z2788 117),Z6760,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3996 u78 78),(R (R Z7622 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1205,(R Z4798 u78 78),Z1205,Z1205⟩,⟨Z2160,Z5554,Z2160,Z2160⟩,⟨Z2946,Z6895,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4166,(R (R Z7766 u30 30) u111 111),(R u68 Z590 68)⟩,⟨(R u32 Z1405 32),(R Z4940 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u109 (R u77 Z2328 77) 109),Z5779,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7068,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z888,Z4420,Z888,Z888⟩,⟨(R Z1764 u102 102),Z5110,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2660,(R Z6410 u30 30),Z2660,Z2660⟩,⟨Z3533,Z7196,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7258 u31 31),(R u65 Z23 65)⟩,⟨Z950,Z4514,Z950,Z950⟩,⟨(R u4 Z1827 4),Z5155,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2706 124),(R (R Z6534 u30 30) u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3801,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1124,(R Z4734 u78 78),Z1124,Z1124⟩,⟨(R Z2029 u111 111),Z5339,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2846 117),Z6806,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z453,(R Z4034 u78 78),Z7673,Z453⟩,⟨(R u121 Z1268 121),(R Z4853 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z5666 u102 102),Z2194,Z2194⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6941,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z710,Z4234,(R Z7800 u111 111),Z710⟩,⟨Z1535,(R Z4996 u102 102),Z1535,Z1535⟩,⟨(R u112 Z2493 112),Z5862,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3375,(R Z7109 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z4556,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z5196 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z302,Z3861,(R Z7533 u31 31),Z302⟩,⟨Z1157,(R Z4757 u78 78),Z1157,Z1157⟩,⟨(R u112 Z2076 112),Z5407,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2906 u128 128),(R (R Z6839 u30 30) u31 31),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u27 Z512 27),Z4084,Z7710,(R u27 Z512 27)⟩,⟨Z1317,(R Z4889 u78 78),Z1317,Z1317⟩,⟨Z2230,(R Z5703 u102 102),Z2230,Z2230⟩,⟨(R u124 Z3098 124),(R (R Z6991 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u77 Z743 77),Z4298,(R (R Z7829 u64 64) u128 128),(R u77 Z743 77)⟩,⟨(R u32 Z1623 32),Z5019,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,Z6118,Z2560,Z2560⟩,⟨Z3427,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3710,(R Z7425 u31 31),(R u4 Z151 4)⟩,⟨(R u53 Z1033 53),Z4605,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1939,(R Z5252 u102 102),Z1939,Z1939⟩,⟨(R u53 Z2757 53),(R Z6739 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,Z7580,(R u4 Z340 4)⟩,⟨Z1182,(R Z4780 u78 78),Z1182,Z1182⟩,⟨Z2138,Z5536,Z2138,Z2138⟩,⟨(R u57 Z2929 57),Z6863,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4126,(R Z7744 u30 30),(R u4 Z563 4)⟩,⟨(R u27 Z1344 27),Z4919,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u124 Z2271 124),Z5742,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4404,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,Z5063,Z1723,Z1723⟩,⟨Z2611,Z6298,Z2611,Z2611⟩,⟨Z3475,(R Z7167 u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3775,(R (R Z7458 u31 31) u111 111),(R u68 Z170 68)⟩,⟨(R Z1097 u30 30),Z4693,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1990,Z5283,Z1990,Z1990⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4005 u78 78),(R (R Z7643 u30 30) u31 31),(R u68 Z378 68)⟩,⟨Z1215,(R Z4817 u78 78),Z1215,Z1215⟩,⟨Z2166,Z5572,Z2166,Z2166⟩,⟨(R u57 Z2954 57),(R Z6907 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4173,(R Z7771 u31 31),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1447,Z4946,Z1447,Z1447⟩,⟨Z2348,Z5785,Z2348,Z2348⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7073 u31 31),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z897,(R Z4477 u102 102),Z897,Z897⟩,⟨Z1782,(R Z5127 u102 102),Z1782,Z1782⟩,⟨Z2666,Z6425,Z2666,Z2666⟩,⟨Z3539,Z7200,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R (R Z7264 u31 31) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z967 u91 91),Z4530,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),Z5161,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6562 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z243,Z3826,(R (R Z7500 u64 64) u128 128),Z243⟩,⟨Z1128,(R Z4740 u78 78),Z1128,Z1128⟩,⟨Z2034,(R Z5361 u102 102),Z2034,Z2034⟩,⟨Z2878,(R Z6819 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z462,(R Z4045 u78 78),(R (R Z7681 u64 64) u128 128),Z462⟩,⟨(R Z1282 u91 91),(R Z4858 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2202,(R Z5671 u102 102),Z2202,Z2202⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z6945 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z726 u13 13) u31 31),Z4248,(R (R Z7807 u64 64) u128 128),(R (R Z726 u13 13) u31 31)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5001 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z5871,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3382,Z7120,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,Z7398,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4570,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5223 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z316,Z3874,Z7540,Z316⟩,⟨Z1162,(R Z4763 u78 78),Z1162,Z1162⟩,⟨(R u57 Z2091 57),Z5414,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2910 u128 128),(R Z6844 u30 30),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z540 u91 91),Z4101,(R (R Z7722 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1326,(R Z4894 u78 78),Z1326,Z1326⟩,⟨(R Z2238 u111 111),Z5711,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3102 124),(R Z7005 u31 31),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u32 Z761 32),Z4312,(R Z7837 u111 111),(R u32 Z761 32)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5027,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2582,Z6150,Z2582,Z2582⟩,⟨Z3452,(R (R Z7142 u31 31) u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,(R Z7434 u30 30),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z4614,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1946,(R Z5257 u102 102),Z1946,Z1946⟩,⟨(R u53 Z2761 53),(R Z6745 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3976 u78 78),(R Z7593 u30 30),(R u4 Z347 4)⟩,⟨(R u32 Z1187 32),(R (R Z4787 u78 78) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2147,Z5541,Z2147,Z2147⟩,⟨(R u121 Z2934 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4145,(R Z7750 u30 30),(R u68 Z574 68)⟩,⟨(R (R u27 Z1364 27) u31 31),(R Z4925 u102 102),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u124 Z2278 124),Z5748,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7042,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4408,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5072,Z1735,Z1735⟩,⟨Z2635,(R Z6338 u111 111),Z2635,Z2635⟩,⟨Z3495,(R (R Z7172 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3782,Z7464,(R u68 Z174 68)⟩,⟨(R Z1102 u30 30),Z4705,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2001,Z5303,Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z6785,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4010 u78 78),(R Z7652 u31 31),(R u1 Z402 1)⟩,⟨(R Z1229 u96 96),(R Z4824 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2176,Z5577,Z2176,Z2176⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6911,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4184,(R Z7776 u31 31),(R u109 (R u77 Z644 77) 109)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z4967 u102 102),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨Z2368,Z5806,Z2368,Z2368⟩,⟨Z3333,Z7077,Z3333,Z3333⟩⟩,⟨⟨Z908,(R Z4490 u102 102),Z908,Z908⟩,⟨Z1802,(R Z5134 u102 102),Z1802,Z1802⟩,⟨Z2678,(R Z6453 u30 30),Z2678,Z2678⟩,⟨Z3563,(R Z7228 u30 30),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38237 ok38237)
