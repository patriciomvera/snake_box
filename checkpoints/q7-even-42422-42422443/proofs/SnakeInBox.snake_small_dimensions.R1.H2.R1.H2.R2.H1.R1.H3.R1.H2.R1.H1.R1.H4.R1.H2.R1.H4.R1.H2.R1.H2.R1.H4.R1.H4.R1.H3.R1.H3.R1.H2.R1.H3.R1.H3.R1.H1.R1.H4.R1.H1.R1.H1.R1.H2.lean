import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30085 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 14362001486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 5903597691702104670220) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 8191210135125922136086) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 1008926172358901850) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907596) (lf 1080987063388242016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134705007206597) (lf 5534689832924518449166) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 8191147090228696973344) (lf 2056371) (lf 2056371))) (node (node (lf 10182836929063844724740) (lf 11543707692) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568007182266614972436) (lf 1022425976996937748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584816600607743361050) (lf 7305766415188206534670) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 8117423167627042734118) (lf 3178761) (lf 3178761))) (node (node (lf 990879889287708812) (lf 1080962874132430900) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 139650796044462) (lf 1022418281623388198) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025212121) (lf 1044916484390223892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 8265105231896812109908) (lf 3825541157) (lf 3825541157)) (node (lf 7584096335) (lf 7010438364923710062604) (lf 7584096335) (lf 7584096335)) (node (lf 7315693613) (lf 8191075029336124031002) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 131950455947364) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 15436021862) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038389123694614) (lf 7305586271203111387150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 8191210140623480274976) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 102266258800686) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1022438071759241238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869909) (lf 6493929535256949604372) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 972874282441343024) (lf 3162391) (lf 3162391))) (node (node (lf 4228079639) (lf 119852807864374) (lf 4228079639) (lf 4228079639)) (node (lf 14161600707) (lf 1130525564072607792) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 7969687076654419230742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211609))) (node (node (node (lf 1613957) (lf 12080021509) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1080980466855444564) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 8191075021639542636556) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 855768595756974106) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 983047) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1022425976460066828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 6125039686479826386958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 6789194542823244169252) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 1080959575597547566) (lf 5973155865) (lf 5973155865)) (node (lf 33539064422427) (lf 1130524463084568602) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338127) (lf 7231844334202947633172) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 990893079265771576) (lf 3457325) (lf 3457325))) (node (node (lf 1319065) (lf 1144040757645852726) (lf 1319065) (lf 1319065)) (node (lf 118210990497987) (lf 138003473989692) (lf 118210990497987) (lf 118210990497987)) (node (lf 1908841) (lf 7010501420816051503126) (lf 1908841) (lf 1908841)) (lf 3391845))) (node (node (node (lf 335889) (lf 139647037456462) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 126458199326806) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972254741) (lf 7231952416195958210572) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 8117306070738196004896) (lf 1007667) (lf 1007667))) (node (node (lf 792721505079378060) (lf 9371783753541599313964) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959857203) (lf 1022421578547707918) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 8191102044336818536462) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114718399) (lf 8191210142822503530532) (lf 17114718399) (lf 17114718399))) (node (node (lf 12550627467) (lf 102266661453876) (lf 12550627467) (lf 12550627467)) (node (lf 173726931255340) (lf 1022439171941974048) (lf 173726931255340) (lf 173726931255340)) (node (lf 1144037465621479638) (lf 792714902304587796) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309881) (lf 1044939574134423612) (lf 3309881) (lf 3309881))) (node (node (lf 88253503491431971867082756) (lf 123157785346106) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 860233) (lf 1022435875957178438) (lf 860233) (lf 860233)) (node (lf 131957033582760) (lf 8191147084731138834454) (lf 131957033582760) (lf 131957033582760)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 14630469710) (lf 127005338427555) (lf 127005338427555)) (node (lf 761925) (lf 8190993956846249820172) (lf 761925) (lf 761925)) (node (lf 1958091) (lf 8191246163922941165590) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 123152013983751) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 131956428636256) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834406036) (lf 7010429358823966933006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056518695862450) (lf 7969822190140798730272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 98967723868206) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 1130525562193559572) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610379350171) (lf 8560145012202737745934) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449))) (node (node (lf 120957017686156) (lf 8855473082258443518004) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564849) (lf 1022425978204897318) (lf 1564849) (lf 1564849)) (node (lf 15101305049) (lf 8191246162823429537812) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 8560262136579375169606) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 1008901983103090734) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1008922871475208276) (lf 7046897705) (lf 7046897705)) (node (lf 925713) (lf 8559964867118130970636) (lf 925713) (lf 925713)) (node (lf 1957999) (lf 7010510430214329516058) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 1080990363466727526) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 139654083887216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 8559964868217642598414) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 8560172043696106668064) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657945956486) (lf 95665565319214) (lf 117657945956486) (lf 117657945956486)) (node (lf 31339772813353) (lf 1044959918186889238) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853205) (lf 8191029990041315360788) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 7969849220534656024624) (lf 3211553) (lf 3211553))) (node (node (lf 6375858203) (lf 116556286296118) (lf 6375858203) (lf 6375858203)) (node (lf 55531042054213) (lf 1022424879901212728) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 6125039690877872898070) (lf 57731273252903) (lf 57731273252903)) (lf 3342681))) (node (node (node (lf 319495) (lf 1144013270459334708) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 139652204838996) (lf 3959775267) (lf 3959775267)) (node (lf 14698602707) (lf 7010501415318493364236) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 8191210137324945391642) (lf 1974385) (lf 1974385))) (node (node (lf 139279) (lf 783720896786710572) (lf 139279) (lf 139279)) (node (lf 132503030849709) (lf 1130525561656688652) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 7010483402019495477262) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 8560081973902582349860) (lf 2056411) (lf 2056411))) (node (node (lf 14563877015) (lf 8855473078959908634670) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 1022407286104293408) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087639) (lf 6493992585651732906004) (lf 6376087639) (lf 6376087639)) (node (lf 3211569) (lf 8191210153817619808312) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 139646433427510) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1022424880303865918) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642343) (lf 7010510428015306260502) (lf 66528037642343) (lf 66528037642343)) (lf 3359079))) (node (node (node (lf 598057) (lf 1080980466318344197) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 139652339056726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400518164) (lf 855760899175579660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 6789149504627947126816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 954857687056285740) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 1022438071222370318) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905638600) (lf 8117360104038119899150) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089201) (lf 8560280132286187012132) (lf 2089201) (lf 2089201))) (node (node (lf 981886983751221386) (lf 8265096207105371308084) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 1022413883442593828) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 8117360107336654782484) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 990910671452045372) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012103) (lf 1044959921408114758) (lf 15638012103) (lf 15638012103)) (node (lf 131957033337000) (lf 7969822184643240591382) (lf 131957033337000) (lf 131957033337000)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 810742494416699399) (lf 548899) (lf 548899)) (node (lf 1035923583082487942) (lf 1144037459110920270) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124504285399777292) (lf 6493920523659648335884) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2056395) (lf 8191345243114743496726) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 15033171973) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1080990361923141732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 5682272792713718054926) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 855771894291857440) (lf 8121131061) (lf 8121131061))) (node (node (lf 14295441557) (lf 963865983540707374) (lf 14295441557) (lf 14295441557)) (node (lf 9002839869819446395028) (lf 1022407285433204758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 8191327224318187470862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 828759092486406192) (lf 3260685) (lf 3260685))) (node (node (lf 6375612443) (lf 131953475846196) (lf 6375612443) (lf 6375612443)) (node (lf 1515681) (lf 1044959919260631078) (lf 1515681) (lf 1515681)) (node (lf 1013431976714764448) (lf 8191345242015231868948) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 1144009971790233646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 9371954912317672259668) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 8191048000041778364428) (lf 5839167571) (lf 5839167571)) (node (lf 7584210991) (lf 792718200839471130) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 1144040758115811430) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1022407284762116108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 6789095451536813932558) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 8117540257918819696672) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 117659421818926) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 1022418280818081818) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 8191048004439824875540) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 8117450194722365145136) (lf 3227941) (lf 3227941))) (node (node (lf 6375858191) (lf 14630469686) (lf 6375858191) (lf 6375858191)) (node (lf 109964384813188) (lf 1130525564609478712) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805324288199) (lf 7010483406417541988374) (lf 135805324288199) (lf 135805324288199)) (lf 3473755))) (node (node (node (lf 1368199) (lf 442375) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 123159664394326) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 8560036924712169029644) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 8191327230915257237530) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288604689) (lf 7896017206044386557996) (lf 3288604689) (lf 3288604689)) (node (lf 11879686313) (lf 1022401787338113038) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 8191075022739054264334) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 8117396144929766834212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 131953073193006) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078634) (lf 1022418281220735008) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364418639) (lf 8191093040436098662420) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 8560262128882793775160) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 1080966172667134010) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1130525565012131902) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 8117315072439892623382) (lf 62129454227529) (lf 62129454227529)) (lf 3359083))) (node (node (node (lf 1384583) (lf 14228185172) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 9371954915616207143002) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330785989) (lf 1044912086343712780) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 8191102054232423186464) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1022405086275698708) (lf 1482805) (lf 1482805)) (node (lf 1008925627905540248) (lf 7231952417295469838350) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 8191147093527231856678) (lf 3162371) (lf 3162371))) (node (node (lf 10403094669) (lf 117659824472116) (lf 10403094669) (lf 10403094669)) (node (lf 4228309039) (lf 1022424878559035428) (lf 4228309039) (lf 4228309039)) (node (lf 6510338137) (lf 7231952420594004721684) (lf 6510338137) (lf 6510338137)) (node (lf 3244349) (lf 1044957166320730172) (lf 3244349) (lf 3244349))) (node (node (lf 810740302977712260) (lf 139650460008506) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1044953874296258756) (lf 1130525566756962392) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909355) (lf 855766396733718550) (lf 909355) (lf 909355)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 1035922481355735084) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 16107044942) (lf 3288670247) (lf 3288670247)) (node (lf 43435743043599) (lf 8559955859918876213260) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194661) (lf 6789122479731647971354) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 126450683117575) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 983140) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 6493929531958414721038) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1044923081459990560) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1144009971319881774) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 137998776107030) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 8560289127390813863950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 8560118009296671146032) (lf 3227925) (lf 3227925))) (node (node (lf 4228128783) (lf 102259816349750) (lf 4228128783) (lf 4228128783)) (node (lf 4765294659) (lf 1022424879364341808) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 6789095455934860443670) (lf 1859779) (lf 1859779)) (lf 3490133))) (node (node (node (lf 565253) (lf 954862082686615559) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 14227898452) (lf 12416589993) (lf 12416589993)) (node (lf 6107619411) (lf 7010483400919983849484) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 8560081968405024210970) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 16107044871) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688745) (lf 1022418279878557708) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 8117261024846317568014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 8560280130087163756576) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410069) (lf 8855446057362144362542) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1022424877887946778) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001999) (lf 6493974571253223391252) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 8560262124484747264048) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 819254) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 124807723647036) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 8191075027137100775446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375457))) (node (node (node (lf 204807) (lf 123154362794062) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 117655798054998) (lf 12550758563) (lf 12550758563)) (node (lf 48933972369429) (lf 8117360102938608271372) (lf 48933972369429) (lf 48933972369429)) (node (lf 958547) (lf 6493992592248802672672) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 9371756731943835041836) (lf 10805715087) (lf 10805715087)) (node (lf 16174686353) (lf 792711606386950158) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297449857048) (lf 8560027918612425900046) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114783983) (lf 990882084149493796) (lf 17114783983) (lf 17114783983))) (node (node (lf 1269787) (lf 12080037940) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1022425977802244128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195735) (lf 7010510426915794632724) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522871) (lf 882809985133166652) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 598085) (lf 1022438074846249028) (lf 598085) (lf 598085)) (node (lf 66528037642313) (lf 792716001816215574) (lf 66528037642313) (lf 66528037642313)) (lf 3285391))) (node (node (node (lf 1646725) (lf 1080981567373705302) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 14630715482) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 8560172032700990390284) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023635) (lf 7010555469509138186272) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 8855473077860397006892) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 1022418280415428628) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033349713947) (lf 990869989521588238) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023))) (node (node (lf 14832378005) (lf 8486511179185817124916) (lf 14832378005) (lf 14832378005)) (node (lf 12819325103) (lf 1022439172210409508) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 8560117993903508357140) (lf 53332555800609) (lf 53332555800609)) (node (lf 3547567) (lf 8191327250706466537534) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1144030862041055310) (lf 30239724216359) (lf 30239724216359)) (node (lf 745547) (lf 1044959922884509788) (lf 745547) (lf 745547)) (node (lf 109412288176133264657432618) (lf 1044917583901851670) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1144031961552699470) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119860392116362) (lf 6493893502061884063756) (lf 119860392116362) (lf 119860392116362)) (node (lf 1941675) (lf 8560145016600784257046) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 14630821978) (lf 1646745) (lf 1646745)) (node (lf 1062944631225090188) (lf 15033204832) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 5682263785514463297550) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 8560081971703559094304) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 139649520484396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 1022435872601735188) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825607806998102042) (lf 7969849201842958352398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 8191210143922015158310) (lf 3211529) (lf 3211529))) (node (node (lf 120957017735316) (lf 98964100382772) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819308721) (lf 124805710315558) (lf 12819308721) (lf 12819308721)) (node (lf 15101321437) (lf 8191210134026410508308) (lf 15101321437) (lf 15101321437)) (node (lf 3342663) (lf 8560262135479863541828) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 1144008872278605868) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 117661971955796) (lf 7046766629) (lf 7046766629)) (node (lf 794697) (lf 7231799293808627335180) (lf 794697) (lf 794697)) (node (lf 892973) (lf 8560009910810986151962) (lf 892973) (lf 892973))) (node (node (lf 13624369291) (lf 819205) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 1144040757646000230) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 7969669057857863204878) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 8560145022098342395936) (lf 8523800679) (lf 8523800679))) (node (node (lf 118207768879251) (lf 9371783754641110941742) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 1130524462816133142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 6789077440436839301140) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 990888681219260464) (lf 3211543) (lf 3211543))) (node (node (lf 6375563287) (lf 639030) (lf 6375563287) (lf 6375563287)) (node (lf 8338874188302428700867) (lf 1044959919931719728) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 8117261029244364079126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227993))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 131955623329876) (lf 3154485291) (lf 3154485291)) (node (lf 14698586323) (lf 8560009903114404757516) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 999883785980313626) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 17046741118) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 1022435872064864268) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 6493974567954688507918) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 792723698397610020) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 95665565499438) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1022439171539320858) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523620447) (lf 7969714097152671875092) (lf 8523620447) (lf 8523620447)) (node (lf 3408175) (lf 999900278654730296) (lf 3408175) (lf 3408175))) (node (node (lf 1319057) (lf 16107044918) (lf 1319057) (lf 1319057)) (node (lf 127007083520195) (lf 124809468690492) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 8191093041535610290198) (lf 62129454243941) (lf 62129454243941)) (lf 3424613))) (node (node (node (lf 598033) (lf 963886877550231636) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 8117396131735627300876) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 8191093047033168429088) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1008900880974069804) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1022424877082640398) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509721) (lf 792711603769704462) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114587327) (lf 8560145024297365651492) (lf 17114587327) (lf 17114587327))) (node (node (lf 14698111115) (lf 9371783757939645825076) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1130525562998865952) (lf 1564735) (lf 1564735)) (node (lf 139653010940122) (lf 7010555462912068419604) (lf 139653010940122) (lf 139653010940122)) (node (lf 3359035) (lf 990899676335603772) (lf 3359035) (lf 3359035))) (node (node (lf 88255274378863047984037892) (lf 9371954898024021098554) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1022438074980466758) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 8560081966206000955414) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 1144034160575987790) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 565261) (lf 8559928838321111941132) (lf 565261) (lf 565261)) (node (lf 1958059) (lf 8560181045397803286550) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 123154362826848) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 15033368672) (lf 26941189316623) (lf 26941189316623)) (node (lf 9002984002601856041108) (lf 7231790287708884205582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8117396142730743578656) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 9371756733043346669614) (lf 14295408787) (lf 14295408787)) (node (lf 828761849185206420) (lf 1044959918052671508) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733373595) (lf 8560172033800502018062) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 2214813719) (lf 1035926878395613236) (lf 2214813719) (lf 2214813719)) (node (lf 1564833) (lf 1022435873809694758) (lf 1564833) (lf 1564833)) (node (lf 123709890961569) (lf 8560181044298291658772) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457359) (lf 8191345269503022563398) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 11677319173) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 8486511196778003169364) (lf 11342766245) (lf 11342766245)) (node (lf 7584096329) (lf 5903651734897633214476) (lf 7584096329) (lf 7584096329)) (node (lf 7584211047) (lf 8191102050933888303130) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988683) (lf 15435874309) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 17046683768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 5903651735997144842254) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 7969885240535582031904) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657878806662) (lf 11677581358) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136309) (lf 1022405086678351898) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305045) (lf 8559964871516177481748) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 8117423173124600873008) (lf 3244321) (lf 3244321))) (node (node (lf 4228046863) (lf 14227767350) (lf 4228046863) (lf 4228046863)) (node (lf 6778691653) (lf 1022425979412856888) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118798918) (lf 6493974572352735019030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067))) (node (node (node (lf 581639) (lf 123154362794038) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 8265123247394833252438) (lf 3959775243) (lf 3959775243)) (node (lf 14430134467) (lf 7231862344203410636812) (lf 14430134467) (lf 14430134467)) (node (lf 7584161841) (lf 8560145018799807512602) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214731789) (lf 6862972516317008347180) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 1044959917515800588) (lf 11879702697) (lf 11879702697)) (node (lf 53332287332425) (lf 7305631307199385174030) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056379) (lf 828752495416639524) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 1035923579860729902) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1022408385615937568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 7010501419716539875348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 8560145035292481929272) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 17046683702) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 972881979761164350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 7231871356900223533078) (lf 62129454243913) (lf 62129454243913)) (lf 3408231))) (node (node (node (lf 79791760605869320014184452) (lf 1080980466318344199) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 1008926170010091610) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510599237843) (lf 882782497342455820) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023669) (lf 7305658338692754096160) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1022439170734014478) (lf 12550824099) (lf 12550824099)) (node (lf 8265118743802991411352) (lf 8191147080333092323342) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089185) (lf 6789194543922755797030) (lf 2089185) (lf 2089185))) (node (node (lf 10805797013) (lf 954862083760619572) (lf 10805797013) (lf 10805797013)) (node (lf 4228341807) (lf 1022418281489170468) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051161) (lf 8191147083631627206676) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506491) (lf 999917870841004092) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1022438076188426328) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 8117396137233185439766) (lf 892971) (lf 892971)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 819278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 6789068428839538032652) (lf 6375989319) (lf 6375989319)) (node (lf 2056363) (lf 8560280124589605617686) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 15033475168) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 126451891093604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587159) (lf 5903633721598635327502) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564565) (lf 972865486348320800) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136316053) (lf 1008901980485500974) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 1022408384944848918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 8560262105793049591822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 7010591507102250238000) (lf 3293453) (lf 3293453))) (node (node (lf 2214780943) (lf 12080578612) (lf 2214780943) (lf 2214780943)) (node (lf 1450145) (lf 1022418282294476848) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 8560280123490093989908) (lf 827491) (lf 827491)) (lf 3391829))) (node (node (node (lf 106501) (lf 1144009971924451374) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 1035944469373681748) (lf 11879653541) (lf 11879653541)) (node (lf 6107603027) (lf 6125039685380314759180) (lf 6107603027) (lf 6107603027)) (node (lf 8523735143) (lf 7010555466210603302938) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154255887) (lf 1144040758250029158) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1022408384273760268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068439) (lf 7010456380421731205134) (lf 135804653068439) (lf 135804653068439)) (node (lf 139654554501334) (lf 8191327234213792120864) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3825410071) (lf 8265123225404600696878) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 124804905009178) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690034767) (lf 8559982885914686996500) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260709) (lf 8191246178216592326704) (lf 3260709) (lf 3260709))) (node (node (lf 10551960982613844508694) (lf 1035951066443415606) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 954873085387358340) (lf 1044959920468590648) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805324288167) (lf 7231844335302459260950) (lf 135805324288167) (lf 135805324288167)) (lf 3490139))) (node (node (node (lf 1630343) (lf 139647037456438) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 9371954913417183887446) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 792710504258076684) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 8191345245313766752282) (lf 16175145137) (lf 16175145137))) (node (node (lf 270353) (lf 8043591158634331406380) (lf 270353) (lf 270353)) (node (lf 11879686289) (lf 1022405085873045518) (lf 11879686289) (lf 11879686289)) (node (lf 103971162662587912732344344) (lf 8560009904213916385294) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902398014) (lf 8191183121224739258404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942553) (lf 11677925422) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078618) (lf 124805307662368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376054863) (lf 8560027921910960783380) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 8191345261806441168952) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 12482887738) (lf 12013854883) (lf 12013854883)) (node (lf 598087) (lf 1044959920871243838) (lf 598087) (lf 598087)) (node (lf 62129454227497) (lf 8191102048734865047574) (lf 62129454227497) (lf 62129454227497)) (lf 3391851))) (node (node (node (lf 1646727) (lf 1008923973335646294) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 14630551642) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 7969849200743446724620) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007219) (lf 8560036935707285307424) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 119858310889516) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286643) (lf 1022407285298987028) (lf 33538930286643) (lf 33538930286643)) (node (lf 1008925627771322520) (lf 8191183109130111352846) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139))) (node (node (lf 14832328853) (lf 8265123228703135580212) (lf 14832328853) (lf 14832328853)) (node (lf 69823216672815) (lf 1022425978070679588) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 7969822183543728963604) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309885) (lf 8117459209618201296958) (lf 3309885) (lf 3309885))) (node (node (lf 810742502000967812) (lf 963886874261880910) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 1044959922616074328) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 882787994900594710) (lf 811083) (lf 811083)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 1080958476085460999) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 983118) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644899552838074382) (lf 5682272791614206427148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 925805) (lf 720660606801412122) (lf 925805) (lf 925805))) (node (node (lf 10403045515) (lf 126452897726564) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 139646433427556) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641372183) (lf 6789077437138304417806) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 7231979448788838760480) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 837765193437495342) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 1022424877619511318) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 5682272796012252938260) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 855780690384879664) (lf 3277077) (lf 3277077))) (node (node (lf 6375612431) (lf 1008908577555300406) (lf 6375612431) (lf 6375612431)) (node (lf 13356277955) (lf 1022435874480783408) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 693636810013884438) (lf 1859747) (lf 1859747)) (lf 3359063))) (node (node (node (lf 1155205) (lf 981883680853491719) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 8855473099850629562452) (lf 15637815465) (lf 15637815465)) (node (lf 6107586627) (lf 7231844329804901122060) (lf 6107586627) (lf 6107586627)) (node (lf 7449731119) (lf 7010591495007622332442) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174434898054) (lf 16107233392) (lf 79174434898054) (lf 79174434898054)) (node (lf 62125695672361) (lf 124803965485068) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 8191048001141289992206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164280) (lf 8560289137286418513952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893717) (lf 123156980039726) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 1022425977399590938) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701911) (lf 6789122476433113088020) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 8191345257408394657840) (lf 3326247) (lf 3326247))) (node (node (lf 6509830169) (lf 139646433263670) (lf 6509830169) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 124807857881148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 8560009908611962896406) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145))) (node (node (node (lf 335879) (lf 1089614) (lf 335879) (lf 335879)) (node (lf 12550758539) (lf 14362116182) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 8191147079233580695564) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 6789140497428692369440) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 1008900880973873196) (lf 11879456911) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 1022413881966198798) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709622509781) (lf 7010510423617259749390) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783967) (lf 999889283538452516) (lf 17114783967) (lf 17114783967))) (node (node (lf 6107389979) (lf 1144013269854765108) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 1022435873407041568) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 8191102047635353419796) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178809) (lf 972881979022753852) (lf 3178809) (lf 3178809))) (node (node (lf 29140078338083) (lf 117660227125306) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286981) (lf 1022439174357893188) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 7010555464011580047382) (lf 66528037642281) (lf 66528037642281)) (lf 3375473))) (node (node (node (lf 1253521) (lf 117656804851798) (lf 1253521) (lf 1253521)) (node (lf 792728653582860428) (lf 1144034160576233562) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134704738771141) (lf 8191246158425383026700) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023603) (lf 7231916398394055458848) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1035922480349102124) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 124804502355988) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961290) (lf 999877188910546958) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 990883183661121574) (lf 3514795) (lf 3514795))) (node (node (lf 14832377997) (lf 8855446060660679245876) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 1130525563267301412) (lf 17114325179) (lf 17114325179)) (node (lf 6510321697) (lf 855765297222090772) (lf 6510321697) (lf 6510321697)) (node (lf 3260741) (lf 8560262132181328658494) (lf 3260741) (lf 3260741))) (node (node (lf 30239724199971) (lf 981902372551442510) (lf 30239724199971) (lf 30239724199971)) (node (lf 614411) (lf 1044959923018727518) (lf 614411) (lf 614411)) (node (lf 1958125) (lf 7231979443291280621590) (lf 1958125) (lf 1958125)) (lf 3539321))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 88859811120685952419553286) (lf 1008926169741606990) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 761931) (lf 6789041407241773760524) (lf 761931) (lf 761931)) (node (lf 1958115) (lf 8117450180428713984022) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 14630838362) (lf 1646761) (lf 1646761)) (node (lf 1062946280693858444) (lf 8855473106447699329120) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 5903624714399380570126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859763) (lf 828750296393383968) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 810743594062610478) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1022438071625023508) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 8117423154432903200782) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 8560145025396877279270) (lf 3227913) (lf 3227913))) (node (node (lf 120957017735308) (lf 12080414772) (lf 120957017735308) (lf 120957017735308)) (node (lf 12819308705) (lf 1022421580158320678) (lf 12819308705) (lf 12819308705)) (node (lf 15101321433) (lf 8560145015501272629268) (lf 15101321433) (lf 15101321433)) (node (lf 3375437) (lf 8191345268403510935620) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204363) (lf 1144008872412823596) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 9371909876321398472788) (lf 3825606697) (lf 3825606697)) (node (lf 925769) (lf 8117243009348296425484) (lf 925769) (lf 925769)) (node (lf 16175177901) (lf 8191093043734633545754) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 1089636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 139653412798566) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881991) (lf 8117243010447808053262) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 7305793446681575456800) (lf 8523800663) (lf 8523800663))) (node (node (lf 83573018345606) (lf 1008901980485697582) (lf 83573018345606) (lf 83573018345606)) (node (lf 93696104730988573316399126) (lf 1022439171270885398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890978005) (lf 7010438369321756573716) (lf 123709890978005) (lf 123709890978005)) (node (lf 3326231) (lf 999895880608219184) (lf 3326231) (lf 3326231))) (node (node (lf 4228079631) (lf 139646433083446) (lf 4228079631) (lf 4228079631)) (node (lf 1613893) (lf 124806918275128) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 8191048005539336503318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277145))) (node (node (node (lf 122887) (lf 12080021511) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 14228062292) (lf 3959791659) (lf 3959791659)) (node (lf 14295916739) (lf 6789140486433576091660) (lf 14295916739) (lf 14295916739)) (node (lf 16040911023) (lf 7231979445490303877146) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 17046683655) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 1022438071088152588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348821) (lf 6789122473134578204686) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 7010555471708161441828) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 11677761582) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1130525562596212762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 8191075026037589147668) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457327) (lf 1044936275599523896) (lf 3457327) (lf 3457327))) (node (node (lf 15100813457) (lf 1144046255204073526) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 138003608223804) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 8560027923010472411158) (lf 66527500755045) (lf 66527500755045)) (lf 3457381))) (node (node (node (lf 335897) (lf 1008922871206674439) (lf 335897) (lf 335897)) (node (lf 33538393350157) (lf 14362280022) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726248130400632900) (lf 8191183108030599725068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 8560027928508030550048) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 11543363628) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1022425976594284558) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493385) (lf 7010555459613533536270) (lf 123709622493385) (lf 123709622493385)) (node (lf 9408965512754617893054) (lf 8191246171619522560036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698373275) (lf 1008905279020580916) (lf 14698373275) (lf 14698373275)) (node (lf 34638576148527) (lf 1044959918857977888) (lf 34638576148527) (lf 34638576148527)) (node (lf 139653010940118) (lf 7231916391796985692180) (lf 139653010940118) (lf 139653010940118)) (node (lf 3391803) (lf 999906875724562492) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414891845003001860) (lf 12483067962) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1022439174492110918) (lf 13490512069) (lf 13490512069)) (node (lf 128108541313192) (lf 828744798835245078) (lf 128108541313192) (lf 128108541313192)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 123152013983822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 761869) (lf 5903624713299868942348) (lf 761869) (lf 761869)) (node (lf 1859787) (lf 8191327228716233981974) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 1035951068658057312) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 1144037459111116896) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002017000365523092) (lf 8191020979543525720078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131109) (lf 8191183119025716002848) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136283283) (lf 837765192095285294) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 1022401787874983958) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 7969885230639977381902) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 8191345251910836518950) (lf 3195149) (lf 3195149))) (node (node (lf 2214813711) (lf 9371981916323250487348) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 1022438072832983078) (lf 12416589985) (lf 12416589985)) (node (lf 15101304993) (lf 8191327227616722354196) (lf 15101304993) (lf 15101304993)) (node (lf 3244369) (lf 8191345279398627213400) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 11678031918) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 8855446078252865290324) (lf 11879653543) (lf 11879653543)) (node (lf 12396716473472877395984) (lf 6493947545257412608012) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8523751535) (lf 8560036932408750424090) (lf 8523751535) (lf 8523751535))) (node (node (lf 11611021453) (lf 15436128358) (lf 11611021453) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 1022398488668962828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 6125012664882062114830) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 8191246169420499304480) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1144009971320078382) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 1022407285701640218) (lf 66524279136297) (lf 66524279136297)) (node (lf 123160135155924) (lf 5903651739295679725588) (lf 123160135155924) (lf 123160135155924)) (node (lf 3277089) (lf 8191210149419573297200) (lf 3277089) (lf 3277089))) (node (node (lf 6375530511) (lf 14362001462) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115941660810297348) (lf 1022435875017654328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 6789122477532624715798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835))) (node (node (node (lf 1171591) (lf 442373) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 119861129461846) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 8191093036038052151308) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 8191237158922709663770) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 95669054717996) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 1022398488803180558) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769429) (lf 7969714093854136991758) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 7010591500505180471332) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 126455514972206) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 792721501991600160) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087631) (lf 7231862348601457147924) (lf 6376087631) (lf 6376087631)) (node (lf 3260721) (lf 8117450199120411656248) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 981886979388588090) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575395639430) (lf 1022435875420307518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 7305658333195195957270) (lf 62129454243881) (lf 62129454243881)) (lf 3424615))) (node (node (node (lf 1187975) (lf 14227767301) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8486511200076538052698) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 990868890009960460) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056437) (lf 7969741125347505913888) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 8265105209906579554348) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1130525561790906382) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905638552) (lf 8560081961807954444302) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1974497) (lf 792724797909237798) (lf 1974497) (lf 1974497))) (node (node (lf 10805797005) (lf 116560312827956) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705583) (lf 124805576097828) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338141) (lf 8560081965106489327636) (lf 6510338141) (lf 6510338141)) (node (lf 3522875) (lf 1044953867785797692) (lf 3522875) (lf 3522875))) (node (node (lf 6641602578041397330052) (lf 12483231802) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 1130524467245318232) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 8191183113528157863958) (lf 909411) (lf 909411)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 981879282806915079) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1080990361923141710) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 7231790286609372577804) (lf 5302181903) (lf 5302181903)) (node (lf 1663147) (lf 8560289131788860375062) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 15033491552) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 15435874404) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775721031) (lf 6051207674188580175886) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 990879885126238240) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295670933) (lf 95665565122606) (lf 14295670933) (lf 14295670933)) (node (lf 1098979476296204436) (lf 1022418280549646358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029609626) (lf 8191345238716696985614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 7969822198936891752496) (lf 3178773) (lf 3178773))) (node (node (lf 4228128791) (lf 1144013269855305780) (lf 4228128791) (lf 4228128791)) (node (lf 104465954111648) (lf 124806381404208) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 5903651740395191353366) (lf 843875) (lf 843875)) (lf 3424597))) (node (node (node (lf 172037) (lf 98965106638900) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 1080980466318475348) (lf 12416524453) (lf 12416524453)) (node (lf 5704933443) (lf 6493974566855176880140) (lf 5704933443) (lf 5704933443)) (node (lf 7449927727) (lf 7969786158045244817434) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 16107044869) (lf 5301739535) (lf 5301739535)) (node (lf 1450033) (lf 1022413881831981068) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 7231817309306648477710) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295513) (lf 8560262115688654241824) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972893719) (lf 119858445107246) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 137999044542490) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701915) (lf 6051252713483388846100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 8117540266714912718896) (lf 3309861) (lf 3309861))) (node (node (lf 10551960982613844508686) (lf 15033172022) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 116561454579844) (lf 124807320944700) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108608413863) (lf 7969714098252183502870) (lf 128108608413863) (lf 128108608413863)) (lf 3539291))) (node (node (node (lf 57349) (lf 12483338298) (lf 57349) (lf 57349)) (node (lf 12550791339) (lf 1035945568885309526) (lf 12550791339) (lf 12550791339)) (node (lf 51133264076883) (lf 7010555458514021908492) (lf 51133264076883) (lf 51133264076883)) (node (lf 1085498367919587504) (lf 8560289133987883630618) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 401425) (lf 8855247897879028072492) (lf 401425) (lf 401425)) (node (lf 16174686381) (lf 1022407284896333838) (lf 16174686381) (lf 16174686381)) (node (lf 103972048106303450790821912) (lf 7010501416418004992014) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544365527102) (lf 8560118002699601379364) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14564139161) (lf 1144009971320422446) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998013082) (lf 1022421579755667488) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523604055) (lf 6494001592850987663380) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 8560280143281303289912) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 1144016568389845050) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1022425980218163268) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 8560036930209727168534) (lf 66527500738633) (lf 66527500738633)) (lf 3457387))) (node (node (node (lf 1253509) (lf 117656804687958) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 126458467762266) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 8191210129628363997196) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056439) (lf 6789194540624220913696) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 1022408384810631188) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 8560117990604973473806) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 8117396146029278461990) (lf 3227907) (lf 3227907))) (node (node (lf 14832328845) (lf 8486484157588052852788) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 1022435873675477028) (lf 8523341879) (lf 8523341879)) (node (lf 6510338081) (lf 8117396136133673811988) (lf 6510338081) (lf 6510338081)) (node (lf 3326269) (lf 8191246185913173721150) (lf 3326269) (lf 3326269))) (node (node (lf 810742502202318980) (lf 1008922871206674510) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 647243) (lf 1022439175968505948) (lf 647243) (lf 647243)) (node (lf 811051) (lf 891795194289553430) (lf 811051) (lf 811051)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 11543085061) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 139646433427534) (lf 7046766631) (lf 7046766631)) (node (lf 794703) (lf 5903633720499123699724) (lf 794703) (lf 794703)) (node (lf 7584194605) (lf 7010483408616565243930) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 131948912345093) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 17046683748) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038939215151174) (lf 675618013457858574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 8264979110216524578862) (lf 3691175955) (lf 3691175955)) (node (lf 34638307581975) (lf 1022425977131155478) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817045) (lf 5903633724897170210836) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293461) (lf 882802288551755824) (lf 3293461) (lf 3293461))) (node (node (lf 6375858209) (lf 12482723894) (lf 6375858209) (lf 6375858209)) (node (lf 13624713411) (lf 1022438073504071728) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 7010456384819777716246) (lf 59930430971941) (lf 59930430971941)) (lf 3424599))) (node (node (node (lf 1220741) (lf 98965107015732) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 1035944470581657684) (lf 15637881001) (lf 15637881001)) (node (lf 6107586579) (lf 7305631306099873546252) (lf 6107586579) (lf 6107586579)) (node (lf 16175194343) (lf 8191183115727181119514) (lf 16175194343) (lf 16175194343))) (node (node (lf 95667176464518) (lf 983045) (lf 95667176464518) (lf 95667176464518)) (node (lf 62125695672337) (lf 1022421578413490188) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 8559982882616152113166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 7010510435711887654948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825475609) (lf 9371954891426951331886) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 1022435873004388378) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 720657308266528788) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 855785088431390776) (lf 3375405) (lf 3375405))) (node (node (lf 6509830161) (lf 126451891093558) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 124809065988156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 6789140491931134230550) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 598023) (lf 638983) (lf 598023) (lf 598023)) (node (lf 6862972516324592599178) (lf 8855473100950141190230) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133264076869) (lf 8560081960708442816524) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 738678303845810208) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 11543167020) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1022418280012775438) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 7305658328797149446158) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783935) (lf 1044925280483246116) (lf 17114783935) (lf 17114783935))) (node (node (lf 12550627475) (lf 7896044232040197341236) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 1022438072430329888) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1144037465621479638) (lf 8560036929110215540756) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227961) (lf 990896377800671292) (lf 3227961) (lf 3227961))) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1130525565414785092) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 7969786155846221561878) (lf 132506789404841) (lf 132506789404841)) (lf 3408241))) (node (node (node (lf 1384593) (lf 14362386518) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907620) (lf 139652607492186) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 8191327223218675843084) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 7969786161343779700768) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 1022421578950361108) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 1044913185855340558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 999890383050080294) (lf 3547567) (lf 3547567))) (node (node (lf 14832279693) (lf 123157382692916) (lf 14832279693) (lf 14832279693)) (node (lf 17114325167) (lf 1044959919126413348) (lf 17114325167) (lf 17114325167)) (node (lf 6510288929) (lf 990873288056471572) (lf 6510288929) (lf 6510288929)) (node (lf 3162439) (lf 8191345265104976052286) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 1008923970718318670) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 1130531064717836382) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 7969849206241004863510) (lf 1941731) (lf 1941731)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 96218610196643) (lf 119854821228622) (lf 96218610196643) (lf 96218610196643)) (node (lf 5033730061) (lf 7010402336126691033100) (lf 5033730061) (lf 5033730061)) (node (lf 2056431) (lf 8191237156723686408214) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 1144034161180262490) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (node (lf 8117540287063797563540) (lf 6493920524759159963662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1728691) (lf 7010591498306157215776) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645284720644) (lf 6862999539014284247086) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025317) (lf 1022439171136667668) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350219) (lf 8191210130727875624974) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 8191237165519779430438) (lf 3260681) (lf 3260681))) (node (node (lf 120956615032972) (lf 1144013269855141940) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564857) (lf 1022424878693253158) (lf 1564857) (lf 1564857)) (node (lf 15101321377) (lf 8560172037099036901396) (lf 15101321377) (lf 15101321377)) (node (lf 3457357) (lf 8191327255104513048646) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 95666571755566) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 119860995244116) (lf 7046832169) (lf 7046832169)) (node (lf 925793) (lf 8191029985643268849676) (lf 925793) (lf 925793)) (node (lf 16108069036) (lf 6494001596149522546714) (lf 16108069036) (lf 16108069036))) (node (node (lf 1155085) (lf 1106020) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 16107110512) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653084887) (lf 8191029986742780477454) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 8117450185926272122912) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 1035923578652573742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 1130525562327777302) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 7969669061156398088212) (lf 15101305051) (lf 15101305051)) (node (lf 3490079) (lf 1044931877553012784) (lf 3490079) (lf 3490079))) (node (node (lf 6375563279) (lf 1008922871206674486) (lf 6375563279) (lf 6375563279)) (node (lf 6778593349) (lf 1022421581366280248) (lf 6778593349) (lf 6778593349)) (node (lf 1892455) (lf 8559982887014198624278) (lf 1892455) (lf 1892455)) (lf 3293529))) (node (node (node (lf 188423) (lf 1144013269854748677) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 1144030862041350228) (lf 3959808043) (lf 3959808043)) (node (lf 14295916691) (lf 738667308729532428) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 7969849208440028119066) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 1022439170599796748) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 720654009731645454) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 8191147092427720228900) (lf 2089211) (lf 2089211))) (node (node (lf 12416393367) (lf 1144009971320258606) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1044959918455324698) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 8560009907512451268628) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522863) (lf 8117423177522647384120) (lf 3522863) (lf 3522863))) (node (node (lf 1843361) (lf 983094) (lf 1843361) (lf 1843361)) (node (lf 963880284776317062) (lf 127558583386172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273498697) (lf 6494001593950499291158) (lf 57731273498697) (lf 57731273498697)) (lf 3506533))) (node (node (node (lf 598041) (lf 1008922873824018516) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 1144031961552978006) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726246480931749908) (lf 8560117989505461846028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 6494001599448057430048) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 7896161321232462676012) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1022435872199081998) (lf 12148170915) (lf 12148170915)) (node (lf 123709622493337) (lf 7969786151448175050766) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114734817) (lf 8191327236412815376420) (lf 17114734817) (lf 17114734817))) (node (node (lf 120409073868939) (lf 12080234548) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341815) (lf 1022408385884373028) (lf 4228341815) (lf 4228341815)) (node (lf 139652943790294) (lf 7969786154746709934100) (lf 139652943790294) (lf 139652943790294)) (node (lf 3440955) (lf 1044942872669356092) (lf 3440955) (lf 3440955))) (node (node (lf 95119098552483) (lf 1144016568390025274) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564270279) (lf 1130525565549002822) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 7010591492808599076886) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 15033172046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6241689613) (lf 6051198665889813790732) (lf 6241689613) (lf 6241689613)) (node (lf 1859755) (lf 8560262110191096102934) (lf 1859755) (lf 1859755))) (node (node (lf 2885787659) (lf 1080987064931844192) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 139653010145376) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834291348) (lf 8559955861018387841038) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121131093) (lf 8560118000500578123808) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147957909) (lf 95662746550318) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319124) (lf 1022405086409916438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 8560181040999756775438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8560280133385698639910) (lf 3244301) (lf 3244301))) (node (node (lf 4228128795) (lf 1080962874669400116) (lf 4228128795) (lf 4228128795)) (node (lf 1515697) (lf 1130525563401519142) (lf 1515697) (lf 1515697)) (node (lf 15101272225) (lf 8560262109091584475156) (lf 15101272225) (lf 15101272225)) (node (lf 3342675) (lf 8560280160873489334360) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597603) (lf 11677319175) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 123159530176596) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 7010456379322219577356) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 6789194537325686030362) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 15436144742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 1022405085738827788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 6493947546356924235790) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 8560181050895361425440) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 116559910174766) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 1022408385213284378) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 6493947549655459119124) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8560145030894435418160) (lf 3195173) (lf 3195173))) (node (node (lf 6375858199) (lf 119854821228598) (lf 6375858199) (lf 6375858199)) (node (lf 117111478853827) (lf 1022438074040942648) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563297027211302) (lf 720658407778156566) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440987))) (node (node (node (lf 1237127) (lf 1089590) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 9371927891819419615318) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 8191102043237306908684) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 8560172040397571784730) (lf 16175194289) (lf 16175194289))) (node (node (lf 139277) (lf 9371729710346070769708) (lf 139277) (lf 139277)) (node (lf 16174686383) (lf 1022399588314824718) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 8117288046444081840142) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 7231952429390097743908) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877013) (lf 9371981913024715604014) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 1022413883174158368) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604059) (lf 8117306064141126238228) (lf 8523604059) (lf 8523604059)) (node (lf 3309873) (lf 8191327247407931654200) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 1008908577555464250) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1022438074443595838) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 7969741119849947774998) (lf 66528037642341) (lf 66528037642341)) (lf 3457383))) (node (node (node (lf 1253511) (lf 14228168788) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 123159932829786) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 999876089398919180) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007267) (lf 8117315077937450762272) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 963864886311043116) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 1044959917650018318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 977398781112287384) (lf 7010591488410552565774) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17047617760) (lf 8117360117232259432486) (lf 17047617760) (lf 17047617760))) (node (node (lf 14832378011) (lf 8043744285419708792884) (lf 14832378011) (lf 14832378011)) (node (lf 8523341883) (lf 1022421580024102948) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 7010591491709087449108) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178813) (lf 999920069864292412) (lf 3178813) (lf 3178813))) (node (node (lf 774711505958748292) (lf 1144016568390189114) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638143177) (lf 1022439175700070488) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 8560117995003019984918) (lf 909387) (lf 909387)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 1035922479140667399) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 15435874382) (lf 2751782949) (lf 2751782949)) (node (lf 6375989263) (lf 8191020978444014092300) (lf 6375989263) (lf 6375989263)) (node (lf 9224444023323630321834) (lf 6493974574551758274586) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476770955) (lf 1144037459715145824) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 16107044964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 6124994650483552600078) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 999887084515196960) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 11677384750) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 124804636573718) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 8560280120191559106574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 8191183127821809025072) (lf 3195157) (lf 3195157))) (node (node (lf 6375612439) (lf 139650057355316) (lf 6375612439) (lf 6375612439)) (node (lf 1597507) (lf 138000520937520) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 6493947550754970746902) (lf 1892579) (lf 1892579)) (lf 3473749))) (node (node (node (lf 303109) (lf 837768490630152199) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 116556286427220) (lf 15637749925) (lf 15637749925)) (node (lf 5704933395) (lf 6789122472035066576908) (lf 5704933395) (lf 5704933395)) (node (lf 8523735119) (lf 8191147086930162090010) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301985295) (lf 16107217008) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 828739303894351884) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 7969687072256372719630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 8191345248612301635616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797333) (lf 9371927869829187059758) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 1022421579353014298) (lf 12416622761) (lf 12416622761)) (node (lf 6510338139) (lf 6125039689778361270292) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 8191327243009885143088) (lf 3162407) (lf 3162407))) (node (node (lf 10551960982613441822734) (lf 1144037459110920246) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1630279) (lf 138001460478012) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 8117288050842128351254) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163))) (node (node (node (lf 139271) (lf 119855827861582) (lf 139271) (lf 139271)) (node (lf 11745452171) (lf 1080981565830103126) (lf 11745452171) (lf 11745452171)) (node (lf 48933972369477) (lf 7231916387398939181068) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 6125057710773940551712) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 98967589650476) (lf 9731956877) (lf 9731956877)) (node (lf 16174686377) (lf 1022408384407977998) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 8191093037137563779086) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 115457101795695841518534718) (lf 855774093315112996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7969822190145161576596) (lf 139649654702126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 1022424878290599968) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523604047) (lf 6789149498030877360148) (lf 8523604047) (lf 8523604047)) (node (lf 3473719) (lf 8560289150480558047288) (lf 3473719) (lf 3473719))) (node (node (lf 8338730055520019054755) (lf 8265096210403906191418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022435875822960708) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 6789194535126662774806) (lf 66527500738601) (lf 66527500738601)) (lf 3539307))) (node (node (node (lf 1384581) (lf 1035945571099918422) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 131956025983066) (lf 130304007577741) (lf 130304007577741)) (node (lf 134705007239381) (lf 8191237151226128269324) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023651) (lf 792721499374354464) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 11543543852) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 1022413882368851988) (lf 33538930286613) (lf 33538930286613)) (node (lf 52233044189211) (lf 855761998687207438) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 8191183122324250886182) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 119858847760436) (lf 10805747853) (lf 10805747853)) (node (lf 8523341871) (lf 1022438072698765348) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 8191183112428646236180) (lf 6510321753) (lf 6510321753)) (node (lf 3350935) (lf 8117540274411494113342) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 14227767374) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1130525567025397852) (lf 614467) (lf 614467)) (node (lf 614443) (lf 999881586957058070) (lf 614443) (lf 614443)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 11543814188) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 17046683726) (lf 3288670245) (lf 3288670245)) (node (lf 925775) (lf 6493929530858903093260) (lf 925775) (lf 925775)) (node (lf 893029) (lf 8117288053041151606810) (lf 893029) (lf 893029))) (node (node (lf 13624270987) (lf 131948912345095) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 131956831289446) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 7010438366023221690382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 8117423164328507850784) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 8855274920576303972398) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1022435872735952918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321755) (lf 6124994653782087483412) (lf 6510321755) (lf 6510321755)) (node (lf 3326229) (lf 891809487940714544) (lf 3326229) (lf 3326229))) (node (node (lf 1812127759) (lf 1144016568389681206) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 1022439173015715888) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7231817313704694988822) (lf 57731139018789) (lf 57731139018789)) (lf 3490135))) (node (node (node (lf 1351813) (lf 1035926879402246196) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 126458065109076) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 102157552558725185994768402) (lf 8117288045344570212364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17114734831) (lf 8560117997202043240474) (lf 17114734831) (lf 17114734831))) (node (node (lf 95667109314694) (lf 1089656) (lf 95667109314694) (lf 95667109314694)) (node (lf 11215841098488869093392) (lf 1022424876948422668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061472918) (lf 6051252710184853962766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543862660726840) (lf 8560036937906308562980) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972959257) (lf 1035923578652753966) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 1022438072027676698) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701903) (lf 7010483405318030360596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440941) (lf 882806686598266936) (lf 3440941) (lf 3440941))) (node (node (lf 1297089471455625232) (lf 15435874358) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821735768226848774) (lf 124809334456380) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 738672806287671318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 204817) (lf 1105998) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 1035945570093285462) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 7010591487311040937996) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 7010501426313609642016) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1144008871808253996) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 124804099702798) (lf 3691421747) (lf 3691421747)) (node (lf 119311441764505) (lf 8117315068041846112270) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114718431) (lf 8117423166527531106340) (lf 17114718431) (lf 17114718431))) (node (node (lf 14698111123) (lf 837768493448773684) (lf 14698111123) (lf 14698111123)) (node (lf 173726931304500) (lf 1130524463487221792) (lf 173726931304500) (lf 173726931304500)) (node (lf 123160269373654) (lf 6789194534027151147028) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277113) (lf 999903577189630012) (lf 3277113) (lf 3277113))) (node (node (lf 55528894341157) (lf 8855446063959214129210) (lf 55528894341157) (lf 55528894341157)) (node (lf 729161) (lf 1044959921273897028) (lf 729161) (lf 729161)) (node (lf 131957033582792) (lf 8117360108436166410262) (lf 131957033582792) (lf 131957033582792)) (lf 3441009))) (node (node (node (lf 1646737) (lf 1008926172224684122) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1035951066443448416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771093) (lf 8191345237617185357836) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056403) (lf 8117360113933724549152) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1022424877485293588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 7231979438893234110478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 1044926379994873894) (lf 3383707) (lf 3383707))) (node (node (lf 87971266199692) (lf 1035926877187637300) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866543) (lf 1022413883576811558) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517664) (lf 999880487445430292) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 8560280146579838173246) (lf 3211591) (lf 3211591))) (node (node (lf 88858040197222780681601030) (lf 1080981565829988430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 5534662810227242549260) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 8117423158830949711894) (lf 2056429) (lf 2056429)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p30085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4922dec5970b7916ee2cb85ba8b73165c2dc45b78b2e16da0f6c03f03d907d601f81f483e300fc0f841f3807e07ca1d8c04107610ed602083b4876701041d943538d960d4a010c03f004140e636490388fa301443e84fdd80823f72378c6f1002542be05c809d013f027c30b50ad8d1203f485350ab8c1e096c12c86892153112c2268030a14f183c30680a5202542967768f1106363762851c1890306025405750a18c6616b284fc09f0175427602680510559426e36186c513b9400e31c8557016e3ecc801829684d318840ef8268a1331b0c3608a7ca12f164c2ca8a94a12b423c8464e619d4e167c730509384a205b414050918882122a847c53f0a6a2822846ca0f0a9629ba845c3e707d60e8a844ce631a8a0be4746402180e200840f84d89991a10546c44f759a0e10547ba4e1f9c3e36dc0cf8ccea10f200c3df50858b2a18d435481fd0b591d063f18740a1070c9c18550818872151c27e478b8fc61e2a83fc5470d9d41f61778688a0f70b541425079807a00fc7d55077998a0be464247e98fee10bc3f44fb19f6219a283ac217172141b6836806aa0e718f42dc47c58fc61f12382c7ef0e0a01aa82dc42d20b601aa82ec06b20ba0782838c147010d1c863fe87209f8b1b243638fc48fcf20043f386688e0f1c1c035506f8f421c5e3ff87169f8b1574837470d8e1a3f14162506f940a2f9a836d0610e051e8e3d187ef20d71cac0df4a058d8e28142a2c5450a6214cc29a8a028a8b41ac508854514a541ae2a3854b13f9281636486c720d629c42a8ca050aa2292a835c6c90d8e41a429cca4f0a72282a834c53b0a7e27ea833d0670a3e1484517506794de148c5134ff19fe21c323aac7f70ea941963fb87e98fd219a2831c7ef0f4541863ff870c86670c6c199505f815a0a0282ec72f0e051c1e38381030fb21c6a7fcc06b1ff21e9282dc7050fde1e32398c7ef0e6141662908a38a0af0554043505585b20b5c04350538592414632082ae891f0d1c3b68502890f121c338848ea09f0e841cd84848edb1db43bc87b4a09b1b141b487baa06f1aac81b479d8fee1e72825c7790ed9412616382aaa08f0b1c15747578eae1f3e3f187cea0131b141b49008a08b19243775043887214c427d50418d8a056c29b84fea07f05941aa503d82ca3e6281dc6a30c661b3a81cc60d0d06145a81bc11f0649406e06d80ba9f270fb404343578d963e441ab8f9305d60bb480d50359ff201aa7c8c6cb0c2a096412d8f908ebb1cac3f7875c8ec31edc3b050338c5a1b3a3eac7d50bf14066365868705d60bb480c8518a0631b2c289868706b10d56365825506f20d52811d0230f3940be339868709110d46365825506fe191c1a8867b0dc91eae40287aaa05b18e47d946d58d821b52815c6370da940a608f8e008f771a9c36946fb8df61eea7fdc06b1ff60cd2813c0f3025513b6365835489d313a404184eca04b11142238030897f047c1b881fd1b9112e625f867909711b4631c86c10d4e0dcc36850238fee2022810c6c10d4618cc36845af8b2a16ba3e8c5970b36083237fc6ff0fa217e23d9c6fb0f65407e3658356a03b20043d6501b880240661ff8030a02f1b3c7d6cfad0f5940563e68808a02716642cd8030a0231a942a886ce8f0f1f8c3c347cb8452088c766476590061f6a3a3c4330a4213ea3a1c62d0df31b0436846f784aa0aba20cc5950eca1da437b86f90e861f2c3ea82970b5e10642fc46fd8dfa1d1a3e6c7f70f990a4612182b70521403e30585fb04f91f4e3e985f8a01b17e43d887e30fa9402e16a827ca0130b8c1a15007848e0b8c1a5500582920492367c6c10d9d1d163f18744a0071d143f1880aa003082c322820e9fff03ac08b4ffd80a2082c3228fb886670ccc0358ffb8ebe3fe63ec87069fef0e6c1e44ff5808202640574315807e08ac0e581f086170c2c3398314853b0144116829d04153fce38b8ff18ffe1ca2078c4490a2503be07880ef0d113fbe17283509fdb19ec34384b69fd7128c25386889d570f7c1e98eaa9fd33fa473a82291d053fa611282271d1d3f9e1ef83e11d693f9601e814d010d3f8e0e581ee9fc30c2c11b85e49fbf0c3c34b83b29faf014c7eb4fdd8b320ec27edc22d045609f27ecc3e107b23aa2752cea51d5e0f447544ea587ae0f747524fd7873e0f1a7eac6cb04a2185a7e9c15507de3f3272bce571ce6085c7324e57843a088c72b4fd18432089c7394fcf844e088c72c4fcd80a208bc0434fcb844a0cc27e4c1711a793f1e28786169f8b1ffc3a44fc380a60fa40434fc18b2e1b1c35686889f7f05dc1894fbd870e0e3c73c472f8ffe1cba7dcc22b1f713eee1c2838d1e353ee602881cb041d3ede14e8fb480330144117820f0032021a7dac051045a08423bec7fd0ef906d61b580b703693ece36086a706ea1b5a7d8c7e90fee1d9a3b1c8050ec53ebe36082e30d4e0d2c7d186d09f5b1bdc40345e18bc214627accf59081631a27ccc6cb1f313e7e2c986950c423e7a7d5c2e506253ea608a81829f4f056c1a54fa5823e06ca7d1c8071f4320043b24f9f83be16927cec6cb06a13e6e1f685e69f3309441aa4f978d821b4c40386f70f5a0fe43118f950cc613ea7cac6c10c72090c36885f9100e1f4e40087d2900720144014f938a2e1a1c1ab4f918a2e178622784510061177e2ef80850bc1) (ReplayFast.packedGroup 6 0x1c243f851a981a603246614d4d806a00e401b8d4ca34f2f845c585a917e5469622f8102a34719ec34384ba8527091c14947fd87ca1ff28d0c7a91011467e0e481e0a33b09cc0f7519b96160bec5be47ed83fa1fb28ccc1450251465e0cf8cc8a32b088c81a51938862455a8c8c61f22d5463e388871a88230fe4208518d8d361b4a8c5c0f3024d462616f8320a30f090c89d5185823e0c824e8c41d13a1460e34b86888cbf1ed43d9904b101a197a8c0c3ef0bd145fe0ef86950b4545f61ba87baa2f70b7c83251798bee0d2a8bbcfa10fd545d61bb86d28cbf0dbc36a86d30be2197c1a5517386ee18e436a517186d6091c3f5516f849a0a028b6c24d055d45ae1d585a4a1570b948558feea2d3045488f516787fa18ec20d51658c8616fa37ec1fd206d17e637e85f8a2c742ac80f51618d621a228afc093006144463239110a2bb0de48a0515b8c6e3eca8acc5832291455e08f9155898e127a8a9c14302494546172901ea29f1a9c3d787b320ca20342f68fb28eaf1d5c18f514d85ca0d4a8a5c697022a122a8a4ca89228f107450c514584b613b28a1c36705c6056c1a585f72081450612a8feea27f047c6fe513d8f521af289dc0b70c760a4a89cc24d058e0a0289bc7710e32040289ac12b204e03d41a95133810a0204279513186361af2897c1c3010d44b630a8280a2570b8c1a25129829204a248fc37106ce247a893c22f0421449634b81150911448e1f283b0a2431104244511f8d2e0c3a88ec3891f39446e12c8f9ca23304540c4511785ca0c3a866d0cd0dc944561c486e4a2270514092511186fa1b92887c7170e01443603d84f2a21709447ce510985ca1a22883c7b3101a1b4a882c09d017d440e1288feea203096412d9024a1ff0de48605023a046127a87ec80309f617bc36747818756187c349843108ca1e5c3c887c50f02168424e85c1076e16da87dc25121f3059480f50f78886121287ac6450b6d43ce0e781ec86af05941ab50f18c4e185a877c39b078d1e7e0c5849e8cd31e7c33450ed8c861ab41f383ef0b6d43ae32186ad0b7e16dc11885e8a1d3110424250e78462082a872d01d09f5438e34685a0a1c31e6c3f850df8d820dbc17086d70fce201a86ec7b30cd1436e04d80b8a1b303ac09250d781e643560a38124a1a71a342e286baa1a3094480f50cf847a179a866c60b09d9432e15782b104a6083a7bdc74f0e05383e75a8e0f032a3dea864c09b017d431e381874f058543162e28fa78c3e3e9a861c807203a1d1a860c2551f3942fe09087210de942f604d901aa177026c05d50b9859a0b2c04347d78a3e0fe43eb50b78886144285ac51f214142ce2d090b188ca1e643e350af894a13c2850c3f909f5420611981f4a0f710cc821c3fd09f5401e16982d1010d400e07981249fbf1a3c26686b89f931c0c3a782c49f7b12e425b844d02493ebe2ac84490a213e9e1d585a0900b091c1a548018476179a3ffc0db01791ff61cd83ca8fef131c35c474787f21d1a20cc63b0831123e362848e8feb01047ef47ef809a42ba2f0c6c90bc11fb61b890028fd71b147d347e586d23eba3f1c59521411f86312907a8fb31b0484047d78d86410a148c63105211f561b290068f771b043dd47478d861d1a3e4c16d1f911f061c88fbc8b43164c2d04101806a04022d5c5950b55078e01b81e283cb00dc0f241e1806e07821d6c039075902a601980a88243011c0904105806a0412100c0490401080e024820283ff01240ff4107806a041a102c0490409040e01a8102877b012c1de43bb80960eea1dfc04b077d1b4e36086d28b5b16542d6479390021e4a3dec8010f811c2640287088f3720143e44781900a1e6a3bdc7d90ef51cce3ec87328e231f64388474d8fb21d32009c7ef00251ce63f787388e331fbc38c47798fde1e023acc7790eb11e7e3de879e8f331ef43cc47898f7a1e22393c7bd0e4d1f0e3f187d48f6f1f8c3f047a98fee1fd23a9c7f70ea51e563fb87948eef1fdc3e1443f8eee10fa3c7c7770f511e0e3bb87828ee71edc3b9474f8f6e1d3a39ac7b70e691bce3ff86f28de31ff437847378ffa1cda334c7ed0cd11c2e3f586688e131f9433445f98fae17e221fc78f087d01ae385806a8e071c2403547018e0601aa37ac70100d5004e37a80128de71bcc00947ad8756187c3498411014e0a0c0ec85a4868f153c1b7815b068a199c36083470bee197c2f886d7100e20043d68502a0571b0481543438d8a0d0a1a5c6c506950d16362834486931b141a446d78d821b5a27fc6c309fd140e361850289f71b0c27d44fd8d8613f2280c6c30a01168e2c985a28b4b164c2d2509f809a427a845c599211540160279004a037013480d50738b2e41ca829c24d20a53ff61158ffca00301448004fff807a3ffa7fbc0531fed409e0279026a02318dc80840f18d9203c27f7c6cb1fdd3f8e1158fe284170144105420d80a20832107c051041d084e02882128797014c1e543cd80a60f321e4c05307910f1e02983c68dcb1b1c372421180a208420f7c03f03dd145636485148a271b2428943598d960d6228cc6c90a31144636485108a2f1b2428b41d78b36075a1d1c599074502fe02680be8b7f165c2df4127809e049a095c04f025504a60278128817b013405e40b9809a02e205dc04d017502be01d80ae822f00f408b4125809e)) (q (ReplayFast.packedGroup 6 0x338a97dc2a71e354be68e08ce2a5ef14a42af52f587ce0f1a968d2d125e7161479252f18e5206fa977c0eb024d4b4626d858f25a239da976c2371f854bae1e38f1ea5a306440cb8dd925a238c2974c4430a25479e02591e6a5cf005c00f8086803b073c1774015802a007404352e5860e0c0c3444b07a0c22c1a971c13905ee3f2c8ffd1ff020d4b861ce83b0a5bf12941e352dd860607c296dc23d0bc9026609b91ca812f025c04c8616a5b312a496852d7806a06fc394872b0e2e1c140018102a5ab0fb41d9524b8456492a383c0350e0d4b4e01a813b07be1c1a968c14923154b3e22084c0854700ec06e808685370a6c1518616a59b039c17c8100a5970fb42f447038e061d84198506f820641bc26952c981e64012963c22106320cc2962c21703920792877c3e521dd4b0e01c83db20694b0624c8b28a57f15f456152bd8afa2f3295dcbf30ae62fea95cc09b20254ade2be8b3ca563183c95852b58afa2eb2959d29716d62e9417d8af89007200c36952b1850646ec14052af95e24ab609d8b5a9467172451952ab82ea05ec59552a985ee04e40804a3d8b2e4aa41d58a3ca553173c2e283ab14754a9e2cb897f130617244c0529187c20f645ef5075a52241d45be519f85f6467a952c6530bbd4a8e09f813716054a8630785970b364a7e7ed820ea517035c945529d807e00ec141475fa06a1adc3af8334a537032c94cc08d015146ee2cd91baa50f053c23c84f2931f165c35b92869317263c4c55297a52e2bec17a8af2a52f0bdc17c8b6ca52b2e0c17b8af4a52715f45de5291844608745b3505d8392417252cca590e01475638287010e1e2c1e38b91d494b31c5c0834a5789060ed252aca5514b2172452b4a15942a2c1a4f9c6770d0612dc5788b5916b649c44f98b60a51f0c14542528d8afa2fca56bc049008a2b5a945c093017148b6916864ca4d7192c9355289a5122e8c10c8b90a513089c10e8b7ea4db0f9c9364bef94be2d6c2b88b6094bf15f42ba8bee94bb15f45814a158b2e2c2c57b8af50c962c0420985a9142929562cb8a5514be173c52e49f3882612544f94a3d8b2e290451bca370b8628f2943c98b1306263e2e1898ea50b2604941c5c51311498e0619034950b166c9314a81950229fc2e78a84950317142e48a808ea31d8c3a852819752102c55c527f8b3e2d5a93ec04b008e2c7293dc0d11f9149e693b8b5d0aee2d6a93bc57d0af62faa93ac5f70a0149ce2cd823703e142ce30f83ab216549c65ab846116b549be2cc8475076549b62cb8599094a0f2a935c28b0581497e01e925ea4d32dac2cf8ba8a4cf083c1555265862a0aaa4fec55713f9498e11a81f08aa31b342a2855097cb2d445a482f915e12c965f28bef09322c92930c22d0419497e0768095202549760b1815f0061496e316869b0df13fe67fc84d2a4b317ec30182aea4af074c17751d38292474a92ac1490956494e1f384ee896b482c09244af895e12d434452518e2e0402927d20b02554936117820e9fff050c7ff524b839607b224ec4390939446e175911aa49316fc87385b682cf059c8a245a18d1a1682637cc6f1db6098c792524781b2436a80cc6872031178630a825904b6178289ed13d1011483690687f0a48b1ac485551838b2e1ac42209182a4871fc435e52418356331a286c145024d141634385050a1a3e441ac523f8ab61b9291ec147025148ee03d8124a03314642009018a0ff1a9483f506b8e0a41aa91cc5cf0d7148de40487a90d7148d6825880f0df103c62ac80f0a467033415f80a920c21d2290bd2170d7148c637c85f1068511663a987a920ca0bfc22c86bca45f1aec916c7a90fbd48ae35b8464a4531f0c38552278f8a1ec2912c7890f8d488e16f8708a4430fb41d8521f848a0d0a90ec1cb0415483e1ff83b09f4b0dd47d247dda41e202a3dec7bd0fb946ce8d98808a437173c2d19219a42e1aea2d0c5cf0b41485e3de87f2a42b200c37c521385d204241875211888614a4892520f8f6e1932906c8030d9d42ae36590aaa41703dc07a8688a41347dc37a520788c20394082520585d6096480f52038202480619891ff8ec21c728fec5a9040147ee01783b0a3f3051c117833aa3ef1cdc0ff8287017147d601980cf0de947ce0658033008e039438347a380d2019403087a309a547c61f785e48e4b1e0c39251ef8096011c704474f8c861b92160c7030e9e0b028f6c5e723d7020427848ef80f613c2474c66b0cf21222473c8e9099a132447348e991d2131447751e982a613c28f3c3d70e094796300861504f9478e19b8394a3c3088401b8047026640d28efc23d2301477609d80e5093204828edc46d08f61a228ecc2e90675475e173833aa36b035c8da471381f21a22184c0e5020503be0e781f080cf08dc01580ef061207c2031c06700c601a40f087350e3a1c4c8eac101001202a28e6c06700c6002c00691cca38b47140f051d38956049a8e8c5b10bc9473e38780a8a39b02a48c78102a397039c08151c989620f1a8e3c7170205471639a871ca38711ec1d951c18126035c05d51bf8cb619948dec6f91f460d0a8ddc23303e146e634b8115061e0c4c8dbc23503dd080e0e482030b4e17927c9c0411f2546d604980aea3671ea435d449d8d3e1324298849ca3633dac2ba8e92a35f1a5c812848aa35b1a8434f89aca357) (ReplayFast.packedGroup 6 0xfbc00f8149010e04dc2da8e769f2735845ca8b97239204bc09d81391bb23c847888f932415472662991c9018247460618ce3004a02ea8e4cc530b4e038c6b085b300ce00b438383cf23920f6c8d751c99ac2314c2d385b301c6019c38383cf005a3c841ec8f1d260e0eca1d3c3cf074e46be1d88f1c8b4f358401684530b4e3c847f0c46125aa3c722d3c45301663b0c6b0802d07de169c79184632621169e1f785a71bb203cc0a48e3109de0c1c2548e7703223c923fac7610669169e09783ef006a038c1838e7701961fd408082f91e2205542d347f5808e0fbc033802d0e3640d42d391611e3e0f4498845a7860e39dc279858126550c1e2c5815309e50a161f7925084f709ec3018284816735840598dd90b4e39dc1838145005a114c96a8f1d08c2118c7908f2307de162c27943079ac202cc6ec8fe10b66169c73b87f500ce038c18387071e3a460e067840918a6447e0bd8f229fc32e545cb813b02723c84788931d1f2712b499245b380563f82183c0b31bb2169c73b81450fea358403380e3003e2e545cb83071f263c7c060804b0e0d169e01685a70b653f8602580491e3e4cb477645a79fc21fd40598dd91ac2034c88f8f2102920fbc2d3511f81a604dc03380e3004a11843838045263d3f866b080b31bb203cc71881370fea019c071802d00fe01ec06085a71e421184383804b03223c7c8e48f248b4f35840598dd9026e1fd403380e30b4e114c968870709e2012c2558f1e8b4f02cc6ec8b95172e1fd407a8d61006a019c015925509de3c7c24884ad0952012c98e8f250dea07c47f084130efa169c1df47f5816637640168b95172e0f3c88f8f1f060e3c741ed85b19e4202d625583c681672e545cb80b51e3e0c1c78e83d9172e2e5405a8f1f060e3c741f4801f0166460c03d87f50b6239da8c1c0171f8645860a98e770feb0fa4016819725be3c92059c0b31e4116d603d85b1854608162058c5281672e5c5ca80b51e3e0c1c78e83e91ac204bc0238119006a019c01581f105e20ba490387150e361cdc81a80c10b623f8418785a70b6a19c477690a501fa081405992fc8b6300ac0f883e9005a2e545cb85e50b624b9422683c68e4b009400f8017005646ba183c3e9004a007c00b802b005a4b5481281f105d21a5c8e88688816b3584016911f060e3c8405a85b3a4423c7205ac12f006a00ac1cc85b30932011c03380250e2a1c6c3be90350776030405a931e860f447c3928d61025e011c01a806700562e545cb83ef0fea3c741cc91610dea1df40f8918305d20c1c7f085a7077a124499a51618232007c00b802b0182021c0aa81531e22429473b83190416031497d511f87aa0f4479087f51e391c9601581f105d2358488f8f210fea3c741cc83ef025e038c5ca8b9723060c1c7f085a70e4a124424d92f309d11c96090872507790c1e17483ef004a007c00b802b26320c1c2f290a922c1460e17483ef172e1a5c187918326491fd61f7802b005a4b540f882e923b21fd288fc12f01c600ac01691dd0e461c5c88f8f1d25aa114c0f882f10209447e8ee87230e2e04bc2d9d11f240d019e0158215260637649988f11044208a47618f270b660fa41f783ed1e3e3c8478e80671ac24c9c88fc2f103e1019e9988f1104523c9c1108ec304363bb410a802b172a2e5c03345b3a6623c441148f2704423b0c10d8eed042a00ac5ca8b97223e019e03385b3041d4cce0cf8ce2a23f447c999525182a60a8a88fc02d26623c441148f27223e4b5478e8d6104363bb49818dd900d2019407182f105d23f842d385b51e3e0e649938f21266a124492883bca66b13a42c484091e45447e998933305d2447a999c02b26623c441108ec3042a07c28e3c02b0415135626a91c70f4147661f68b9702aa4c9499791d92307460c2f25327893201a4032920708c21c5438f877d0f1e4c9c2695331a60637641c88e77032a0e1c78d532f82aa0cea996c5b5041d4c860129320a657065c79253298b6a0fa41e4532780d20e6420e83baa64b05541f7931926374b442785301804a06540d593011ced4c660aa83ef09dd4c0e10a93191e22051c981531981d6358498d80830292051479093191ced4c6e1148f27042a00ac10d8eed041e16d478f802d04423b0c5ca8b970b66482c18a869725aa3c741cc82f10b4e03ac6b0806900ca038c98d8f2108c2041438a877d077a4c8e2488128a63700b41108ec304523c9c5ca8b97042a00ac10d8eed041e16cc90583150d2e4b5478e83ef09de0854248931b1e224c0e981833aa63703ac6b0806900ca0854071802b043608841148eed1d863c9c10785b50b4e3c7c1cc8315077a0bc4928d2510efd4c0e0a3931b01ee2e545cb93031dda085c76192e50d6204a2981c0f31c620854015820b260639dc98a818f25f74bec6715303804a3eec97f80f3260638c298dc21500564c8c793821d26354c8e10a80250bca01fc1f68f1d0812102c7918c5302f639dc990d315263f02ec671531d81ee00ac97281f0a637083c7765319827600b498980e302061c5c39480610afa06fa98bcce3262b064c0c68dd901e638c2989c45308c24c461d98f1ca61f0e6c1f283b289d70fac275530d8d6e0e44788530b87a60eea984c5290886145a983c40d08163c8c23a8f1ca60b0e2c78d5303834a338a980cce325ff036405d52fda176))) (q (q (ReplayFast.packedGroup 6 0x8fc1178f1106161adc17c8982847f170400b823f050a004478f814b1bb212c479280f31c6206440d48fbb1ced0a1600884d51e3d079600880911e3d048e0a58dd9002e021401681231e4e0f8c2d84123805a052c6ec85b301d6358400b80e3046208dc11e8eed1d863c4417c80911e420a14082871b0e660e9c96240918296376400b8081010a4722008c14b1bb2005c0408085005a2e545cb801107aa0f447908f1d23864764256920a8023052c6ec80eb1ac216cc00b80911dda08ac761822f1e2203cc71892cd00fa0094091814b1bb203ac6b080670b661c6c38e87610e661c543be801701223bb41178f1104563b0c17c82311e4e0efc1dd801103ca171419a4091802e01f40128091263d030e12f81f28123005c03e80250246052c6ec804b0b6603ac6b0803500ce024400883bb0efa032437a4091809616cc0a58dd901d6358401a80f31c62005c0338091077e16a47938237047a3b0c78882f9018640d438d92cc818716cc0a58dd901d6358400b807d00ce038c01280c318a602bc080825f238902460a58dd901e638c4048804b0b6603ac6b08035002e0214071802d0efe1c5c37983991e3a0ecc22981028b67052c6ec80eb1ac203cc7188017010201f4042802502763c848ec84a91e4a02ec0d38ce289ab005c0168085078d03ee07d8712850b005c101c0850b65052e0a58e7726024c120edc2710c2d07161cc930a82a3104c985414b802e01f4990401f80720f6481a4017802e03b40758e311bb2007c0c58e7681670f9c043401f802e052c00f92e701da38c40758dd901b24cca00fc01701d6376403f80ed1c6200940cf931e802f054438f8145038a3c846b0820308c23c7400b804b008a3c7c67183e501b24b9a00bcd61038a3c84101802d002e01fc98940179ac2038c012815101e638c438f81c51e42080c2308f1d08be3c8c14280b31e4e0f8c03384d5006a40d438d810105e21c0483086f50e6e051400f80170056021c0bd83e518a63c7c04680a904be07b476182f903b63c447dd81a519c602e414391fd23f23bb2101c1510e3e051426a80b31e4e071479083e3050a358403380e3003e005c383804b008a3c7c67180d9010e0f941018f1c8e3f13540a880b31e4e071479083e3050a35840338e770afa1c7c78e846125ad1c7e0798e3107c6019c071871f0e0e012c0c88f1f1e4a12c4877471f8afa0f8c01a80670b660f9478f84d9809641aa26ac1c51e42358426c845f1e4613540bd872289ab39dc06280cb09a913660598f27038a3c841f182851ac2038c06980cf1cee314c0bd8f230aee040c38f878f261a1362391c0cf18a505460598f27038a3c841f182851ac2019c0718dd9008e054478e84610e0e169e06780c909ab4be462941519bb202cc79381c51e420a146b084d502a239dc1f18047006a019c06985a68b6700b498945a78afa41aa26ac02d0922126478f83e5078d081678886b709a905462d38f1f07ca376402380b31e4e071479083e3050a358403380e3005a16cc7888151040a4b9a2d9cf1f07ca0f8c071802d0d6e4c4c26a45a79bb2011c0598f27038a3c841f182851ac2019c07185a723ba1c8c39087170206117c791817b23ea314a2d3c5a718a637647f080b3076e00ac800820f0b6e19ec33c8f928b4f02cc7938dd9038a3c841428d61019e011c2d383e300ce038c012870708be3c8c2d9931e9fc33bb4852831d1f7516ce0cf816f1c61169e1f1806701c600b403f820581824c4c38341c5838a39dc1028f1f07ce00b41e384ab094a4cac6ec40b5805a02d2102c28501663c9c6b0803500ce071473b80d323ce1cac1028dd90316065c0ca8e311e4a3c6c0af81bf0ad21b8c2b14205838a39dc0698285037e05242ba8f25095204a20e2c28501663c9c6b0801f002e054c0e28dd9008e44bc1f58f1d23060f8403380e30e0e118c791817b040907160a9801f002e169c78f83e70956021c0e284f08b4f02cc79383e102a60a146b0806701c6007c00b802d0096080c78e83eb010e030438384530765080e1018204850b3584096812f02763764790828518a6169c2058f1c8b4f03d40168b95172e0fac2d391db0765169e25691d8850b358409d8f21026e39dc096801f05460fac78e82038812447a091c415263d02ce6b0801f024602cc09b813b1cee0a1479040b3824602cc7618d61003e005c2d38f2107de0a1473b8203010e035c98b4203803e0a1473b83ef00ce038c015814902aa376478882f902021c5438e87370ec24b1c78d820304160a9c98b42039dda429410145a79ac216cc091802d0b4e038c03392d301a639dc0bd8f2322c20fb47f05161824605ec79185b51fc3102478e4f9382da03f22dac02d0761169e2298fe0824735842d98c530b4e3e4c2da8f21027646bc0718067005a458409191d10e0e0f5497551af80ce038c1e780cf0e0d048e2488c530b4e038c6b08f930b6a3c8409d81030e2a1c8433986710cd6458497381231bb203f409084bd005642ec9968ce3214a4c540a88e76a2c3038c09d81030e3616cc033802d01824b0c8d745b58b66019c071801f002e00b41f791c31e3a16d46ec812f22c2021c06083d90e0d4586097806702a6458473b8f1f07a247ca8ecd31b09dd16d61f785b300ce038c00f80170292021c06085b50e0e0f4478f91c989564c6c92a45b5802e) (ReplayFast.packedGroup 6 0x29c42a68a10a71b18dc492521f8c82487a9c5c165229941ce0fb85c120e62a1a9c4c2e527014e1e6828dff03263a7a9c2c15b26254e0e3ed9248a7030dfc86052238d42488a8d5c6430b6d1fde34f91ab0fed4d76219935ca6ff1adc74c515588624552979c24d22da4bcc8e081cb04fd48ae7d383ab24554df68da817e895f014c85484af01f94dee3068688a6f31c8c34451858d56461214ac049008a0a529b3c3ab26cd4dde31d87c288af1ae422b85a0a6eb014402985bea63b18ac98e507b8a9a41ea22cc6a105be11629b9c16525894dc60ac92c48b5b18ac2e4869d0b594dbe293816501e14db60738100a6d7172434e86baa6d3056c993507d805a00bc83e536788ce104407f80a702fd489691284118a4210423fbc68f0fed4bf634792fca6b31a3c9ac5365875616823fbc69f0fed4d8e2048c60a6c3020c9afc0810bd11db63b693128a031d9c28085f320c94d769a99312a5bb16e496e85bea45b18642e7922d240d4d6e2e48a94a6b3165434e87e6849f0b9c12753578c861ab42dc535581da045a9a9c6c50f5e1ed4832904b0bea0d2a22cc68f08b14c4e2909312a58f3aec66981ad1b75093e12792c6a6a31d3c2ef534f83ee16e29a6c19b19c9455634f9154a69700b40b4534981f605a29a3c27b02e20c2a3dec3ab0f79318e2058c62a6231484988517b8d4245ea9a2c6b120e54d0e05b854d19e54d0606f80aea67f3a0470b81a31b554cf631187c2a67705c4182827aa673331c6d781ad1d2d4cde1ce8402a66b333c6db81ad1d6d1dfe999877f1bed4cce0cb819319f54cc68378e8d1b5a06b4662506fa0de37b40cd8c9aa65b386474681a31b594cae68e8d45035a3212993c4330a9a0ff428153258a9a1d1a991c19b19314c8679d81971bbd4c7e0fe92eaa63b1724326531b84aa13b22f0c5e12032407a718cf25032238c298ccaa7262f2a5c2e28a9ea62b173c55053118d260eac988931388664c4a3d6c7c50f0e1eb290dc61924354c4e1fc85008f7b18642e785a10f7a1932988d2270b494c3686a8125021e0c3a983c6310c994c160c480df21450ece1ce83b2a607149c07853019e56358c22f8f28a5fb1a7c26386bca5f7053c08b47db80a60f14018479b8f361f6a97cd0bb055140c60a481268a2b40c430a8514a5e70aac80d82b2a5df3fb480284c0a5d71a7431585c90b5a438435d47e78d8610cc3f352df8bc240641ac50e5a0fe10e42a390e5100d4b761f485e8a5af1f143db85a304c21932968d0c9017e027480f52cda47a04a40a1830e8a27149c228c44f24ba144c28a845125971004018444f889e0ffc28852c783d2075a962c2e521a14b0e3e284090b4104261ff840124ba00c40848182a5631a1c28845f987fa17e489d52a18c4a094413e526f8b9e49668d9925aa4ab08f42f447dd8c5a186492d85cf0fb91d5e0fe8757246b1714842522f8c820934164862505560c5413e521f849a189430b448f8a9e056c36a86d30be217bc32e848ea43b149c1ab52078d2a173c8f95203a45e19328fec37323e647e68d0925aa3eb0b841ad921e9467173c51951f386561a8435d51f1826e4b5a8b1c6cb22c516d622085b4a3db17f495051dd8272480a8abc6ab22ad453e360914ea0131a9c8044df387c637ca8edc13123e5476611e91f0a3a30fbc8f651bf8bda46fa8c9c6ab23250d0e1718342a14b190c85251cd828e0cea527c139149d472609c92cca33f085c8cf51c5826e040a8e1c54322f9434e34e90d28e4b08dc78e410d821a1c928d7c23525b946a60a192eea34b08dc965519d847a4cba2d0c6190b41460e2fe92b0a2c308cc8ce515b81aa46a2897c55722b51f8e35187e28fab1b143ea511f84564872884c3eb24dd1d3e356874e9ffb072c7fe4ff787ca3fda7f1c03f1fc540261b4923520110d0e1228369068542963569248a0df064c0cb8cf28e470ba43915057827641ba3b6c76d0691106e7d686d6852f02dc31d83770aae1b5c40587450f160a5c2fb841a9fe30fbc2794fe18472415a7ddc6450b753e961d88029015d3e4e11981ec9e3f08ec2f44f1d87da1792776c6b10b79078e0e481e29beb039c09d91a49be708a40a0870498a7189432a4b9781b6436a38fc71f07b237ca031d1cd00c5293e17c810693073fc40df471f8e3e0f4c6fa48efa1d6177a3a6c02307611cb63a6872c8fdf028c05086168eff066c64e475187360ec2391c2e700611c7e1cd83cf07611c4e01781ee85ff1d4417f45b591d2121c89184bc8b671b2c88445b1a1a23f542d3c16102ba404a2a4c0db0fdd135626a8a030a9a293a26ac5530a92282a158c07f11dd0aa6158860b05510efe12682c724b20a021ddc5150a2e11242b243a78c8e0df412a8393055d08162aa8204861316641d9428581b242ea11fc4490ab61442102d17d1f4a080e393880c83cb0b3c828414b87261952091c2470fc9024631e85b680cf04bc184401781a641aa008c0110296376400b8081264500462d9814b1bb203ac6b08035002e019c07180111e3e048c0f28f27046208dc11e8eed1d863c4402482f90122041438d85a72069024600b80111e3e0244790814b1bb203ac1018d6083cb079478e8017010a16d20f2c23f029637640f28f2101d6358423080111e3e048c2d9801701c608d4102423f829637640f28f2101d6358400b8ec30b3e)) (q (ReplayFast.packedGroup 6 0xab2806c6b10c8a16e23e9c07d00f60cea39cc63712550c1618281888bdb03b497d44558c7a16ea21ac6cd0eae1f4c21a836905c611548c98a7288ab1bb453b44358eae1b343e9843506d21bb42f68a6305c6464c52d443586d210d422a82e32326107c50944558ab2112437686a10d1e22ec45b8991065611641ad88ff0a4e4ee428980f11f5e28640ac86010c1218dc89785570fca20242fa82470f52437c4a886bd058e4bcc22a83871ea510d6823836924b6201c7d088090f521d5417191930c5a0bc42ac86c10d421a3c29381c701e205643f283450faa17d41258249048a0d8480690650ee21dbc2e485db086e10d439c8201064a011c45186f0a08f1bb429381c701e23ebc50c81590c6e1f94123824512a2042447f41238c72048a084c6010c2a4a7430482c723ca42740f481088bdb0dd42f6500d8d72130c2c84bcb856e461a135c74104d51f4e3e9837513e11f4e3ab89f10dda27ac92d880b0f8a4d944f24757868226d2330c0b722cd17ce19591888863090c15b826a88331ac49a7434188320d041bd8a8f0be60d043508363086117ce2f993aa88bb1a3c22e45f395060d0420c837906f619845378a8f02ca1a841a083630d1e1b043e9832b0be6407c33d893b24521d5c40487550f520c7c83991f28fa71f4c172897c8cc30d0420c837906f6198416e8a6f0fa7059480f8a8f0be70904350893b245218e43e988068a030b8c361815b279a14042f94a6b81ea04aa525c235201d25ce34783ab27a5106620c89338dd24eaa3dec60905591066499841905aa1894350834106c61a3c1c0824d04fa07649cf880b0f8a4644541441988321ba41a0837d151223d449d82b70c621ef4541493392662a249e28a8905c60d041b1925b08ae2a0a499c9cf13bd1066350834106c6278447a8419151d17b684d85550f3a4e9220cc4190bda1be45e5880a90ff173c96b4341868226d231ac647208d16562ca863520190d061a093aa8fcf107c50743418dd20d0227ec07b05b510c62a7939286832a3c218834110fe1a84347897d12762a0c16f92290b261f9a1a0c34121fe0b741aa8159086210cc27a868f08a6419c84a914f09f921fe218834105ca0d4c0ac84f50d420dd484a86d30fe3201c80e9327141d19a627984bc886321fc22984e906821a3c334909914e229ac52584310b26131c49989730656488c3f892fc9267292c8ae914d1266409c1b9913e8cd30d040b2835306aa0b74547845309d21a84360893b06e648a4404866914a148a61b9938c90ff0d0443f8a8f06821a1c3508a6f0d82059427683550482185491885190a5e1b3c9de8806a37f0b549504a6d82ca4e6c276487fa2361a848608f9d06a6182c12d816502ba29c443f8a6b12660dd431c86f910161f3c91a8a6d0d624e0a7d8c69b0d1e3ec2829c24d20a51d9e9e0925a88b30cac1b482e30d361b143b391bf08b1455e1b482e30a22145c297815922ae1b4a8c9c45724b510c621984311495426e2aa9192868326d41a0836713c11fde1ba899a86830d044f047eda446490a319c2430fd9106650786370df21fdc405434186821064377863313692f2e3fb859315051fde3628245267a283a319ca8f0d8a283c31b912f100e1fdc47a86331276091c9de47f7941e44bc40386370d8a09149de46698d1e2f2a20cc9b521361b1422986e91512186c20c8a870e9e14bc2ad8a5109d219a220cc6a10d8a16542e487f714a211249cb923f0ab624ec3048a0f048e07f420c93cb0fa9426e17189b48be749d41a54341936a0d0453789e10d421a3c7d88a8e868326d484d93d114de278437486a10d1e4edc54485f308661a84347845320ca1ebc29683f926ba186c3a38f5d068214bc914874f0c562a1a9eac2450fd517ce2ca8a870e9e14bc2f953d38b9e485c2d053d185c627829e7c6c5048a4cf61fa933c979710c42638bcb20c9431634790c4a2af3e8c1a54fb18a9e17ca2d6c1fd0b5917ce1b382e30d8a10cc0ad93cd0a0617dc2f98fb10fd519a617184c708621a84347836722ae2f2c33453cd86ce0b8c0ad93528b5717242d550338d3640ca7d6cfad20fd1fde34784310fed4f2e0ac85188f3f15543cf51bd86da18e412391bca7930adc32649cf883e273a9e3c6390a9e405a22bc5cf0b261a6c360868f101620243e287a908ae41929e2c41f14211d8e3b187be847f48fc304823ea787066c67b53c1900e3e848fa537787fa4dda9dfc637141d4ef654187d38b26283c30f83f50fa54e7e547939f0da54eee3058280a597113c9658510a773058c2008518a74718dc2ab86cea2db18941405053858e0a048e0916c8c670b543129053049a4e8a2d7c6330b5d4ede2299066a76b173c53f53b386d63c6a9d8c183031202540b453af82d205fa9d6c66f1fc60c329d5ca0f083e2a229d4c1cf0d114e9e8e082aca74b20243dd53a3a3820a024bdc61f272925964bd841f12c94e863578688a73f2a3c2ab8a0ea73b11242ad8518a737185428b5399807e00f418953978c8e48fe357923ea72b0c9c1d5868f0eee1e548b58fa703b21adc18580ff08d14e4e86186d2a72339e46ed819319c94e3e33d86e4a02f405c3a3465f82b6153c32f84fca71b18e437c49fd8aaa27f2918c639271911762e785a108ba1ae2821cfad20851d9e3b38809246146fe2fa91be8fcf1f9c403508da11a) (ReplayFast.packedGroup 6 0x47cc2e0875506d20b8c195831f03ee1af426485f5048e14a42219157080220243d491f30b821d541b482e30d420cac18f81f702121af426485f502460c84366833d070202fc0cf818b19920e4467745f586562514498920721a61e4a1a2c109083a259a1a1c109091e0d0c40487a902120bc4195836905c61a843aa831f03ee47cc2e086bd099217d4903834522ed17d652d900d068a2a549b58a96868708040848343092610ec24781090d42202c40487c50c3e109c2fa873b8a4610f22fac2c7049a290c3128641272d10ee35082e30d8a14a42219211022a1a5c24683eb07624b8422791570a5e17ac21d904c8927042421ac41d14250d0e163824d0212109c4c886250685080608482010cb21a345398535209a201c80e90b48403080408486a10f1e29cc2c9861f092617d449a880b086a1fa20fdc1fb206d124e0848739058e080408485690e7614b43c78a730b260da435082e30d8a202c40487c50eaa1ea4832849312ee04543d08321063e1aec869918703ee17048068a748f430c9c18581d9227e17042e285cf14ea29dc3228c528f2725449a2894c8e77080408486a10f1e29cc39d820102121ce430f859302120da435082e30d8a20243aa87a920ca124c4bb843b087a289a249c6a1065647cc190831f0d7a434c2e0849303ee29d48068a4c8f1f450c0844767930a42644844739a11e4132100c1090d421ce453982010e7717d449a880b213210d61fa8a0884031a841b4810914e6080453b862505aa2214441856920ce146c19e824d086a0d0a39cc51f021117d682692290b4b14d449a443b8d2e04542c9880b10121f143d49065085e449424684c3074a10ea21ec7a9254110ee2d286bd03b2420a21ac24d050209f405680ab03d607a481287a0868f14a497443458c4a0b54126834385021ce413e4201a4b620243d485772471042636683470c921bbc084815b0401092e1fe89f6849314ac7d4420182120da41a3925b100e3e8480e82e3069617dc10086590d1a140c2a58a1284030b8c1b4834724b6201c7d0834b048a092412585f50bd60d14091834302121a844048755064a1ea43629065087a10ec21c8435065647cc9b58321063e1af42ed85d9026a0804269878f0e7510d692d880b0f8a0d843b880130072228a1a1cfb102110c9602480470649042621a83470a56071c1b4925b10121ea43aa86a105c604240ac8183022a1d9c1959207064229cc078811f14b504261a1852b06d2496c40587c510121a8417186c502461f943b386970f2629cc08489448fcb0b8c1b4925b100e3e841a585f5024620243d487550d421b141958691240e47cc8bd936b06420c7c35e89450b822a5424981f7201a296a3b3c41f12cd0d0e29581c706d2496c40587c5101218b484a82450ece0d0c3f29223130942563d486a105c61b1447b92070f261a5c46b48d1a586202a21ac33d086a0d1c20f89f69173122424684e5076122d68bc85028f43045434b9125091a0fac04383b1038200b49d84739849a19048e0831505591bce08f88d0868f4b5c22983690d420b8c39c88b511722a2484a8a77038e14ac8c48809100e1d543d4901d1f4248c41fc83470a9e056c3f585030496092432c843d087610e400986f30ee21e841b0832b23e60c8435e83e30236134a8c4c369269d42662c9861f0fd142561b486a105c6149484c8809100e1d543d48fa1038e48c447f9095021226448bb8a968213071c2928443242204242c28510a2ef1a34350832b23e6434c18f83210b822a7c0fb811f201a298a84aca190a4a0da4366833d12a2048c0ac80f103060614531811102164a2c1c08127016e047c64f4739a3121bb48bb82d50c4a425449d8739049a202c13e87c503b22a0c3209394a12b42548c451778dda46241b482e311ea09148bb8738a12b056c091473989ea425482646f986d21ce437c5189a3121bb453785290d420da447a86252726202c3e282d508862a0c97e893b0c8209349cbc27d03b24e5689f85c10ca94bf62c9861f25f94e4e9df86f8a4871a2407d82eea3130da435082e304be1bb45378529141e18dc37c88071f42490c0e19188a71b1bb45175177a2ee201a9a7c6a121314b5e9a792d7145d4d3e7d8934ea6bb28fc91a892ea69f0cf421a8a2f067a10d496b52fd848e1fa4979c3f322ad4b5e3768a428f271ea43c9527585c64f52820c3f90a3e41021a1c68d06d2496c4038fa1101618b430e8342a28714d48268807203a3e848a147f3900e3e8480e851f22851fa63628639048e1f0a3c9c5930d1a1fa493a44598756187c34686a10656116435e87f90fe61f143c9916b05f611a2950c4cd272a1af243fc69123e50d0e43f8342a4eb168491c83a50986121291cc68d24714626294844311ea09148fa834b12fa056434b81150a2e061c7fa848ca0e70fac24650438c6e41cc82191891015490e12291f50696488c4be5231848a47d41a58991244705647d45043a0e6152c821519391ca47d44b351898cc64f3a8c3c11f1499453e1d2848ca27f1a3430f85a29f47093413e448f8a8641321a3c3471f46123a86fc52b0882136c892480fa096203c3b587b30872151c36b85ef0a05426e25d86b11fed0416887810492eb14d485a496f92de4d144ba48a3806e16944515099a4b61be431b8a18a0e718dc2a586d68e7318e439c5047849a)))) (q (q (q (ReplayFast.packedGroup 6 0xfce468903284971a5c122869b22ba24bc8ba880b0f9e10d41bb89ab26ba201c80e87b70f8a18e414b8a2f04964b1421b863d07e510de122869b086a1a5c3458a43212a1864326926f0b460ad419381d9268d092e34b915d125e23ac1bb824b144e1a5c438886f2439092e21a8593048a1a6c3108f950d2e092a1f9c6970cde4b1431281591faa0fcc27f8165144d0a5e14b8697083a27da14bc523086e1f948ae82450d36133421a82f10d163c8c3698809101a1e543d486fb21a63f7c35e85d50bae42640258049105e0a5c42e4f2386ee245a4ccc69b2066468491c44699efa066468a44378a46091434584cd0d3610d48be88090f523f7c40686fb0afe034c3ca86bd065e175c2ea880b0f8a0bc420e90d310ba1c0438b83ab245611a421b81008fcb09143f280e9083a274a3f2c7e50d2e26aa3f2c7e5101a1bec4048245086a1ea434d8fdf0bae175434584cd0d7a1e54178852321a6214484c47e5848a1a6c36993a306de26622fbc54322e517ae7918cf905163bea233c24726ed106e9a98502848b455c12286e915550fd621983ab0a42119a122c245086a286c30f86c10b2618dc1fa87c3101644ba122c697148a09042f885f70fca29e421985eb1202091412189ed12a645048a8836302b2271c2a785030d4e106a2f5d15721f2254c16486250d2e29143f28a790bd6090421a827d0502076405383ab244a1e8287cc24713da4b140ac8697148a1f9453c84330bee153c28187b3101a45ca3f2c7e513da19cc12090f88fcb17c42f58697148a455c21a866f0cda091c12289531202487c16489c70d4e0da48f281d90fca48543df512fa25e271a8b3c62d0da9455e5539147883e286a8a1c43326cd44fe1f4910d846e17a2870d11f03d64b72520c52f148143760b58394a1a700d401c8468a13315fc09e80d30e05423e1bd8fef0c161b92520c6730ce2059480f86150a3128e625484e8914f447c185443595321a5c51c88a7086a1d5a4f2c1330e05251606c80b88a9718dc2a586ce914f423c54c8697147219cc45390ff1481229e4538a730a9e2a6434d8697147219cc335894522ea202c403878b203a42644f289b914264c9c05b815922ce434480f9205076e23dc30592490c662a5284cca990d36229c539854f128a45d4403901d0d2e28e49b48a12914f2a6434b8a39114a229c90e8a4193ca0d044dc4a3b8682272a22ec80b10121f143d4845c946f1a6c8d99032946b28d452085c5147528ce5198a36a12b290c52285cf1471423e3758a9ca10717242e18a9888bb1a6c22e506d8e8e489c3d0506585aa45b282ec48502f2122a826c7ef2691410e8c78066a01b470486481849fdb026c0b44fe18dd2158a7d8c22920d53e9e22185250a213e8e10b905c952f0fac020804d01b63f8251fc2ed06b1041609d80e7020927fe36187d7087243724bdc15922a1253606792d29217045434b9116916b41b494d48a38f6e1da2436c44507611fce07287068fd70fe43e147e98d0a4eb23f2c69322d51e8634991908b5f1a8c2d747938d263e9a3c7c62122fd1dd61f790ce8edf073c8d7476780924822280c3370a011cee2e085c50b6e2a9239cc2c71f451be609b87068de3047c4ff45f58d5a46aa280c237061513e61ad890289eb074410944938b9217144c0448f8dda1d5a21dc62f143d0d0621d86e908761bac1a086a1024613344b99146887710ec376834101d2116620e8a1e887f01fc886443b887603a421ec41f143d10ee0748aa887f70d9448543f7a1c23f7a1b0c6c70d5e1a242608fed068b052425a43258dd61d5a100c3670a0107ee1648c5282133e8480e88b481d304240fd87390d8a0b8c40483450b261a84346906501d218841b488071f4209141a5880b040213e43e186370649080607482450d8a0d142c9880b03f60804504434586d203a40fd81090d4229cc28f904314250c960fd80e905c60da44038fa1048a1fac50440e981d204240fd87f311e507ee084848f10160b8c350836910121d5424986c50b261a3483281fb0f5203a408483250bd609141a288d708761cec47543458d1a1a8419591f3063e1af486985c103ee132447e934511e10c9640588071f42124c36282e31012164c350868d20ca0d143108325092618841b488071f421b1440485930d42202c074810904021a348c9873b13ed0d1636282e30b261a84346906501d2042430f832511d60d84266843d08b2235a192c68d01d20da4350852908760d1431b919283f703a436281fb11fe091419243618a4623aa1a2c6c5085e198c3c787c28687099491943258cc623fc50c82018c6e4cf20fdc427021103a608486a104021b24074868b0d1a1a3c34888a7130a229451c9211022a14a4221848d07d6483c8ab8517048e058c0af89452026487c091c427152d03a6350810904020d0c37c880b10121ea417183690eaa0c942fa8767068a13d412f86c50f2646f409183610ede1dd421a859320ca03a426686bd0a4625ea074c0e906d20b8c436909907ee0fec21f81fb0de11e4e4a2892f0a46187c21e47678d4214a4221878f0bea1be440587672422045434b843b091a25141f5824725c2455a3c7c5f725e517d635081090df220243d4875506d20b8c19591f3063e1af42e081f7099a13242fa81fd0f1e28fc51c8a23268a481c521478f8d42042437c88090f52) (ReplayFast.packedGroup 6 0xfde1fb8605071e183c93883870556165c4a7894725e717144aa4aa387ee1a1430783871f3a165c4f389e90b8a27ba4e0c597154626ec0fe8aa493770fdc2cb89bb138217144e452ef86ca4bba551c3f70c0a0e3c3079271070e0aac2cb894f128e171455152ef93d207f449143f78d0a183c1c38f9d0c0a0e3c93882ab07ee2e445e38ba317a60a244918919067e0c745a392eda1ae2ca24ebc9d714912a8e55189c903fa255296bd2d716b14b761f083df17e54b5e5a585a916c94b461ee83e317ad49c62cb859b249947e62cb85990791214e42988b303fa20ca8f9d27115e1461e8f98b649737461c5cd48498c1e1a148fc43fb87f6258a1fbc5970b3608f410786050c1e177c2f2884901060fbc19d838f0dda0e1c1558683229628c42cb8a9d154a272c555895707ee29223b1c78f0ec647d295cc3ef047708ec85952a18b3645ca93fc40d157d402e5a7826116a53c7630785fd201521262cb823d1e3916c6302860d0d0a17f44b188490b622362418c5990769169e41888330b4d4976594818b168d20965578b4f04c62d22411c8251046169a924c28103dd49161458b4aa4732c345688193165548c60558282a4570fbc8595229845a1f42913c07f00fa42ca912cb9d16ee098c5625223844208945b45217874a122a90ac5970b3212ac1e5520996ce167c5c3517788fa45da8fcc5a7203d47ce93f8b48a3a705dc0b590a6a37b4a4c5a951b396fa0bd45e351af8d0a123c30785fd0b3619bc1869213151a404c0558280931b165c4c651ad85f247728d5c6850cde0c3a8c9c0372323088483551798b3616648bc498d930e170c4c6433181a20cc28c7cbd508162b028c4c13f20d5461e57b8461173145fe0ef8b7ca2f72fec20b8aeea2f3497481c517787d60c228b9c23303dd45c65b2864b169d45ae5bb859f17b1456634185990cde0fac24483b4916b2d5c55f8b39019604dc45a5157a42602ac80950ab81e64ae276cc2f705f23b6281dc2df063d28c65188a8a932b26544c385c5131940561229399215528c63ab8a308b5f40ec80a85aea2a71d5c54543f387e61af27c5cd15082a3e2a8a2c6430d5a4dd28a0c03f25d902d61f380b523a544be02780530981441e33d92eea20703ac8a940b380a602ca334c1250cd1434e06c90c58fa60e52810c37506ee2452407d39d0c1248fa36bc147231517c605c90db22890d2e0c68d068213151c21c880f02120d2c40385f10dad1f8e81090150fc5430e12286c90c1a10049bc45198d924dec28c50b38b2e17923aec75d037d1e061268780a09308f419d4a8d846e07ba533c2eb04b20d624b9ccf71d22064c6f847818c8e412234bc095006114e688384fe898f0fcc54684c514cd123e122803f007a0c4221ac24505ca4e6492243258a8a14e2125c5bf227e16e2122c3250496091434b848f098e1a7c21a868b142e171490b90c48497091434b848f098e1a7c12584350cd6190c4b98a190dce1d5c291853d0f01333666681ab1b690c9612286970496107419240138e32004c02c81008c3317042e785f5262d123e122869721661d5c125848f0682268c1a0842111a1123e122869721661d5c125848f0dd243f44e1448f848a1a5c1258619091e44ba1fbc6a10b8a0fdc91a448fa186091434b90b30eae123c8698287049619cc33586e9211e0dec8ac855b25a20dc405b8a770a3a3412861c24b0dd2286230cc2450d421a5c85983f30eae434c12584350c32173c318842124721fe43db864d056e274c1bd910311c926fe34e86a1137d123e86986970496091421a91ad2186123c53186eb0c32173c318837b0eae3f7c88187f911e21edc9e450d3a1a6092c8a086e912a1430e86189aca283092c34b8245271244be37490f993860d044f550d38d2e092c12290d322ba43e4375875721fb10844d150f986821bac3ab842113a5434e3758757084224aa861c34113b51d2e10f82bf0e961cc43829099800a0782362c0491f45119e362854d02b60ff423387690f6242648b846978d2e42ce375824aa133199c28146978d2e28bc12586e9148610844fb448f8dd2092e34b824b091e29227d7c63d2491123e247824b141710f4554448f848a1a2c21a8a0b091e1e4c3e287f9099a148c7ef865d21653c8e1858a41839a09724d2c3411349282e12286970496292450584590ead28ee2938fae9417091421a85cf04961bb455449d7947627c239dc5c50b9e2aa4552863d0e7527362a08a0a91a31ba44e1424b91a20914125855708b923464688a410495200e34d88029343268407489cc91a3092c2a7824b0aae282242ec9dd01d226c2401d1f924711e564eb80e9134d11764e980e91345115e3d590fc886f270c07489ea87e713343ab4297a5864392125c2970496430c21b429787e60a5c21bc68b086a0914125843708ba0fcc22b869b20661b4c1bb915d12a1115e4f590330b9e115c51b880b1012199c3e2879524550a5e4058437048a0a5c1258757086a1f149b2880288bb091414b824b0eae10dc21a845d0a420fcc401c9eb116e22ec90e8a768fcb096c9a0818488bb11748194437848a03a414b824b0eae10d421b85cf0dda270a21bc24504960dbc34d84350f26200c3df4331827a06fc3ae833087e7091414b848f0497092c34b89d90d2e091407489aa84971a5c21a824504960fcc52182972719)) (q (ReplayFast.packedGroup 6 0x2f5e02782c3175204e407f898d16e20be48e481011672038c855807502492f2606a80d317320e4c5ab4b178e662c5c53dc0d5019229ec5cc8ae3170e2e961168b85853e1f4258bc9c105862ea409c80350c0a17f481a804b009201145ea8b8715c62c5c04283e707d21f445eb8bdf053e1adc5cc86550c962a9a58bc03513820b0c5d48139206a012c8fc8bd493830f3c1ef83d313822f5a567c5cf25052a8604680cd0151279e1618ba9130f0bdc5dc48b584ce2ee21c2c2a121b50e0e8e0818d15c50b0e161872f006a49c45c3804914f60e0c5cc8219130e2d5c09b8aa1050e0a2c571928b159e261c9388b8707062e6410c8049070a00d455f89e711692b3e1c18b9924e22e1c01a804905861cbc53d8219130e2d5c09b8aa105162b8c14390c895432c5c1c290c6930f0e0c5cc82c30e5e49c45c38a7b0e2e418407f86830cde2a8455f816d167205ec5ec848d207237d44c390669543029c4f39299167249fc0b78bd893cf166c12f8263236e2dc21c1c2c30e5e49c45c38a7b20c2279c5718383157e022c054825f25422a845b843838b3645845b89271170e0b0c397871717720bec8cf825f2682025459c80e7020204dc1c149e785861cbc9388b8714f62b3c4f34b8385f60402567c04d04720b0c830859b007e2a140f7916105e2097c55f8b07253204bc59c90ab1635279e161872f24e22e1c5b889e7157e2a865dc8267233d279e8da89e7177129ee2cd80d50192033c5cc8ae3157e45848da8bb916e2279e12f919e870b0f3c1c242c3a4e20b0a1c1c38d16ad0b0e5c382c3163604bc5508049006a0e0c03f80c10e020e162cb8ace87070b0c58d86050c1e0e3c1c18ae314f62f2415581a121b62ce21c1c1ab14f62f22161c2c317920e141c18b98870b0b0c5e489e701a20e124f3cb8704320b0c5e48b87009200d42cb8b830e020f3c4f392db17bd2e0e09b8385870a2d5a567d2db25210b0e5c38acf170e1d241c78b99043203541618b178b2e192432585df17bd2b3e144838f17312a8610c821d1732258c5ef4a7b94f60e14571819316ad29ee1c28b57031642ec59c49ef8092087438049e7879e4b441eb89c1a42a2f524c6c6850cde0c3c8dd49878b1e2f5a4b1c5972549253e1e7823b2521251e10d831b03fd22ce8d98bb290a7183c2fe9230904700f48e945c78b2e177c5538aa11202420c8bf448f8b8a170c55343f78b8e062c0c68ace81d703ac4e5885307ee0d8c30785fd06ce0dc4491848f10460b1c13e482381d60fdc42989cb06ce258c411832b13dd214e07583630c1e1a147ce448f8c0a183c2cb8fb923760aaa1fbc98d0b2e166c10980eb13960fdc18b83191626013c429848f129d214e4e5837101d50fde4e0860f01d60d8c7f785970b36263410983f713962e04977885311664a82429c98d0b2e183c07583631fde272c2cd821307ee2e049778947129e214c979898690a7165c4c6859b04260fdc5c08853235d27061fb86850cde0c324c6c0eb06c60fdc302860f0d0a165c337898d05563ee418649bb84c648ca4c6c0eb06c60fdc163898c904723844f383f70b3607cc4118962931b181430786850cde1fa418692a10555261e5d98317172122c62cb86ed0bbd211e95e8b5481d703ac4e548338b2e166c116820e8b8f2c3c0cf8ad28b6300f42cd8599013603b401845a7811a48ca194c5970b3608c410740eb8b6226ec2d38bb507ee1a143378329162e03ac881830e81d703ac4cb432981d60fdc5d286850b2e166c3378047063604cc5c1820f04260a9c7db8fb9042a08c456f8b95061a2f1c0638847130e26342e390c681d70fdc5d288330b2e166c19480eb1706083c10982a71f6e3ee40408adf172a2db495990d9162e067c599925f1576098c045923281d70fdc5d282f10b360c6c58b80eb024a02040a181f1252d03ae17883f7174a165c2cd859901d64a5c93981f1178e02142d483c9177520ce02780512239169e41985b10c0a183c2fe85970b4e460c4ab82c7116209f22d3c60f0d0a13e487f85a7203d13e64f884f9132d20ce4dd85b107ee1a14337830d1066123e2cd866f07ee1a141868b8503de021454692a114f6165c33783f70d0a0c347dc830f091e181430785991092484c4919013055a0aac04d91030792270454d818b07164b5a54dcb13165216a458e4a7b8cde0fdc342830d170a4a842cb8fb9061e123c302860f067a29ec076901301360ab41c090dc94f70fdc342866f061e440c1fb866f0d0a0c342cd8b8503de021454683f70b2e19bc342830d1f720c3c247811514920d0454d83f71382056c1a08a7b0b320ec48bc91f902f24b5c0c583ab16352e161fb860f0bfa22cc46c828093832cbc586831b16612366342848f0cde455a459c2c712ad20ce2cb8fb90c0a183c2cd8071009a20cc0f782c7055922c67dc93a69047077c5b545b19382165c2cd8287042622c40fe8b85071227c45c18b7f0c1e1a1480f85b111662acc132882291672e0c1fb8b810d0a166c33788b302e20c3c0f988d904c22d9a2d8c6850c1e407c1fb8b810bfa097c94e828111661a14307901f07ee19bc2d88171222d22ce0b89294916327042cb88b3116221244f4511d962e0c6c5c14aa38c1e1a1488e49c193760cf42cb859b050e084c0fe8381170926ee2cb8aa487ef49c41c389bb15460fdc1b289c11709) (ReplayFast.packedGroup 6 0x24c0c240a5801a165c0e4827f014a07841c88ff7116a208c0bb89e70bfa18142cb859b061207cc1c981c7131e22cc32a86ef0b8e4c5c30c935a8b8f171c54c49e78d0616648c189c1a24a0ed2184c6830d0a166c3379125061a0c2404281ee931f208c0bb88b50d06183c2fe859b07260a044c781ef03e602148928308931f0e4c337882302ee1a1418686050bfa19540588bf9081a2b2a4c4c22523b922d606c9177103702ec2a8c0930136061a0f0c1c9001a09fc30285fd0b3605ec0bc8fdd010a0e4c1c891ab0caa07c495980b117462b2c5d98bc716fa09940f08b0a8163165c9538acf0161029613f81c9014a00344f3855122122b9c5668aef0c0a1a142fe866f07260e4456f830f0caa2b7417b898e84ff261c00641c9801a02940e48ad283c3183c34285fd0cde076417c831104fe235a0e4c5992442072402680410ece2d740f09013081a024c55747678b32295a0f0c59902160ed20e4cb6507c22bc40f08aaf019e206c0e4813902762d4454b8b5a839322d45a48ba5169607240248b65044600dc02085990e021c5c3b38b2b1382472a3b3cba51696036c026809b21562c3c3b3831d070a2d5240dc1e1155e033c5788b6507c222d45a48223006e013402086050c1e17f48b88655104a09fc40d898921562c3c2cc89c10fe5262640d8aaf15e22cac94c870f03021c1488492ac83c32bc42cc81e102762a045ad41e1809a16642cd8041012600c40718af116ca22d45a48223131203545a78ba51696072456081010e361ccc0f0825f23692b061c78be493172d545a48ba516960724071809301ae2bc4587831d23ee2d4c38a8b829313262402685990b360104049803101c62bc45b283e1116a2d2411183b508a61c1a4c4c5990096448c5ac48b59316208c4c588b516a22d942cd917707962d6c35b898922c206124c5cb65116a2d442cc910916b61adc4c48a571319262630285fd22e2195455348b596ca0f842cd8599046a2a1494781ef05e22bc401a8abf16b604ec41188b522c20ed41d88b4f08a60f9495580d5044e2d640258104916b00d412f83e10c1e17f45578281019e2c1c4f78b85169502c62cb898b254d029600680a5116a071c0068ac10612165c7fb859925aa29ec04280b1001a279c30285fd0722052c2cb859b235607c495992a7091e262421089789583003405889e70d0616643378abf091205ec1d88085072603242cd85fd0c1e0a040f785971fee083c20a8ac095c70864132828b24652b060228ac117c22c045c48b73177600cc1ef813b05f6099c7d14abf8b322a061f583b094f710545f448b58b2e3fdc20a8b58814b00342cb80a5116a3fdc5ac4a1785ee041a45ac00d130e02c44f388b502f6208a45ac0b109362c04064804500821664560808b0762208c039808507d62f8409d816f214e2cec07183b508a6472c45a871b04be1c4405449e782f215424e0c45307691fce09787f2814b166400683b7014a0ec404289870b2e166c50b820f25ad261e2cc9220814b0294006438d97d6126459040a58c1a02c406480450082183c34285fd0b36166433789870aa244240b78179014a0ed41d88073010a0fb401880e3116a460c1c68280916b114c34285970b3607bc8dc89c1116a2dd4969820f20e922d645a8bbd178e088c96949c1955a2bec579826711c90e361c6830e930f05ec0bb8822916b0bec4b348238d06166433783b507620fac24445518b320ed41d8807322b2042c411449b8b2e3fda24bd0690aa11256592849b092a125c58e449b97c2126c58f4697828a462a1c1c04f01e61a5a161c3e72429003645a8bd9001a2bfc1618b3902e249fa161c2c316ae0e0c0ac82c3116a0612161c1c7058522d60068aff02f22d5c0b98b39058606442c18bda8587003457f9103116a0b0c2d886830cde2c6c4c389c117b2121483345b18cee1a0c027805309790b0e45a82c309522c6c4c38bd9001a2bfc2d88b5702ee49fa2d8c8b5058612a42d844f789ee2a2a45ac00d15fe46a458d898713ce40e40b588b493cf157c16145b18b622c6a4c3c00d130e2bfa4e0c00d15fe00f48bc898782f222d62d88b568e5f01348af45b1801a2bfc0c5819316720f2c57144f78b2e2a02161c60d05861cbc55f8bdb17b216c459c84f70d0614440068aff0b36419c08a88b503e62dc45dc826711e522d60068aff022a460c397cbdb05862f642d88b3909ee18343418511001a2bfc0bb8b570ade29ba2d8c00d15fe0f2c5718bdb02d6066c5ab43cb809a16c2161c00d15fe0b0c0bc8b5685872f6c161819116710b0e006817315fd003600682c3175203fc1128221173226345b8400d85862ea409c800d163603944f381010e360f2c3998a7a8797039402382c3175204e401a85970b321c5438d8721206a0f3c94883d317aa0f2c248812106360ca45c3400d85862ea409c8035009e270458b871b1792261c57180450e021cbc5eb8b7105f247240808b3901c600340f08697116a2afa34bc59b0b3200ec34b4bd797922704161898715c603fc342866f061e0b0c07f898d173201145d48139006a166c18a927303e62e1c5ef825f24d5261e58b871b009e0b0c5d4813917ae2dc401f90ab1672039c4c3810097af2c5c38d8bd717322f244e0804f05862ea409c803505f247240808b3900060034855870100761cbc55f826303c1))) (q (q (ReplayFast.packedGroup 6 0x1bac4494a81834e067c6dc4a7b99a2068c6494a5f9cb60bec7424a578d0e1232527c03d008228a633586790919279e343848a938338748cb8db0931f398475c498b827a35ca4c3c84f0682215239ec84f10860cac45f46ff8b261bfc39e8268916b0eac7cf48578a9e155c42b48b3a3de22cc45a840b184d22d645a80452516329a45acdf70092374c0228ca7053e378445a8045194e097c13291b5184d22d60228ca70092374c14f8de1050e000402d92332382309a459ce070ea30f943a8405580aa001c00280030002015c17d8013239d1e0e019804524c50afe14582be803f032400f449b85f23602231cb9d018e2ba202fc49b01a6003402f817702fa10245ae405f8936034c231816d00be2d3c06391c115a5017e069805f1165118e24d80d30d061a1407e872f116a1a0c34280fd09360324341817b001a0e94337848d0e5e166c566846322c21e0a231c00d0e5e05ec574846315be1a143378fbf15aa0bec4b648b587ee2caa459c0c915a5017e2cd849b22c2034c02f806101821a0c342872f01fa05b486d82a11315224606a8b4e8ffb03243c1c0d515b51cbe01d859b0b321cba24dc0cf09351d9e00683a50b3e4824934831b162113661f383c88937035455a80d307262aba0e4c215044e088c1da400f81a206fa006c00d157e003a061c197165101960328066814b0f4c81a4099820e019638b92f0801f00344c38099001e01945f9821d24e22e2a032c00f01320724032406b8b364a248b0907480cb003c035821d01860264052857d00c90ed630785fd0b3649245b4406580ca018410a859b24e22bd45599075150a07bc178825f093501ae061800f00ca018410a8099014a166c9468b0b00d62a140f782f104be0ed4565849b960e4bc21c2c0db07090ed604c800f039301ac2cd916124e24a22061c00f01324a3c035d27120e9003e00681c90b32295c3b380c317c2003c05280d317e64a8c581803523ce1362007c767001a072496e80a50b2e297c4488ac3001e1ff498784b108a6120c58f91db14b9003e04c83271122126c3b38ac325ba0e0c5f080a5001a07240698599076a0ec4229848301064a8c52e806b23b620c43c18707163e4adc007918b092210749854891814a00340e480d301324b742cc8a57254629741da83b108a60f941c1883102ea4ada3b3c0a50afa1d9a411c4bd0abd1d9e0e4800d25ba030c3b38599076a0264052852b11220e0c8c4476781a6029226cc72b037e029224dc035006e00cc4118aac870749c41c640c38936003204cc00d03924b74052859913ce1364061876717e62b2c94680d314ae2c2c1da83b1006a114c1f28be900963fe4380827f0e2e0e0c04c8b468ecf00340e484d9018602944f392dd0b321d9c229848311662eb455c8af90afa034c01a83b107ca2eac0258ff90e02126438b8b1501320e0c59848b3839200343b3848308a6136406180a513ce4b7429588b3116a2c0c56180d302ea1c1c0738b3c916b1adc2be8a8a916700342cc81c907620f94052804b17c215f4459483181ce1c1a3b3c8310019136630785fd0b2e166c10a84d90452088c10e8b6b17024a7c0f744d9842a165c2cd8bb30436083c5c840c38ece029406589e7001a072496e80c309b2114c24191f11615136605280cb0066003498784d917d1030e00680c30ece0294065803313ce4b7424d84d91755030e3b3800d0392166406188b314ae2c0a459c6b711660032061c767014a279c00681c925ba126c06186b7116720c42958a8a8187030c5f04767814a279c00692dd0b2e297c946876714ba22cc5d6822901862f843fe930f0962114c8ed8b1e818708a405280cb006600342cd804b23ce1c0438787171062114c8e28107149e00241788b75018602a2459c57d01491d9e00687670391214e113821f044a2df49478bb290472ac49478ab8839300342cc922103911cb610b8b7e879706fc39682be83c304fc0988b1e83930294006927725ba27044c781c901a6214c0f08ae715aa22cc41141e1814a00344e0898f07961a0c2cc81e1027e2dd47ee83e5076a2f8489284151426259c0ef88e483c3214c052800d1382263c06981e125ba28a445a8223044e0e3c5b448b5801a27044c788b5008a029493b906a916b00dc45a8a8102e22cb2429c0a5039207845778a29168e064c9764823827e00dc54b43cb808216641da83b1104601cc085885320250e36025804917110c261c68be2839300342cc83b5009a02940dc800d00821a0c337848902160f2c0e4901283c300344e0898f03c20c224e0c0851fb9263e341859b0b3227040f84309814a034c4f392dd24ee00341848aef15ba2b54114803720d622ce025849b15c90c264c780a513ce28a41848a7b11662cb417a8b3291674b7405289e701a6263c93b8a2914f60c24022817111662a047d84a7b975e2cc40b8840d1571279e09f8969827a2eb2184c045131e029406992dd24ee003430785fd0b3228a44f3817105060c241d883e5150225a44b38a7b152f088c835496992d22dca540c03700662ac2514c18d01491f4610a87d120e9279e0c991031619263e411800c92d310544b348b5806a00dc57941e1801a3f740f091588c3328ac2e28a288b8f2a2c3ab896883c300342cc81e1076909fe5f992c117d107861e580a5037201342cc859b001a010408580310393) (ReplayFast.packedGroup 6 0x13242bf8a090f3e1f622f7d0a114dd127e8088a0f2022146c504869b0a761b3c2f786d30992115c27d87b90f5e15fc3ce8195093d152e34d8a4d14a225d43d9880d0a962802483d07309110fee48583871fdd004e1fd836906e6241a002c0e72359000e00380050006000400991ce97130394954429787f218b483f829710152cb60b28b2c8f7701440e5845089d7053c23e84ea8c6f203429a86d5101a14d431b87ba970f40ac3ddc7bb13452e1604b80ae970714ac33c912496e70adc98347eb8d861faa218c61d08612dc62aa811f20462d5a5acc0df05b52d5e2aa8fb2969727fc85d4b3b8a520d5a218c033006e10c2424c21906360bdc8ee401b8036212259cc01b22f12cc600d90c28167006c0594b2d80364b7a594c01b2705178600d85e0964b006c96544af803612ba289c01b0a251f6e00d87da963b006c98244518036114258dc01b24391c8e00d872286af006c1ab45058036141258bc01b22012c4600d9018961b006c8b14b07803642a2581c01b21712bfe00d90a295f7006c8564af58036429a577c01b200d2b7600d8f9095b7006c82a4ad580364092567c01b20252b3600d8fcc9587006c7e94ac180363f0a018c01b0061021e00d808695732ae4206840b1e612ae662c840918ad2ade2058c24955b09947e440a38146100a550c683229e003254bc01b109216ca527c6c7274128f634186790cfe19c49274a378c8e190c10649ff81b6434a009c0350025029602580a48dfb0dc437e469f81961a7a4e7c2e520290426352810893331a1c88346c5806e1b12192c56906491e563ab879487af012c1eb401f808a007a1fac69307e9261e30f931090e31a344384859825e21624c1c0e7255125ae172830c80ab099c02a478186fa1e0231ac37d0c69230e12291168b6709142d948bf848a484a189c24506250c3e122830e9167011c45945f98d8617e245bc24526191e7e352879e914b1a448fe488f848a4b32446c2451f7d221e346921a91031a6c92c48718d3649ba430ca3d001918d6126863490b3039408040a581a6029242bc01b02ca141496f484b831a32922d0d033210e1682032c8c700ca107442f42bf84323dec15f4659987e102c75344558a4621c2032c65910b201942b2915310ce11544454829827e04f435e44558aae008c03983b11052130c545868d1332223c22a869b246e4e8a22ac05300a217042e28455111920a62248053009e43dc33584bc904f103461140658aae22940328829110d01962ab8053009a013c4258ca701a6062c0988cbb104e114c2068c0902e201946c44827a2a6219a32cc56310c2215c413888110b20ff44148887116e40ac40488070f52407432c884b80a6013c0c984151c111966440805300a201340278ce1194e062c28186590cba10e443984b909862a2c898884a916f0134027889783320654653482980a60144026839307163dd415483771051209e42b805300a2013442f88a50af6221c1c9838b05523dd41ba8377104d221e029804d19a2105475648618ac6225c44388610a66147c452c053009a3e2a449c0f32476436a188c2450621220e25491288967051c09281290966482a43ec00d08162af239ec26515410f5e1eb873c90df167c230896a90b70f6401c80d3027a1c0242ac07f00fa179a427cf73082a3412421cd83191206b4692482d87b20f847c0481f851a0a2c78047e199d2337c1448d04861b0914186473f826204f464d473d806e465237fc24505d20c4a34fc9832535188621389ce8bef0954155449b870e442a203c01b009e41c2134cc871aaa0a3c6b1407999da3cbc1478ef280ef02dc1b58d088037216c00d841f116d01d60cc81ab1b55006e374801b118500fe34f89fe807b126c556403b85ee354a00dc01b116e107c42d401b8036207c42187e10076077c452403b8036207c03a803f00ee0cec39e8eca8037006c3f0803d007e098413288bf0076210c1228fab00f100ee178887c803700f401f801b108609147d5884f10aa03a445f401b80361f8412183770076071c44984070bed00ee00d87e104d20d6c42a8377048618e401e803b02fe0594441854f0daa101e40587452276216a134c8a5103e210c00d87e1048618e4360862103be09a437f873f0eee3e7c01d803f080e311a40fc01b0fc2090c31c886f109e402442a47e1807600fc3f0881e8037006c416449b85ea126a456c2451f5521be12290788fe7149c0c447ed9a8a15f46c6445b8c5a1932020c0470fe5006e00d886f117e1a3c54b869b0d8201d401e803b008201dc427898722ba210c19d873d115a31846098ab708b611843f648ad803621bc45f898722ba1cf403b80750676210c456840b007a01046b882fb1e7d22b645f801b10de01d401f804100ee261c8ae833b0e7a21f42058ece80372a5c45f801b00f121f603a803b007e01dc19d873d1889006e00d867321fd149615790010551006e45f88ad10861a4445f88ad157214944418ac310fa2a5c2a3801b0e7a28dc37688b6915b2a5c8ae807990aa03a4427401b8b822ae456188bf003601e44528ac10b8a190445683c7149e16da561c03d0082110426d848a958322942e788b68a4b00f402084430a4a123255fc047217d2ae6449841d10b52ab66bc82fb1e892a5e54b88c2953309947634a4f8a56293a54bca970dd222dc210885a952f)) (q (ReplayFast.packedGroup 6 0x15f45f884ab164e03945e292a90e2a1c840ca819302422f44576831b07020a9c5c74005800a0a8c5b145dd87ce12ac29fc14909e1052e0a582a38a8635c20a5c2a30296001436486c70ad22d8c5f3857b00960f4c5fb853f071e2ec409e860717fa08a42ee46078ca61bba29fcbe707a6012c363867f0cea184c30385ff174220c45d881550dde13cc94384f10caa2c24897823d026e021c29f8219043e2e3c5bd905f1fc520c65f383d300961b24112813d0bbb14b429fc0d308a611e423a8b0917ba20c42058b4502ea2b22151c14b0c0e1b1c2ff856907de0a8c58c436d87020e52151c14b000a15a41b684dd054615d436485690ada14b45af436d8ad200140a5838f07de0fac7e28a0516c62f745fe857b00722fdc5d8813d0452029438d838f176213a42298479178a285c584414b800a19fc33a8569096e28145b1857d17e10016002839307160e441b68bf1178a15dc5fb816f02f605e46c44005800a15a48f486c70c0e17fc1f7814b0ddd0db600283258d921b1c19242a385461b248338bf685471b242964005800a0e2c5e28bc1176e05bc0d48b34800b00141b680f31af60492002c6c70ad21bbc3408b410ad219fc33a912f1af60e4c2ee8391061e0e2c36386130c0e17fc3658655140e03741518215046e09f427c853f17622d145848bd116f635cc002453f8d921b2c29a853f1341281e340830f0d8e184c2ff86cb050213e42a18d88934326845034d8995922e845d88b4516122f4413282f70272305a5a0d10306d92c8e11580868bbb1b1c30385ff0bba2c6632a86ee8bbb19fc33a83ef07d212da1b6c3930bba15a458c817b0cfe19d425d84c11af61b1c1c5839106d917766c48b190cfe19d425d84c11af61b1c30385ff0cda15a41c88393038602cc591848d0dde3fdc2ee865496471a0418786c90ad236340b6906716462fdc0d18b409b1b1b2436386130bfe1b2c2b4828120ce13e42a18bf69b132c6433f8675097613046bd86c70ad205dc1c5839107260db60e186ef0c2617fc14083e70d8e1a0430386cb0ad219542799141124e45a415584f90a862f444e8836c96332c645e0cbc50ada2f0258cc16f178a2c640d18b349af719fc33a814502a612ea6b9c319062e2c9c5c78145124d35c636486c7139b14dc4e64cdf88f214b265cc273268131be02580491cd531966328c6f044e086477c4c6f98ca3bac10e8f1898cb086c11482251de5316e10e82291cd13166739821b1d1d30de619821b186d313617b82fb1d99312e610840b1bf5311e17b835c988b08b410582c71fc530be09e9192984708b41054c17a6da0cfc38e877306b9304e60b82f718c92f860928147028a0e525b8c6a516e12f7e176899897b73a7468181931bf92f6635884bc97af0cac0fe8a0097ab0cbc19081350d792f266ce8e1d032632ca5decbbd034a063c0d08c92977b27040c6818b193d293653d8a4d031606446534a7b977a293453d4bbd995636540d68e20977706b47384bb9826204bc69c4bada08602a25d5c1390e0d2ea60b0825b09da0e2c0c24b99839a07b25c5c6730d0e1212598c13b027e050469d4a99813602841574a81806a4752389c71324411436905850c94e3270c1958aa6949b063454044fd810213f23daccaf1c2e064c6cb42ef804e0bba1b6c36d0f6923b60e9820e91b7236c08f88ec947b046470f818b032632e2501c139027a34724efce45081630ba471c42711c51ed63da88e08f73075412e82ef804a0bba2bfc7b90afd249e0288231010d073e0e781f28c5f18c4317862b124d27466378939927209841338c5a92732a6462649259272107c492475d8eba0cd2471c41f11c523261b788c8933f099c4cdc59f11ed247603f808505b5241631089d113bd232646489b6864b150c19248c986ce278a437c2fb10dd1ebe1ba837712091e7e49188c886db1e7c3d74369807200dc0198c4a86cb0da44f189b706ca24f21b4c369123a0dcc4cd436986da0da4489492386e20dac1bb899e921b248c1ba890c919323241b383751245232648288c906b62432500c6a7063d27f6302836092eb039c0728d9c919f150429e8a028a8b150c4fe44978a8a125a465ce871cbe0be469f48c7805a00bc17747d99b4a064c65d4497892e0c9453847b586ee232a3d7c8df06ca233a3cfc36d06d2232239dc25923711bee76b8f3d05f235ea367c2e703dd1afe05f80bd004e01f4105468f844a41aa2a5c3ff166114ee34484850a630e94006449f983e064c60143f38d1e0fca24eca8b084e2a9a239cd7f05f23b6a217c32b0d421af217ec43320da15c41d590b10f4108062a5853b093e11cc33c86870a5614a453e8a8f0fae1ebc3ce87a90402265c555830f093a132419383b70d9e1afa100c49f0a76152c2958a8f0a5229f43eb86fb13e21ed4825844108e6146c4e58a8f14fa14c42178561147a08041b3815b023e44ac17e8d288df7152c24f844108e61a1c29585290df6231c53e89cb162e14c42b08a3d1f3a047c6948df707f60e1c4cb82f71bd91bee24f852b151d1b3e39d8a9c8bdf14dc85a454b8882127c534453b893e110453486ab1396127e294852b085e127c545853b0f6625d453c453b8882203453290111435127e294852b085e11042a5853b0a36127c4048807101a1e7480e86fb0bde1074367453b8a76151c53746cf8bde) (q (ReplayFast.packedGroup 6 0x3e22007c05307ca021a005cb19022a003c0bf864b02421264007824900160454178845301aa351c7118dbb025e060c74c84751fb20e1c0208ea30576305a090c499001e002c1248155022a1924090852b0dde0cdc1c3864b0c26013406b91b5010e43b49458781096b23b47dc831289330924090852b08d6002c32482b5070e1bbc1228be105d244a444184ad149e18143724303867e2412090cfa9001f092400581150c92003c9648121031214ac23a86ef1fb20c0a090c64b001e092408a82f108a6048423a89a11832102c6c34121a232003e124800b001e192c08a817502aa114c6a38eb9259236ec09780e500ce1c5439084b50cea13c42488121093206ac18e8cd31ce6035c566467587d6102475444b58b0a3aec0d78499870e3a8a007c64b001d0a8e1228aa102aa01440e58ad5120e4b9427886b11f71003e0ba800b05e2114c86b82a3070e003c2bd8e13032a3dfa151c00b022a0e1c33a4249854604540bf86490016092437784b50546045424c8fe70607192c12282f108a603546a38b0902962c9c026809b1fa20c0c7dc81cb15aa3f0224cc2f108a6192c24c89a1884e003a24cc0d11a56363c60c89a1008e15f41ef803320d61e8c24884990816362c8778d86896b002c15183d5822a435c0bf42a38c960f54124800b022a091422986490dde1b1c1518147247a1104357914b074a003425a42a381aa0bc45a28b631d323f9c7118dbb140a052c10f8fd10576399460b911f05463a8a5b1c38716c6003a5a2cd471a66062c69543d5822a05d404a9125088a111c564864b01aa44942208115090e43bc00582f108a61b5c5a283d496f715ec2be8f8e968b0e1c5a28b638afa383a124c64b0a5604540c480d50a5644942238445022a121c86f856900160bc42298249012a2b2487786d707aa2d161c3800f0ce92b260288ac88ceb351c33a8d2a968301146504b3584c6266a593cc43019a39946dd8c43043e098c031804096330e440054b099b763a646698c43018e09940458bac940f2bb45038d1295db066c0c98e1495931c8c01881cb06252a5e0cd81931a51285e0c98c26940f15cc68c4a05827604bc6da49a1826204fc69349478326066469247f582d2446c56a8a9687ab3f4475a8eaf07aa052a3bdc75f1a121d860ca8ca88ebf064c0cc8e028eb7093c0558ad48c272ef45e481991979002e325800a801f04dc0838ff3001d026609b8098875b307461d83dd0081001e29582f10272114c083871d0ec20cd42ec86b70b9e1c6c3bd8717006a045418588bf0c92184c81a89ef000e0eb43ad84ab03fe373c23a8dca8eb717fc88f8da9200a39b233fc3e30ebd184e08380410e3a17643fa4331832a3222192c8bf22d219ec08a824906161bbc1ca85ff0dc61b8488f85b90eb50afe830800101510a8e153819f19a5002e005890b022a0bc422988bf05463a3c6bc80d1026e041c38b8729037e0afc6f781970316064c7ab8e3f19ea026c0b4857b0a123d5215fd0050afa3d42151c8bf22d2002c485811505e2114c1128613057e0a8c1988325063639cc0c58e2c866319fc6a342a3844a04541788453054614a40ba8331064a019c18d871b1ce63bfc628871101a20994054808902d10cc60998047044a35746a3833118320c6c068803308561c0a151c133044a045417884530546251c01a832500ce0c6c38d8e73014a3c2a4a3cd471b2615ec198c2251aba351c18d8330857f184c0058649057e251a42dc71710b5251e08a824902fe45a445f82b5072a17fc37793570dc64a2c3ad8ca91b4e06346dd475b8d0e4014095914b1fee266215fc00b056a192415f875a90630284156475b822a0624294852b22d21a1c45f890b072a1bbc37181690052026c39b8dbb1c2a066c6544737a59204948a5808307610afe17882250016184c15f813908a6041c38d803522d21a1c0ba912505464b246dd80a51c151bce371845127610a8e02982a2857f45a434388bf121604546ae8d2b1a8e360402480d1027a401489292111b1e05d40b48c19013600cc13283df057e323a33fc18b1a6519d60ca8d848c27002c8b48051022a0c2c7fe867b1f7216dc1518613223d0a8e08a81890546060a309c2b50c9214ac2ff4607896204aa2ffc39506fa1bba151c687022a09140ba8095091a0e6c391400b83fe002a115c115048a05ec4839251224907fe0288115038607048b4830b1f7219ec3438ffd045616dc04380b307ca452a005c2a3056a319408a84530bfe35e477c8f4500160e2c7a5400b80ce1c5439b831d051207fc0d0800b1c7e05b46338265019a2eb22ffc2a3056a319417884530bfe0c9418c831b07163c122ffc11505460ad463282f11aba36042ff838b1b0917fe099831b1f961d6c39b8289128e002c0d08d3302da0d0c60c42a3822a0a8c69584ab828a0e1645f8124864b04e490081068547114c0e088bf024a37546f78df907164b8c18b8e028297351c0208dba800b00142ba814b000a1b242b48b090afa15ec5f88cdf17ed052e002814b0ad20a8c2ba857d17e217741c38b27032a2f42151c005054615d45d842a385460c9415180050afa15ec5f88bf701fe1a04187838522522c9a1c2cbc505ee04dc30985ff171206540c9818b0e3a2f445768b450ec20e140ba8ba105022b2413286f31f950a8e002813702961b1c36584910aea) (ReplayFast.packedGroup 6 0x2c32489050e2a2c241b58d63000e3c4a584ce391e4e0cfc79747838c920454185878315330fbc886478388a60bc408a800b0c92008c00189a117ba22fc802849f061611d429585510bfe1d6c88f8bf7025e0264632871b08561e0c5db49a1921614ac0bd8175072a0db419285ff04560e02001c38f00052536213891996322a2a42cc0270e0700ac0b445cd84361c0a001d16905ce045418588bf1216008c294839322c205fc7f6811517fa0c2c8b482e700060b4c0f740038726192408a8bfd061645a4173916102fe082c8c080028417013c0a4918b09ba021a001c3930c920bc408a802317fa0c2c8b4867b05ce0e248b0817f117e242c23a85290a56114c4a685cd09ba1bbc4d0839317820e24324812f0416216448c800305b504be09c8137025e36b24a6c3930c920bc408a802317fa0c2c8b4867b05ce0e248b0817f117e242c23a85290a56114c26f86ef129a26861988200929b04b41c98bc1071219241058859123213f4001c25f000524660b480a10c8e3114159420b8416174e0c981991895082e02281070e2e00d47ec87010ba6082c45ccc5b18b1174e2af91108b9b00540b4449f893e30d2115c5e30dc61ed2004c5db0ba617345494003826e041c38d87110456000c054840b0012022c2128d0b0e0e08a4678486d8436399a3adcc11081635923a6c03507c201044f78dc68de7014404345519cf6102c61a42a3884e0262115c22b18162ffc6018c048457064c0cd8199184e1b8c6104201981a102c6a0406d977a2f240cc81951921008e08a806d004644943ad8687185a0622032c3671231008e08a806d18ba008c08a8245072201948b481870d0e1234483874d0455008e08a806d18ba002c12282f108a606240c180ad183208042b490df09ce13948c589a1010e456c01188b907621a1c8b4894d161108060368115031202b462e886d03d2306412286490402154448389a102aa242c3794201801601b4100811518ba06240568c1922b621b413881e901560bc4229864907f61bcc19c838715321bbc05986c70bea0a8c5458b19164d1bce08a824522d222fc1ca8687091a241c1d880230de61bba62ec1eb066e0c2a2a8c04d0aa22b5260cc11504e621b23adc0ab022a44942438445088e2b241d880730eb521b6122831306161a1c0aa881b891a241c3a6808680db01b443680d9022a206a436c06d10da0e4c60c91250d0e30b61c89168983304540c392c9183201960e181c70382045412283910716242c8b488bf0d0e241c043801500ca05a411f91e8983f002c08a845317e20e440ff8c6498330804005811508a608545f88c19019e103421280411bbd2ede6768bb7193130662068d6898070f8411480409803019c083813b1bb92ff6119823906152fde03381070272375a5f8cc111806317460f80c9176d21b603680dd038221b41c88115048a45a43438907002a02ba436c115048a021443686871f4a12325eec0d3019e30d25e0c0d3019e0324600406d978201b212bca4d04ad2f0603e811515fd01b608a806d03112ee67418dab176f0f840204bb18aea15ec68a4bad8326065c6754859806a33146498cd30272011c42c822907c2443a5d0c13d0262348a5c7c57b0aea3cea5b1c2b115fd2c266b484091ac9268602680d7010d1ed652687b480db46d4280806d022a060c04a8a990402251c08a850100160bc42298387071e4114363915b168a0a8e8ad845313422c246618dab1d0601145dc80e508561c1c7e7821d0546399a5a2ca8b164e176c2ec85e7013201046d54b279d0602646b64b198b924ed2584c6750af633a254cc115140b4b240c149a19ad215ec69c406d822a060c4a3850100160bc4229856921be1394273918b00da021c06080df01ae0e1c2f3894d81321f066618dab03561f024a3c115124b0c2c36791688663251c1988c8090db0cdc8b443d7992a32a41eb8ca08e27330c6d581ad1d0119d603a81931bb5179e69c8947190d178e5de87b48a03449408a848710da01fc57f406d822a01b224cce2f1c6a389c6978d97185a012410d80e512990f961f784f0840319242f183ef022a14042f4400b80160f9432491df0c920ad4005849907ca080408a82450bc614ac377861309161a1c33c8313223e177c89f9164840304542f38441040206242f1858f07de47a2100c443088e111408a82012712191c1c3839102fe3fb454c8ac90551179e8ef8674866b04e48ff833484af320c69681931a35027e12b809f05590f9600581150c920c2c11b91810c92002c08a830b22d21a1c1f28529046e22fc48584992296488401180290bce070c9d745e787da021c0e093ae8933002c24c864923be1264324800b0e26179a390c715056e238a38ac649084e2492389c07f24a9179e32484990016179c29581150dde0ce43898313234a0914245823d0a6201cc38a80ab03d22b5238ac0af004e46e2389c6870ceb452c309c3ed24a9179e8ef85e280db01b457f45e3822a44942438687234a0c4a298c5e7228a021a1b6c115061608dc8c08115061645a434383e502f608dc342868112160db224cc00b022a19241858237230219240058115061645a434383e502f61a0411b868512160ad41b6d14b07da1c4c97085e304e209e430b86430c8a0db21f2c115048a469424642bb8c4e2e12124c245229614c4344412187a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c1d2800d0c92052c3138227170a1f4c00382b50bfe1c82113c6430bbd052e00382b507d6000c0a58227043e3f447f48e6502aa492c0568acc884b1b1c1bd86dd2485052e003847d08a61d440a5439d8d8e17ec30086e50a220dec0c180fb2761052e06a80618c96052a00ec01d0d11001e0018649084a0fac23e8453000e01848d28e590442467473a406180c208542f18fe90de601440aa80ad010d001e10a83a5001a0fac23a847d0d8e037c1c7862f000e47ec0c18b1d117201bc04a82c704de09dc51b91c70c2e0e7401846f380c23a0c2f1924b1f9d109637584248d8b010469d46758cea34740078a0305cd19d609980411a6a024c3628d36884b10a423e84530cea34e46d58425008119d632483eb08fa114c317875121d625340a5462f87d63c7a309c227043e089424c8ed48bcf192c63c45bd986a39ec2078e7e88e31264238414b82960f4c75745518fde00c225ac1cf03e612ae2cd868889330c546324471844208a476443d587b241aa1dac26111ed0eb669c864b1a8d0db60a5864b17710cd617b83348673012c0248dcc866f01240228c968403080413ac2491d1e088c72d420188523f640a58201075a010413a42a398c210347a642939da2088c7aa4275881636ca06bc0d71b6d092611082291cc907fe8dd8233275207c206bc4091b65003e0078dbd05f6379204dca5f05ee0be472e40938f9234ec17a8d34804708841148dc503263362007c2f705f236fa005ccef032a326a003c2150de622e2001c003001e008c294836d23820f5406b4003804619241498003004604543248093037205ec1c8916906161a1c8a591a503fe045413a800300160bc421480071ace30446908d5f1ada00cc02381350545001e13a8c650006002c178845318021c5c00383df027601043a68de2800f09d4001802300163c540038f388127045400782750006008c294852b00160bc42298649012605d45ee80d7066e0e1c04d867b0cf21b6c3568313229612d48d285e3064a2a2c04c8b270b9234846b18d55063a26ca04dc0d7066e026c08a86c7009a0ed206bc115121622fc2a84093822a1b1c026817f01ae024c8da8c5d04d20ce4043847125161e0425a820915aa452c2de824888e3045433d86790626452c07e81e90bcd09a62ff928a841709a471981ab1b2d003e007820b06db0e4425542938a561bba105c023001e05bc0bd82750006002c08a84530c920e2c1c8916906161a1c8a591a503fe3194105849904d22edc6434269834a067c6ed420b80c2033c5f8410d8cea022664c8bad032a1b8c672400f822a000c007810d048a122c220868722d20ce4093800b04ea456c1788453070e1f0419880990cea15f4673400f804614ac32486ef0416045413a80e10c92003c044839523c60ce4309836c81130e1c1be88a6801f1b1c105811504ea0e94006802308e2002c8ad80030a5214ac12282f108a61924044839523c60ce41ea86130bc609a436d800f0d1109a61548715064a0264134400f81c2003c8ad82f108a619ec25e8b450abe0c92044c6c7041604540bf8159074a00340118471001609d48ad85290a56091417884530c920d8c1c386dd0dc60df4370837b22d222fc185904d02d20b748d28029011231949ab86270e6e18bc5f8825f0bc602a4387871917ee0a4a1b6c00f0bea12d2192c5750afa3cda115c83102d1082e0118471001609d4295864902ea1bbc1d2800d064a0ce41c3822b048a082c5f0432586da0c941154275871e09d22f3c3af006116f61d7872285cf010433f8045192509d61c98274852719244828715100a1da43a28a97052509d6011852b000604548b4830b05ce1a1c8a591610a52242c45f817f1fda0e2413a85e7058e1d4488f85bd244200a40b445bd8cf616f4367c94d0e2a3614647828f1ab909d608a8649004614ac00191ab22d20c2c1738687229645840bf867b0d0222fc4858529048a0bc42298bc10bce097c16382750ea2447c3678099209a05a401483b12442020c2de81250dde1b7c4a68a068d9f2f047558c6f0d9e041c33f871b186e1c44054808b1982086c66246cf966204e4744467f806a29622f3c11517fa2492174c6cf06150a8e114867e841704a41748a4e813f2cc44c54003813e0e4404f864923be082c151811502fe026c04f8339066e013400180230a5214ac0058649070e1bbc36385e705621abc1dac7f5048a1bfc07d81d90769179e05985f5096a4be486d45e39a72399c741821d1771027e151820b009a008c2948115121622fc18585510382070c04f83ef046e021a04fc003022a008c294820b0546242c45f855103fe3194255816f038607040dc804d08ea14ac0058649071610a4377809f010e0f3c3ad80030046002c22980411bc6001c6eb409f8c92045418581eb0c4e45a434091ab00062f24323809f017515467f6817e85474704105c6490f06477c2f18783066e000c08a802308ea002c178845307220e1c0bf80e10416179c5ee82a30aa1178e3c1802302ea05ec19c800308d614ac0058649070e1bbc8a685e321da24144a68b088bc71924377824509e21abc2f185dd095226864fe86e48f070454011852b0c920c2c3c181c10386268411b853187de14c437749a18f0619240058023000626842558c1f019e07fc0b781b907160aa45e4c00318ca045448580230a56) (ReplayFast.packedGroup 6 0x1d3c4a643d39fb20da47518e991cca36ec747842905ea011c18c89e48377001c0dd847902fd06ee00381848187030c0c581911c29030e6d381971ca9022636e86e1000e1b1c001864907120dec1be827b018611e40c281bb07de17a403e90db07a61c8404443d384f61c8438941bb88de11fc0dd859726ae3f040e98424837711f4363837b0dba11bc23f8737029e11e40dd42d1a30e209447b4277801a09ec55a8b951746267c5b441bb871209ec1be86dd021a01fc86d8721011216f2086c71109e1030e0c4817f0a5211dc313904d0b2e4acc2ef80b117f6030c5b24107832e380a06bc47d08ea0622052c235067501b666982d11b7501861f390ae803f2464236833103761c1a003c01f01ae05541c7806d015a001c5618acd21da470437186eb020e04344a6875f09820654684400781ae0e3c03680ab0c921bac00f86e302aa1b7c36d80070006114c3c0827725164d5c19b83d309e248fc252806702e205d4177910b067605a410a80e300c202948ad86cf026e043438384c108da1d7a1e9c15505cf021419d4107820e253466982d183563a8a036c0d7003e000c036817102ea1f4c57f406da36a01b213bc1550eea0f9425285be81af470406b426f87a620b206bc2d109be0204041801f0dc61b6c00382e702e205d41778395079a1b7c36386490856097c139826f04ee0b1c88586170a1e3f5c06b90eb0421035e0b881750c9216fc40080d70c5e11b43af83d31a1d035e7ec80d688db17442ec85cb152510ae0b88175163a0e52149c293044208a477442d1a3821924375801f0dc60b9c1ca80df000e05c40ba82ef079a1b7c363842b08da097c139826f04ee0b448858617016614c428785f51f6a17fc1e780d70c5f034c321833708a64ec40718331001e1c1c38b80090e521d7c0df857b1a2d035e0ba84530042035c214862e8bff4b9c9d8446d82e205d458e442b803e1b8c173839502e205d41638b1c88074a2c03343cd8cde2a82173d1c105cd0f2e18c831d1de90b9e00f806d8dc6019e036846c803f001c001801f02e205d4514806702aa0e3c1c386e50fa60cec5258afe80cf001c00f817102ea28a488880950dd6019c3a783950dca037c30580b905de3e7417342ef8ce6295a173c6490bbe188438a894d06d63a8c5768d0885731c0c12e4067803e05d400381710c921bac1c4826914524444001845322b6192438a933105ce190c044864b05720bbc1f785e904620cdc213806707aa2a5c64542ef95da323c5d8806685cf4cc48ad864926564ce4389812f05ee0ae44b2842b05cd095e22384432761007e00f838704ad09262358477049109c6237847f04931d3c0aa86c70676021427886af0491007e37580070c92007c0be814f04e217fc1348a7b266229343da86c5027a089432583cb07de1c840568927066e0f542ba857b1ca509c61c48257a3820f32124d2cf0e6e0f22010c6490bbe09240048e8e803f000c363818308ee11ac37f83950dba0dec39b86e10c921bac13482ef015602b4294800708a629ec201801f07de1c7c26f92cf124e2b048a08337042a190c9988a4d04ae1c64362401f8d8e007c13c82710042185c342874d81fa2b3a00fc4530e9a137c26e912f010e08543218a4d0f6a095c00f871b001d1d363a690ed078e17d23a6c94d149a0f2a37fc38905de0b1c94583cd80da29ea177c0030d8e060c23b846b0c92001c37586ff072a1b741bd87370dc217fc8da852908a629ec8ad8643079a137496783c90b2e3f043dc82ef080643c238cc85b001d0f3638c83cc8e6f166483e43cda36a1b1c15880af0052009c1778fc10d120f34109929115ae285494481f3256619fa38fd35f07c91c6615891d1015e0bbc7e046ff8dd60e249a0874f00521bfc26e86af0e230f2496746ff81be189c37f891d09fa13c237fc6c70c8e444433b8b848de72bb467e43cb95da32f2049c1710125041e6d5864b1b75019e0df87290e2e019c1e58106801f019c0074337808e0cda362ccb50326367a00fc01f0d891b660cd8c90803f192c00f8cbc8d8b192c727467581a60f8483543d58072034c1ea4339808e0ce2317c1710cea1b122f1c647219511b64e08bbd195606ac6ca4061a2b60182049c09b0125018603085e2800f1bac00343cb85ee1c7c8f8439d9b2e06446f04227831606540cb8e48841b37b40c88d98829703441e54007800e0e94006847b07d611b423a847d0d8e114c324814b015a02ac0c1839d041a13c43578a4f047e089c07d93370dbe12940b491c105d63f5431a8b2911de206c13b8213042a029408684c10c961d7a052c1310d9e00d4033819503261c6c0528d00841b000c23e847508da0fac23d814b0c920e7405580ad04be001c1d2800d0d8e114c040812d02aa0e5431782c704e609bc13b91fb07621d4497090eb0c2e083436c86df0d1202e4463833d0de61b3c007871d26621dcc623894d1bf11bce36780670e3a4cc49998773188d0e760c183a5001a1b84970839c801f003c08342278d5e1d3c1134643826e2e82260c64b1951089e7fb84c0811302245d6819b1bc1052e23680030296037c15890c50d5e1b8c3a884c0829711d423e8afe800f1bac00382b5074a003423d846d08ea11f4324814b234a089c05691e50306403c1ce839502aa08f4298439d8d8e1b8c1bd86dd073a144482642278006)) (q (ReplayFast.packedGroup 6 0x70c357800302da42ec13d83bf04f2424c885816102ba0bac2fd8b291f720eb438a894d021a1b3c03c82f719fa0a347b04279862a4d5c03b42479d863c4417c8d608377092400f81bb065638fc7a581a11bdd07fe12380070b1e0ac41c5839323d243b40428278807b07fc00f803d1b8a3b5418c8ee283ff26e4215803d03fe3b7213cc0bd0176191c013809d24cd091e00381530b1e0e2c1c991e921da0fac1f3808500e609e41f280db048e05e4085817702d60a4c1f285e300ed0a4e5d4911b09da18540b440238c36192424e8721084e008a123d1e921da0f3c04285e30006114c1088c65075a10a40fa894d048d09e600381530b1e0f9413c816b02ee000c15891e907260e2c04290ed04f63e6418a81f10f02009c05c807684f3001c2c7827923d2021487680d9017a02ec3c08027041d09e600381530b1e0f9413c816f23d20e2c31a90ed1f3201da13cc00702a6163c1f291e9071618d41f590ed05de442c03b4269894a1d3a124d0fd1369076e13c81da848f00f46a980411b89036e44180da8403192424985cf12fd07fe01e8d531daa4b8c76441bb884e2a2a06dc0070b1e0e2c8cc81c3095a444405e874f0c92177c8cc84ad0dca182c3a785dd01b619cc7ce80778c922534482871500ee109c50740db8dca1814220836081af0adc4a9401d8c36192439083ad120a1c5406d849d0b924ecc1ad88fc800f001c37580d70dd6007400385dd0292440c09492c9070e060c22084ad08ee26820b4c03115aa0e8a086c94d0e2a3d2c78c828d19e90076003801d0b0a035e25492d92352157c2948182803b001c88180070006035c3758169095a44442ee86c708a6192400e810d0712281454c92c9223e31940bf900508ee09a4071920b252200648b887fd0df22852086c0070006035c375816909ba0524027810d03e600ac092401d800e000c06b86eb02d212b426e84410292013c363847b003a043425a4169829213c404281f10056049a06bc0072206001c37585dd0006281423b846b22520d8495983ac8137026c69a8d3b05ea34f201dc03b129a035a086caef072900ee00f803d00763b5206bc03d1db902064659089036241dc65f401fa1064c5454a401d874a003423d86c70dba0d1200cc04b0092011466e40078006006400381550149001e00c86c70006001c37186db003e11fc237801c803f000c3638019000e1b8c36d801f08ee11ac00ec1ff0729001e375801d072a001c00e846f08fe000c00c874f0d8e130c15a81ff0d32186c00184271516008e58c846c800f007400c800703760e54001823303e20624013802b223614a40b4401d8032001c001802308fe11bc08586dd0d8e12d41bd91830039008e375802280c300d401c80331829008e36e80190d8e000c324801f08ee11ac1bd837d0e6e447c54c86c726ae00840428081021900860f880ef0955007e00381888033000c00f800701ae11e40bf80c10042161400f815500c219248ef80230031035e00c80070006007c0aa80210b0a018432491df030a008c060c7d32175008e2fa86e3129a1dea00cc01f02aa0e3c010858500c21b6c00386c708a6192400c847908ee11ac23a91df084a17d41b68689045e23b200cc003003e05541c780210b0a018436f86db0dc6001c36386490312061413d847f08de042c8ef84250c4e17d434487ef0046137406b834f0fa6006415586b88047055400182e709e1007e01086e3000e007c23e8479029e06140608201072a1614030864904e209bc37190bd06d2091c149802308120a8a123c2470ba61cfa123c2470ab641ac2e9857b1949091e023906b0ba606542bd8d048403001c010801f08fa16140a780610c9209c42fa824881b70eb4310824706b6238a00fc0210dc61614003864904e2000c0bf818908ea03041008453003e129497b8188803f190c1ca86c70c9217d400f80db172e427c163829f0c4e0ce414d894f256641d4058867f1615007e00f85d30046002a00fc6430ba60cc400f800f07ae1c6a100c64904e20802060c0c121762f022adc04b1681007e1988047032a064c072801f1a1104be0978d1d026634ea1a4c349031e062c6ed43499c6606546cb4247875a188438a82e10c62091c32688a306910eb6324842712c909c61f785e911de02040304249929a3aa42058c4281af156c0b44021800e000c22986490042035c1d6874f0eea1bac1c7827108f209241a887d3224e17c41b6894d020d0db672b836c84e319243a787750006062413883510fa6449c2f886b90b7a041e57681071a311b162e788fa8d73253438a8ea31d060a2473943ad870e00821b6c0891fb20db41d640218dd60082083c19d020d18be1d2800d25c243c22ffc21504223192238c61308e1179e098813d1bae192c6f745d18bce315a212c6490b2e177c8b8408981aa2f72010c0070c9202243a785df0376008423c8475040210941ca86490e9e177c2e990bd1a16102c605420188a608022e5c035006e00cc60745bd9232192c5c74021811200841ca453180524d2a010c0890376001c010446d8c92259434886b90ff21edc98e8a868857170c2e789bc804300840c4847d0006174c324874f0bbe10ac48c846d172e143e68c8197195111b616690bb12ca1bcc99882f519b110ae2bd85751efa0f4e0ca8e108043062423e86490e9e177c01083d3084b) (ReplayFast.packedGroup 6 0xde489a89b506ea40a212bc849145e2a3c52886a514de056436787f122e9076e424810903b606242b2902f21fe4a2c0ae846d00f6049c54587d30f6a4cc20edc189021205841ab8565109202b48139067090e40bc87f90db266e076a101ca0f016e080a0edc8b304be1b2c54586ef0c9246fc16a81db0b7a184c31e872508e22a0c24d85d50b8a175c01188ab1f91042612b88490aca04243bd89e10f061b4a3bdd2e90b49154e6fb8e4303163a5a084c10904af21243b08245022a095a084c8490aa62a3c4f0897d05c227840ac81088da72a3c4f0897d05c204261b781088aa71bbc42485a50aca21243bd92110a8a1b4c54545458a8a294c2a98a108da72a3c36989e08ef742dc3048601089e0b5403b8171100a121a23dc77b08f64e1a464c65107291fde46487f713c5179e2f3906a840729445478a89136a18b408f8fb3040606da369c36f0da50426537810914a124664be88f506b62782369c69b0da524367288eb30316383247ec135028236b247dc13d026237a246fc8df16bd238671081a11b71237e2be8bec919f3cdc2bc8e8091970984463ccd71b86064c73145739e763cd42b98e7e914f46a438848859866221462144898cf2121212bc257091120c646f836711c115ee1ba89c28aef15ec2bb883091472e64156488b96f63ae42bb8eb48f5f06540cc8ca280cb019448640138f5e004c4ad45238a462922442c5a91879219e0998db483cb09541bc81e483ab290412e81d5061915ee418857b1d39217610482ac90b70dbc1ba899c90b302b4070484b93ae2aaa424c5650fe920c67bb857d1d3d20b61b783771241209630182ac903f1a6c90686ba900b488432a47fd8c5a3eb428147f58fea1ff2222c4451009131e2638a250992131452348059ed215f474a47fd900a15d43fe48059d6215c475b47f58ada1fd2222c57b08891ff62be8f8c8feb15ec2bb8eb28c6f1f5c3d98636888b15dc7494369a24a04547d48687088e11140c48313012a0da23b2c76513c11f8666881ab1b711f662ba857b1ef91f265a18b61031a2baa3b2c765151d1f063588fae8f731ee4144828d19591ee6659828b1c511ed64da832b12f91e56204800c8aa3216429880f30aa11e0e0ad8a6e8da71b4c4038fa113c225f48fa88f48f030fbc32a477b8ef606540c98d048ef737fc0cc8ca48eeb29e442e8a7c87a300341ee83d117d11da634d869123860cac89e476581d226d23b0d153145d1d6e43383ab11151d3692e8b64882f105c2098cca802b137426f80148e234cd43888e11032634523a5c1a719911c4e21393c48417082c389473f8efa0ef236cc73f14f61f640cb86d88e871dfc99c409f826e027a39fc15914991cde2a188ce8cc31534330472186ce49d238fc61d16e5078e10b81e28e33187c8a144af805612ba31dc0370e95041601a81048bf318ec2fc47158d622ca2389cce5193206846574075a72201d464c819519851c460cb819b194914ce299908c88d311a475b4703a11a150c4e646ff80da1d7c3b046f39e5a4d3473c46cf8d9e24ba2d2ca8b0f2a28c224cc499044514ce2d289370a6624b2370c319062e3742367c93b0a3a24d235cc05300622b541cd848c8c4f189c63f840b1f09116e3a1876508b5196609e81311bd90db61b686588c8710349b14627881a102463b46219d76192c740461381a6035474040c581a2031467545f5869a0e022f4cd7d1aea0bd46a745dd985630740d18c408ba7302c1458c5088e311c496345d19ece102c63845bd8e262eb49918de085070a0c99f436d881a102461d424786da091a2c7c72306250f561ea800c8ab7147c49a436d86da357c17a8d4887ef0fdc91c450fa48a2b4a278c8950a3e221225ac51f11e50ece039806f09e10a4e1498a3d1096387a134c2690fc20ecc79544ab832a066464e449381ca212223dcdb70356333a23ace790342385a1bec00706f900f6325803c88e32bb4287446d812a02ba215c5090a590f5e7018f0506363d2a1dfcf251cee065c6ec42e985d20c3a03cc0791d310ece1478eee875b1a14341874c873b1c8c187437d8dd613a21b6c24705f60bdc760436983d200c21b0c0470ab50d161f583b285f301cc03784ee855301fc03d84ee8547319419c8704853700e401985d0852728f46d140c38186192c141c39d032e062c71b422388e2184c76082231e3109e604291ea84e33a945a88bab15e109a640f87e083ff04f47fd41bb845a23b2097c5fd0c1e0a0a086c427083e283206dc5fd0c1e0a0203cc64b1ced01de300912c807b310c2068eb8807717ec9dd40238c8604ba00ec40b155d001e0038391000e163c32481ff003a11e423b817b02de0e4c1c581c3004600f408686af08821b1c00184b500760eb201ec10d00063e6413d83150f0202f403b401d800e0e2c003858f0c92008c0ff8007003a05ac06d858f000604340dd83ac803b001c2c7864907160074011c27126a10076003858f03fe0e4c03c8003007a492c1c581c3003a061c8e0810d0986008a00ec003249604340ac90bb003a446c0f9401d85520072011c2a90c9212744df8022807b07fc003858f01b60e2c086838b072600f2086c2690be900f60018453007a0eb203cc0070b1e07fc1c58393038613740a98079030e3e648e08635021a01dc8a28b2326ad0436357900f0dca12942fa807680f3))) (q (q (ReplayFast.packedGroup 6 0x4a2c14382c120d6052c0248b7e8eb7224450b8a25001a00e43ad8ad720d52a6e518830e95332d4c599818d15bd28d60068039002d28565a98adf03362f0a409c8130019218e2cb8a348eb7143c160ca17124228942128a1505822d3a22ac5b100a6013c00688630eb61154184488d892a218a437c00d12da0eac4c2483f801a1a142cd916102ee22345bb886f160920f60068bfb158e267c5bc4835973a2e341458ae88ecf014c028804f0d0a165c4c68311256620d441e883f0ece2a6c5d98bc717122c2a10dc21b045208745c0421b9766086c5c84a9596aa2b840c68b369527150c07543b58c1e17f413e800d074a2efc5ce8bf916ee45ac1da46f9801a00e406988150df23f2457b4a7b824e0fda52fc26104ca2ac2516c00d00722d845cf927b102b04dc09e8af89027102c565408d801a0e940698a53011a0884940470f945a2e941c6408d944a003401c92b714a6062c04682670e6602a47ff870f0a521c1440a815b10251cce2be8b1e82032894006803901a6297495b8a5301ce040438d87170e66297c11092b494bf4264380410592422d6c5788b2b142a20e40824a59831e4ada52bcb49230e402c47b4a0f825e283c0064a538afa2dd2526c00d15762db459a8bc69497034c5a780cd155d291e205800c947b4afc5574a3795a615f45734a318b3646da448c0d31121218e0068863075621d207ec0fd0e5e0fda506c00d007241ac00e4a07801a102c55d41e1940e488c10f8b6a826b078409a4969941a25a45ad4a2d809601145724a2587b2003250bd2a3255d285600683a523e528465fa857516b9283e5a48b53155e267c5b24a0d828204fc5a84a07a4462e4a09acb5b026a2c3a502c049008e2c4a501c21f04322d9a436c22510d9186654587570c3127f627480ca93f316a443b49e58ffe019a31dc2630c7514fe30285fd0a7d278e03980712165275e4eb8b5102662c3a4ebc131027a2c5248fc91f13852756114821b04423afa4e6c47909d114fe254853e922b1b247e34911922a2444264891292370f7c7e44475863639ba1a4c34908ea36aa29fc7810a7d1d7e684875f1d450b9e04182e691fb2a2c3ab89f5083e28b247dc6e3072904861f083df0241219e26f81568dc323f447d88671d1118fe31f8562897702cc25d450f8a1e2d3a1cfc39f123517ae7b785eb0a650f2e1e586e11bd5270625d89b30d0e2c32351c69b0d4e1a8a18ecd231aae0c746b7499b888212f2336cf711db63d944e8899a812f2484245866d012d26fe0a6904892b746c42b8895a936719ac33884ba81ab035443446a38d4626f24d3c5711cf926963ed821293170f7c4c5409f813e2cc44d248fd827e23f23cdc79b13a9269674489a1827204f46a1498b87b20f847c14989a23e3ff437b497f989a352c17a8d6e92cb43e4521493f8b92173c49f486b9df63d741478cf890d30f7c7fc44d787be135a2bfd285154d0b0643588690581115e22b857e92b715f474b442f8d2210ba3fec4390ff924b634d90168b5b17242d6492994ca0cac4d6485d84a62172487c01f263123864ac80e91325117622e8a1a8f3728744d289f8873f24b449480e9121d082632282090b7d028e1cf80a28b5b16b43cd871e8a7719dc29d45f78c8e17da239c4731e851ebe34388e0851b0a341478ef086cb0d947af477b9c36068c6d741db8f5e076c7504573840638740d78d948ad715cc2b5877a8117022c5714937806a443c4c14925844a031c5d549218cde1a0c90b800c91c32c5c1ac45058a0a145a29dc66f0d0a1a0c29d48db846a07b215cc57d0135028605082b88b9b2cac0d28ad28a630bdc18b85cc873b230c298839c9093212446d8dfd033e340a46dc1a1034a328a402c8050f06068465348cf849a4992453c2252465228e1128aac910b0334112870c839b07348b94849996e391c0d58da0900b06943c1470d84ca1c3439e45d781ce175a3f8c6010c1219523dad24b11451ebe0ed88e08f07341c724819f1c011dee4678f3a853303340638c0684bb04d409d8d2483a3074414c825c8e4b1ebc66646d79a22063472846d38092011467045d785ee26221a5c5d7031e0d2a2ebce49033232ea0edc1db0bad1b3e1678b968baf089c6d2819d1b39175601d8c528a03180c305865487a700cc44288aa8407068c0d48db083b7063c0c58e0082132a5c64640cb8212032c342866f0d0619f433b853b092e15848338bf482132ce4065c10901960d5c24b40cb821215940658355030606148d4928b0db1032e08485651092076c7c68eb7027e080c0b891a918fe384406581bf0e5241841e98379032a3df21e9ceb718fe032c8d48e111ede0f4c46d88a704ca2e5c79d43d398fe097c054808b21923452101ceb704060de47be913507a5080e0c4928b204e1c420edc10906ae076c101811520cd080e08481db02e20d5c2b2884904061402281cc41142e3022280c159151e23d45288a6f0d4a10e41fc85030f6620348ba893b06f209544da8501151218b45ab4501859e1904155924b13a10da66838e0103263a82101c10903b605c4101825786f20b1c87f83950ede09ea101c159109224ec4248a8f06ee042412890650405076e0ed810906ae1594424915d11861b5c8a982570a021b3c5188a21134e0ddc08f83871c01095e1b4906683b704241ab85651092076c5288a8f04ae) (ReplayFast.packedGroup 6 0x8433b8605222a1bba010c00d0072183c2fe810500420a04525810101b609dc5268a5f11ee01541ee81c905a2167c3248ab115e60b1409b8749057e49ea02aca5f001a2df45858acb2336087c02a813715020ea40314021820a030c00e86770d061a1433e85970cde0784187849904360404010831504be05d405585190a5a2b3c1d684531242038c161827907a20e3424882710c9228b437c8b5315e22d4496b82f712f214dc4b7427187a22484229800d074a1bbc00388910df209c210dc10503c218142fe81750caa4acc30785fd04fa1a14187800d074a4a440588ba3178e2df418882611021078608286050bfa19540618677003a181437783870dc90416061801d0036086c342859b0c1e17f41408a8d0626165c2ef8649001a00e40828a072566078448c86e915262d845cf8939108a20541ec927a8437030c00e86770d061a142cb866f02ea146410d82370bca14b41f7892084371a14189860f0bfa09f43378683018619dc0ba85190b2e177c00e8605020a4acc0f086e901d6211408b892107de46d48598231055a289410d8b610a1e14ca10dc815146a150c3e441178d0a19bc34180c30cee05d428c801d0a59041630785fd04fa00341d2859723b24b6c50b892117de0c1c1f4915310ca0f544f940c381860e4c00d80c3003a0c0c07e817d02e604148dd92a1117e0b4c16380bd15e9041600e80c300360c0c07e817302fa258c342830d011a2734943814f08f212a403f8117004a02ec1fb408d825e283c342830d140e25a448c808d147903f64b1800d074a253c4c691ab25660e2407e817f141e10ac069881508a6248493692d90e1e20cc10d88130cfe02c4367833081fb26348d592b3071200341d2894f02ea0414936870f062202c478e80fd029212a40938329804a4d0207ec6830d0a03f2188cbc716ca2ecc5be8b0b168e034c40a8221126d04164c692b3001a0e941888105237a211c19f8a59230e257a188c685131a0c3c95989210b8d0c0e1c780c2820b4adc59540c3818605e408242d18b2e23dc24786c511f10416061801d0c0a18342fe8173020a273494384790f0214b49ce86ee820b030c0be81730036007418886050bfa195408285fd0c0a19543078281251e036c13b8a0710a6297c37786e310420b4409f8b3d06062f32188c60f0bfa05f4140859b151a165c2ef85c10d0a0c444b4830d03c20b4402483950dd20d8c07587e3108a27a440b876311310c462cb85fd0c1e05f414092db07d20e0c18382d1220604d2183c59b151a0ca439642d1944a292c5068a471479036e30785fd04fa00341d28a568187030c936801d0cee1814341860f0d0a19f42fe85970b3619bc06d8153003605bc0bd8281055e1e0429f830700be49f457d91b901b207cc0438655144a476410a823107161ba49598a070556004c57e8b37174e04e449b42af8c1e17f40bd82810d0a165c2ef8101062609dc526891914be0e44959842711a90406342859b153607ca06dc0db0bfa1814080865481b7030c00e8105055e28c406d80ab02ea220c1d642af803a030c080860f0bfa09f4157817f04ee281c52f86ef0856001c47f42af82ea183c2fe827d018600740828155055e12a415891b5015e009453d42af82ea46d41fb4101818649b400e800d0072165c1f785df21664b6c29f821504f244cc11b805f13ae49f424884532566289437a867f0efa2bc45808a35083a0712061c0c302f60e442cd860f0bfa0a04342830f03e64acc490886e818717f430280c3003a040432a810591f61bba080c921003a10ac00e80c302fe0e1c49086050d0a17f432a86ef02020c4c51880ab0a5a0eb491f923c820300742fe8605018619540bf83870c1e2a1413e8921236a0abc47e40c3942e248400e800d074a1a14512889108560b4418792732566078408285c702024a4c52980c3256e09840738b9b10721c1a168c5970bbe007400d86e9070e285c49086850b360c441788313151a169412f91bd01860b44423431182fe007400d83870c1e17f4939827d236a183c2fe827d15322464157c2af108d0b4660b8a5916550abe2e6818f03322b42061ca5d15e100762c481c7001a0abc18880c3071e00744b180d305a11ca6599819117850b464b48a250ad2440c419821b140a2832061c31102e60abc29585691162030c1688aaf16a62cac2128b4f110a2d42168c9690c1e17f41408891144a06fc3949061140e0b443f48c65141a01245598b7f0e7a2cba168c5fd0c0a19542cb8fff121e1d32061c5fd1162183c1408569001a0e94947827705a2214c2c191030bfa181432a88910186289409a874d141a218444f472d94061cb45b44311855e149c342831112c60e3c187898d2566460c50785830dda0e2450380b1107a06745e94311942e28942b4800d00720e9430786850bfa166c448828111620c4418781f30932160c3758a0725660b44835883d01d6153c41d43118bfa22c430782811462283c5038583070e20f40ce887c820b1a141888be502090b062cb8a3310c50abe2b4800d0d0a165c2cd817d055e4a948b083130dda0e3c95980b117e62d9458580d308c20262157c17d02ea160c00d85690d0a166c45886eb0dda03ac16091b5055e0c3c0f992b3016245ec4b342af8c0a183c1c382af105a2a52160c89102fa285c512800d0072097c8f6806b0eb6)) (q (ReplayFast.packedGroup 6 0x11c432585bc81731dec0c881971b3501460ed80510ae6089c6ce40b19346259c1958a1a81271a6c35d408d833a15ca039c073011a06a40ce81b119550236039834b1c420694668407380e602343a58e1c811b06440cd8cb280e70d2c750406f8a8e1ff2035c4c30ad5018e0ac880480bf141428a40558ad2131a00ec2df0039006e28e801a80a729ac44740518322080a027c14113410136322885c808709b40e640398d261c62010c6a117a900761b98bd680371a4c17e40158ab624ea009c16d01250036009801b002a01cc037804d003a13cc1e6800d02d60082006c013002a01cc037804d003a13cc1e683b30922278c02983d1009e017c0288043001a00e41d2859716422e345f18bf9043a0e642d4889b077a45ac3be928f0dea04cc5d7401d802a19f4009853b009a115200ac795009a006c0098015003a2fe4031864900d605ac0bb8055167d01ae02680150026018c00d81530c0a17f41e684f307261e02031c013003a006c006808d00262fe427b83cd10c2048a00ec01b02a6004c2cb85df25720fbc7f88649173a4b6c1e68baf02d605dc5df8b3f110a2b1200ac0130036018c5fc801502d605dc59f801d0c9201561c98013158a2efc5ce81c900e100560098063001a01ac0098beb160a04ec0068461002a2fe41ed867d0a76006c01c816d01ba015459f83b501ce040408180ab0e2e47b45c689ef08c60e4405c88d9071648ba031c01300360034031808d82ee01aa038c0cd0e19018e009800d00c601ae2058ac480c7004c58285970bbe006c0b68b3f177e4a945ce839107161ba45d78bcf01d60dd42eb40558036004c41f8bbe809b071c00dc597009a014402989e300364b5c457401b8f2a006a010d03909e1006e026801b0042015424883b280ab278c02983d1009e017c02880430026003401c8b21171a2f8c5fc8131043a0e642d4873f0de901363ca800d0026013402a83cd029e018c5fc8b5d00360e942cd859902160454018806b142249b45f1840b158a1cbc0558ae903e610548b58a1280d700340098bf907ba034c1d286050bfa13dc32a91bb071e45ac5bb8baf111230ba031c01316ba034c00680390b2e4ae42ef922707de48ac5ce864925b6249c10a8237175e2e3409e8049144a3f248639225050e4a2c41a405580262d74069804d0036165c274843f226612449158bf90c3201540598be3142228e45908131009600340098bf907ba00e42cb859b083a102c0e28ac50efa1bd4107806a80ab0034009922b17f20f7401c85970b3604b40a7815502922c145d78b2101ca08a455f831b041e2e32026c01324f2006c54587570cfa004c29d8a2e804316c44f1805300a2013c009859717f22e345f1830913f1006e3ca80130036165c2cc8b5d01a600842c284d900262fd400683d90ad22f8c1cc8413009a1924373842d01d61e343bc855502a10136009801d17f10086006801307b2034c2b480390b2e177c1f786490dce4b6c859858501d62ebc10a823117ea04f45c680490aae416a00dc6ed0f2a006a00ec597121d006e00985970bbe2fe433e853b0dd603ac5ae8beb027e00341ed801b0ad21644430852f22062c8400e8047076e28d4004821d0b5e2a4200ec0130b2e177c5fc86770d0612f41848a5480371e5400ac5970bbe19f4009853b001a2fac5fc8b0508c20b02009c015003600742c5816f02f2278c03886050c1e1a142fe859b203e05ec1c983910716427414082af23561ba40f780212566004a00ec0150b62006c4f1805300a201c400683a50d06183c34285fd0b2e166c337801d02f205ec0b7905d203e0e4c14081ef062609dc5268a5f1232206447391a6803717f4302801513c6007402a801b00e64a1c0268655071e2a8c07e404d80de01cc27986ef000e22ea00dc015003a278c03886050c1e1a142fe859b00361954026817d02e6407c16a838f03de0232026c5fd0c0a00544f1801b0caa0074027813500aa014c1e8805f00a2010c0068039124210ac0bf806b206a1c6c1c787668037005400e8055009a013c30786850dde006c3718f9d00c60e3c07e817307ed018e027813513c60144021804d251210941ea8733032628da02ac9e300a6014402786770d06165c89783b3092a21ec439887510ee171495d92d6803b0054029804f0cee1a0c2958583225e0be4446401b8b62278c029804f0b2e21e445088a9091e09fa00ac6850cde1a0c0618677002a05cc28c817902fa007400d852d022a460a010c00d17a62af45b7899f1769006e342866f0d06030c33b801502e6146400d801d0a5a11e408a8bef12321ca45a9401580420e4c00a4021802a030c00e86770d06183c34285fd0cde00841408055020209dc1898a4d14be20f400d816f123214641c892b30a6e234a02ac60f0bfa008414080c3003a1a142cb859b0bbe2a341898a070036246437480eb0a86018a010c17b002b005400e80c30042015433b860502fe02c44c68a0f102a4454507812f001a0e9437786cf059e48a43e8894f15ae28d450a8a93107902c61c7802080c700342058ac680ab00341d286770d06165c95c823b12422fbc1f48a8b0eae28ac25b918f14420ee44fa4015818600840ba805500c6037c08b8921236a4d0401282d7002a40c41fb40638b3645844b1868506260e3c95980b117f62d940c88b4680ab008416a801d0186) (ReplayFast.packedGroup 6 0xf742b684d88777053c1dd8005220604bc0fd83bd117e010c1fa830c8777053c25384a30ac6422c36483bb02c60e649aa453382e60e4c881838900cd137626f84dd08490fa61f48e9d0ae23a82298d13706b907760ee8de68a432e5c0c2451d9bf633fc0c98e9a8a33103428bcc071842064c61c4515a352462c0bf45139e063cb41458d068a1f1f2c4ea8f4a88931b24224438d8c820e3224cc49914d9111e3658446897709ec3364467809214c2066c0cd114511960228924839b00940e6444d82c200c2208c17f085606221e5c1650ac5006e54e801b14f90c7646e899d06b6256218cc14508210c5e18e83171ab20c6c692431786320c5c68f43ab87960eaa21dc37706e2272220dc67313cd10461a982ed22250ff64bf86fa87eb1a1c33d84bb133107be0d781b1193904a60928129089a03d40f7437389b60dca1f1c29f0ffd0eae78083cb1bfe0c6c7a3436b84c61a7a17ec44105f90b867af8df1035a33da14ec3311a7d07767a481ad19dd068e3c1813b8276069c0d18c9e827732cc0d68d9c819f033c1ba83711279033e4898377136d02a6316843a811f43a47fb899a80730dac1fe854d02b6119c33186570cb6199420d401b9492006c1fc852100720944047907b0f621eb420f80ce811f265c34a852108660eac287801b0072023c232825107f21b0c50e85cf0d6a02a43d680cf8c4a2aa2054c6950b261c2c16f89ca811f094429083ab0c3e0fe421985c10d2a164c36187970f221f143c387ad0f561e8420885fb0c4a4c4c0ec80a702b209ec8688f99240a0b7433d8709053a16e455285c30d52271201cc9f100721e443c2850f0a26167c4cb81dd0b3a00dc170801b04be1a5452484330a4210441fa813b08ca033c17d83e3118a1c0483092990152023c3b6451380721efc3d08a4880731eac9c28a488037265c01c89031492077c00d8a8e8073240c0e389971492077c29088b5130e1f1c0ac87890f3200e2287ca490f261efc50f87ab264904ee219852107560fd409d8464888f111c176812c8a1b096c0b084ec889311249dc83988a0b1bac4f089d30dd210844f544ff89ca021a27bd10302fd13ce100899289e309ec8f2816d0a2d13663ec8ea0858b0b1474485711d19135637683cc86130e441c58308899b15f42b88620879b160c2c6858901cd0e661e6839885030f34140421b879a086a13cc3cd04f1131e1e68b3a81cf0f3407344b3879a27f2257c3cd0f5d017e1e6805e873b0f341ce40cb879a032a10cc3cd043112b61e6858e82d30f340b444a9879a2cb224cc3cd10ad12561e6854a886b0f3421a448f879a1782244c3cd164911e61e6851288a30f342284463879a2c6a230c3cd0e450d5e1e6835688bf0f345884457879a2c1a22ac3cd160510fe1e68aee885b0f3456e4425879a2b6a20ac3cd15a9104e1e68fe480630f340184087879a021a1fbc3cd139d0b162ba82c487d315d42be8f7887bb1f6474f43ad875a3a021ecc1ab1b490f560cb8cc887a314a433443cd879a217c376841f11750f3642f841d11290bf647482fd090d0ef60c285ed03110ee62ab854d14f90836996820d032e062c71e43b58fae1b0c1fc82430b2901ae0358f351e6e15bc73e43b391863c8a1d6c575134d0ea6348868d000626121ccc2450e4604b21c6c6250592411c0e5827c8707440c0c34373897226cc220909b21d10dbe09e80d10d1d019641680648697380c0cf8d08867f39e4672818d1c650c4e4ba8baa862338ec6f3819f19dd04fe09f84ad22510c26461816b22990c1e3358488860711bc09642fd8ea212da052c245014905160a2900285f309ec01d88ce85a7117c04c41ff8cfe13340ff42d1a0b229ca162c57d1e9d0b0e176815d21a1086e2c0821a858319147fb42bf83f6061215dc11110cd0abe0c98bba855b2a242648aa68527047c10f428189ce139456d413f827e401213fc9dd11e60d6c4bb42798436164213bc13f025509c60fb82b50bed039e073859084db14d422b424f830a060c94591030525090634d918d23423f7a11dc23b091e25242e7894a8477250c49f8940845f4d040bf41db845e4be2046d11f06190196491806480a3076c046805081d71354075854f09a908c612890d102ea45b2098c6250261089e0ac853884371bb4073c6eb0a4e086c0738a76843714ac28d8a0b0436089c219854f0cbe1d1c4f587b3101a40cc4f6422793b20dbc2a7865f02b60fe432e85388437146c29585831416086c2a787470f6620348be89c72066270a10dca430c5a0fe48728a2307f2153c521861b0c5a291434d9033101620244038755203a428427f866302b21fac1aa8241125e086c4d5901f06ee25b433d821f0232270210fc6a10be508762a787470f6620348b3421b87f224bc1bb8f970a724dc447540eb8aae03aa006c00d122908660068550842b003415d4203801a14320fdc00d170907ce00684b283df003452741e1801a41320e6c00d095d072600687ee838b003490f4153801a15220a8c00d0b6503ee00680fa827f00349054135801a3faa098c00d1fa904be0068616825b0034344412381a621a208bc12b0252009403d80ba821319040fd410592ca2a9a081c1991bcd04066778cdb0636327a07ec219043e3af2075c55513f5036e34e80da81cf107c50440e39592093a06ec1092655036e31585aa8187)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9471888930336338a256c35b13d9129e50d86eb08422a2a23fc271211e4e2c2af433fa1ae28fc86a41a5867e11fc70b833f08fe069466143b584862b642fc42718dd60ed413886ad0d5e19ec1bd89b5150e43fc7ce9135094e24ea1dac4ad0982237425f82710d5a1abc33d84d1099213144de89a9098e43fc4d783b512211346138853d0cf64e0435786db0dba3de41a991351c1a06540d58eb3248e3442260c67b092912fe357837d095a234225dc1650a5912b636d86e904e21abc33d86dd21fe44d429e811f1c020dc44a8895306fa132470644a789ea12fa1dac623076912561bd910a891310b4864835884e31abc33d8a6506f6442c478848912e21a4449482710dd2298a138c6ad0d5e29844d68a650d321724315861d263e4bac901827112611226357867b06f6442c47886ad14c226b4532915d12621ba42d68a62887302b483243d58ac60f6212dca67263613b41a9860b04b60bb438a42f3956e38120bbc1c702ed05a60b484ec84473d8c2058c6c82ef05dc0b5817909d613a4111856525d2125c313422386fa0f5201fcaa704464c5c84b8a89132229dc2e8827305e600fa1eac6e922910cd620e8a88826f102463540998a560622034c06905ee0cd42688098824704dc01a8122835b06b41ea442d84aa4412207c1c703050d2e1e28bd88343082c325834b081e32f40d084c0881f06ac0d28da68697082c325834b081d02e605c855281c7009c01580e288030e4c27843ff8bba0ffc0c8843887ff309c0c58c3080bf10b4533805f06b20ffc200845f85da00c2224c95b07d20e0e1c184f8882f1114284895a87eb157424b84ba87b301cc8e084f700a10f260b886d8868325844c9896d068225621dec8e112c103ee07d85e8877322f445585c50b9222720e4c64f0ca207221d6c3ad077231541308c488773099c1328ec4875b3b5c78d826318d10e0e1ba831c864b0c941d640ef846603ba1b9c7370a890d161ab90fb02ca141c22f414f87ea053a005c00b1b5a33140d58e8684fb0fb447742738c86318c7a640eb81d63a12111c68d0d2226020c0d18b235206020f3c3b91412153c50f41cb850643242de410584e62d62078c4890705007e21b8aa88027149c07885270ab24dbc00983730dda0412009c5590ad20f64981852726de28ec23c8373038e164427084e30dd619241a286090c2a18042278163003e4d541de91c10396456c0f3846d00fa1f4c1ca8381009a1ed442a83c91a9a088c13783610bce004c310841712cd079e13e885903ce021a0e5c43f2681007e3248345089e058c22486b10bbe12540b8836d039642f400f8470839719242ef801f0c4e072c0cb8827081630a224ac6490bbe062425691c11972030a1ecc52701e31564078814525921642168c5cf05a1096612c851280c7018c0d183d91975121632386f688ff06640c78cae82071bcc08181b1033a330a081cceb03323a02005c00b0326040a0d3c1a7196238f40cd8e18834f069c662819119e5069e0c681a71d19032606980c919a110e60cb8c1a881f392c3258e3287eb1ee4713828f195d09b621c826c8743188c7ca428d8a5a11ea12cc28d19c20a2467541698c2a096c12c8168869b4be498d42d1a432438a0d4c957016e287a09dc13b035e06c40d48c908497097c9254237836206bc65241db8bf620920a8cf7d035a34120a7c7b91c65044e03e81da81f73b6476882fb1e81039e037825102da0e2c27640e182ca123a066cd9105ee3d4a03bc033019901be13d806f0a6a136446183f504a203ec33d901f22ba43248b6816b0dde0f3413d81eb0cf219ac01d8077094e1ac40738113090a1394070808681cf039c0a7918124a616ea03bd1030bbe243c238406f84a203ec33d901f02b219e426c83f504f607648b6807721fe13fc0b58151220613cc288816100de4d5403d90db266213cc238871105a242544c3830680df19e4279851102a2440c0b58159046e00bc0f8807d21b64cc412584710e2201bc4cb89cb06562aaa037c06f060f25dc4d8832b14f101be2a783f90a06243c037840f0d6229942d08a5a849729c44c8423782221bbc0b580ed0062079c86484948397065c990864b1c25054611b91a526c246049aa8173060d03ee128916d07ea03ec276838b09e6061207dc4ff058609448b680fb09b20fd4365816b072a0d34377830301cd03ee07d84ff09b20fd4128916d007609ec96282e503d205448ae910321c2177c8b4816b02c2115c37780e70552436c23840fb84a245b401d827b0d96170423f824b0b6e0c540e58245258a054407d83a1089914d68ae911e88ff09448b6890e86074bec23f830289ff09448b684ff07ea14ce0e386ee89ff09448b683f5031213ce26a86ee89b3094413d876f070e3e72253d1a50ea216ea1fac03b06f60fd2251c4f30afd125642c84ff04f112260a29103031111be9958a971902065c06e43f5a71e442a075d37f1d2502ce05984dd23521bb4167839307121ba42b280eb0a8a0eee067836881d7053c16c82cf084a1bb405984dd0dd219442b2864f071211bc29982d5072600141dd80eb03f60fac31343bb87ba4ba4076848922360192059c5330dda053c21282d705b20b3c16a8393071e0e2432786e90ca213a43b0814f01660eec308861507ea129c2518563092a07ec1de43f587ba01945ef8f9c87bb) (ReplayFast.packedGroup 6 0xf84114805909f2050418e895d106e08140de867e80a31ba40288425022202d41c48393084a0e3c89a8156816b02d4294852b014a125c2b082cf07120e4c16a8104822f24640398bc50431041e1f489191ebd0416224891906c903d64ad879f07d1014616a83930106014409383290a290146329838f05aa029484083cf016a14a42958453059e0e241c980f5092e00b43a183bb005a032445986e1058a03dc3f6817300a103de17b867f04ea08a408340f5816a14a4295855c816b0e4c37486ed0195029616a82d7071e251a04ecd3f1a6e0a3c642407191860e0200fc379003d016602c890080d31d0c02dd33105ee11ba01ac2f7006a01a426784cb0eb900d601a81ff20d50166256899280af08cc082404b845a03cc33d81d3184623b430390f4809337241458c9e805b43241ec40259bee3d7c0ca8e968003012435f8049054e0a1c1f191c11166000402d8117004a3cb463a83431ebd00964598049054e0164012911301390096459910300920a9c152828700b2012c26183e323820004016802b004a03cc07a80f701764bfc1ac807d041e09e43a786b10fee0c942be82c5000a310402b88a70732092a02cc04b098601241f191c11166016402d90d7028e435491e91030d7e00b4015802501ea0a94153924d25fe0d643a786b11f7a09e499480a50fee0c942be84cd18823884038895a814b2f447968c751c923a841f481cd06d60294770404b82b601241f191c11166000402d804b0d7e0a1c0b480b51e6e31f40bb89bb1dcd05de459804b00b6000402491c107c6056c35f828702d202d479b8c7d2496097c91941699e6631ec919825f04c6492c772415b80920f8c8e088b30096091435f828702b62f9c09f8f8682b722cc000805b016a3cdc63e83431ed5027614f83948093012445980bf017a009491d405d8c9213ca024c04b00923c248e08c4f00ba056c97f809d07260aac160840b1e0d056e0248e7100ba3c0c0ad80492382313c143800100b642f4778923304ca3bf20adc18f1c55017602482a11de2470462788b300ba38ac85d807b20050176143805b0b4e09940248efc80af015c02c805d18823a04844863b1cc504de4bb851f12f9031e22c8a8e8123459c8c68aa6810b0e4c059829c807f17942ea4015818e071c274803f038e1bbc1f383eb07de021401f838b02ee071c1c98391098606e43f88501026e4c242768561092e056c0bd91c114524144048821104b2019400a884f073d056e0c390650a360ba40fa89d107ea13e413f891911e21a94136413787260fbc28083eb010a00fc1c58177072206e40ac816d02de419417782e903ea3e740ad83ad0706088c206813682b723740ad8f5906ea20c20adc4f9040a23c201fc0c70dd200fa063c1c723d100fe179837d071605dc0e38393072206e404283ef07d643b4063815902da05bc34b82ef22d2270c01f84c7050a178c108891f07560f5c48293ab0ada06cc11d403f8722071c01f8a62818f0df417990ed07ce0fac1f783cf010a114c363838b02ee071c1c9839102b619c433c846b088612bc10181870622191c063415b842a0e2c17983eb07ce11dc0ad8271088e05a20adc37d05e60e2c1f5852902f6270c282836714ee056c4ef421587220e2c0bb82f307d60df487683e707de0f3c04284530726061c1778353042a191c8cc80c6842b071c179838b02ee0fac10a83119452157c37240c7938617fc9458211123e0d84080820b062e0c440638312842b0e2c0bb82f307d60bbc1a9848d048a061c1c883cf08a60df436381c307260d1c36f91c1042a18d42009199062a270c48f83170202082c188897508c90bce0e384e884d709ac17941b593b623c41ad897081af035c6e940e18a5e038424b41b38faa1dac39381b50de206ca16dc4b511e909ae2048826848f18543de415182a237fa11fc80f02de08fa0e5d2c512d64cec45641bf9d1611d46db418b905219d20a0c4f901d20c72091c4ad1201040e3b28a8a81e30e4c4f240d78516329a053c9010023035c253864909e6129c21d86490022029c0918103071e03c4945852081e3097c27e8141132612b488d80f11f26002c17a812a8283097c27e838500ce11ec0a082db04662ff4095826702e2145a0a0c0df0a3104ae72f8dc103263352081c123014e0044253843b04be0e54081928b075a04ac2568305132504ae1ca82352516446c18281ec8247129c3248532814f0e2c1c480a681e3440c8018182814f129c1c0861d070e048c88188c31326091c0ec89c712a62aac12180f10da2029c135880a8247129c32486ef0ad20e1c00881231cea36ac09981cb0b0a39f41ef812b2516456c4e3811f0636135c73387a5223e478472c412b8266011c0448c350066099c72c911f1cce21b4199412383960e1c25386490dde161437084a70c921bbc2c281231bba062c0c98e352192339a091c4a70c921bbc2b480d3037e1cac831843b0c3a135c4e3811f0d56375c45e88c1155637cc22d4011894e10ec12f864902460efc37785850b0e0e1c1c485691e423c440088e7701a605040df872b20c6135c248812b1bb2047c4e341238c9212fa081c649020601d40d28e7919ca1bbc2c29103204e01142b48f292602358c24887a3024512fe78d84fd07261ffc7488cf712e606348018e408877408421d8954877f0e2c1c48e77077e)) (q (ReplayFast.packedGroup 6 0xa1c07580d90be103ae3758271003e03b407580070632082c0b0815d02de05ac88d902f090e10540188f9d0736182c41186e481db059411f9135041503ae0758319041503ae375814502de419c6748ddf03563caa070c33d0281037611c811281b706bc0d640cf84a60e32064c44b069502de1bf8484816b09c484740b387f218e436a8807203a13ec331865d0741028e88d90a504b60f1405140a5a2360e6c7fb825b0147057422640a187f60b9439d409188ee04fa046c77106b9007e8a486eb15522a9c21b89c30dd62aa405180a5012220243d48755100e2a9c1e680a114ee02340598951003e457486083552236264433982dd0cf61a1c07c8161043e10bc0188119098612f41a5904f153e4d6452140b38dd62aa4553869b014229dc04680b31322437c9e38a4281671bac55480a3014a024440487a90eaa202c3c58aa7014229dc046832b05be21fc00e8a010b822a7c0fb8eed076e198450c40a58dd615ec55440a3814229dc2a68a188143023450c8013066902364e1808d15521bac8a4408d86ea298c2aa8aa7011a2644149875510120242046c08d154e457421b408d954e10dc1ba8a630aaa047c355895122ea20243aa8293132202343338321064e028a046ca63154e25440528a9f086e0dd42aa86ab22ea20243aa82931322047c3ce91551486023431c8b710942130c15683b701422e0c2df40a194c615543559175101a1c9c1ba811f0c16028450c40a58aaa1aac8ba88090eaa202c3e7863906ea047c0fe90850dfa0c8c33386b716e1028e5318555154e047c355915d12a245d4404879d22aa242c521408d8526264408f86ab03ee0c8c193903705ba457404640a1816e25ec0db4097812e028c67d81991ebd025e7488cc703623a5a039c47100d2128a032c0690681015630d864d0fbe1ddc3e685a301b629fa028c271219900a6076800725f5008e7b6857d1d31003612188d6800b0e2400280230dda1d8400686cd05aa0b3c16c83930be200a458e84990166158c3fa4029800a0b3c16c83890be2008c37682d5072614b425d8167268200a40bf400580461bb43b0800d0d9a0b5416782d907120e4c028846d172e00142158411016601942bb4005859e0034366806500a2008c3768761000a0724328864f071e0b54167838907260f7429681730a1604bc1d98a4107fa0d02028c38907260f6401186ed0ec20b5416c839300e614b4833863f163a01440c280b30ca20152039c0230dda0b5416782d907120e4c364864f0ca2054c0fd84110053440c033400d80460e24006852f0dd200a425486ed0ec215043cd4029801a14bc014402d8a5a12ca014c6ed00460b5416782d907261d842968b1d0fea02f4059400d80460b3c1c4839300521ba437687610a4600342968fe1005a11a202ac8df03f5003632882d50c9e0b6436481fb07120b3c1c9800d00aa05fa006c65105b20b3c36480bd0c9e008c1c486e90ec2148c1c98073025e0034285846880e7058c0b2865105aa193c16c86c903f6194c1c780230ec21ba4167839303aa074452084f9268a105c059841108e626547b84055a20603c2028c2d5072646d4028404fa5160612014c6e900461bb42748761059e0e241c984b300aa14b4364864f0ca2054c2b283e91a22066475940238712008c26e804f0dda01cc01491a306a60282014c3890052193c1c988c90dda013c37482d505b2158c3648529057d00a601480a505cd01ce1c486ed0ca60e4c014804f00461ba426e82d5059e0b6404b8185251601cc25883f11fea4c242b140978a520f52014c04f0046137422082d505ae0b641c48393084a02d420381431192193c0bf934100520ec404b40b5884a0b5c16c80b50826013c1c482cf0726100c0bf40b580460e4c15d40a187120e4c05280230dd2137416a82cf01ea040a027c2cf05b2436c1c780e10dda0e2401186e909ba029416a82cf0726013c0b285290142105c3cf857681430e2432983930dd20b541678a8b123203ac05180a10962033c4b940a3833a4f0a050c107033233ea027c3890ca6193c1c988c901c21bb401186e909ba029416a82cf009e158c38180c90142446c0ae81611f2600c43ed926107821b4c2128111019e0372050c919022e1d0a027c6ed0dd2158c1c486530c9e0e4c46480e10dda008c26e80a505aa0b5c3fa8005058a05cc0ba81c91782028c0978b990b961d4405a898b136603cc1c9804f07120fa44ad86e905aa0b3c38180a10fda446c23387db24c23c1c2058c4e81c31ba41c9802309ba1bb405282d5059e0e24082812701c205cc2bb879f0889038637680e102b3131c2b141278712008c26e865301da1bb4088842507e20ebc081911b0899041607085630a120b5416c80f787262bfa070c02309ba110405282d5059e0b5c1c48393097212dc33586b1239a084400c86530242440c8908529013e448413c845302ea2f040fa870301ba033c3f682c512b60bdc4ea867e81bb027c7bc8f5f1e923a8428780351b0502d68748173212102161de899680a31b3c0c2402387120b5c05280510dd20a0422982d5059e0b641c9932f2252194c042911b098e03842f88f931846158405983370192008c06e800b08e21d0c1f080f6810b1ba408182cf05b202f4894839305ae4cbc05980230712194c37482d5059e0194033800b010a1d7c4b9815905ee) (ReplayFast.packedGroup 6 0x39e20e8a1a819b1a8c3b085430daa107450d88090f5202c64fb80b107e5028e00d80f10ec2150c00380a3023a447c12880fb017a037c00282c30a5a419c2b185eb01ce045c7868f3b1a2a04bc066828b121103c600384c7009204a42b186cb04a203ec08e80bd01be02ac00280e7022e04c407881750ce619ec00c841b0db20e6c5ef827682630bf4065412fa1aa04841c383688253001c26380490e0604a2096c387021904a62638251000e03ec08e80bd01be001416190050ac6039c09086d90e86045c1b481750bea126c02d81370e21006e0038aab023a006c2638a7d1396255c1b8825101f602f44cb832b143e079c0d48129025a01242b1412d870e4d0a094c25101f6047405e804902b2341a08ec0570239006e00d8463018d0476039837920a5035616f802105263fe42174007a28e001c096846301aa1a440978129025e001c09680d5023a173c2318a72823b17642e7869b0d2218b42b4825f0a9e40cc80b88090ea61d543d486bd13720b7c1ba91851402008410f84d3023a1e9c82b873503c60c02097c0d50656107c4d14129825222041ba89b0800f001c21e40d5800e41144c9846301a904b6003904481ab001c4cb869b0c5a2114420897712b2153c1ba9017208a15a44c2887110061f7414b832f065a0352094c62d0a9e207a093c1130cb23a32090c8970fc1047e4b981058956041208bd1030791044e09e8133027236e48818d44821b33cc17b8c8c821745bc13d831503b504260a882371a2a06ac708410785c207bc6fb81ab19f504169208dae8207036c0ce81b1192504060958199032a3252008c745052a1d041218431052200440fc818b169a10143e14015a42214a408a801516c500fe53e8903143e255c0d4861d056e0ed2003c649000d007e01f801e800b001400f40fb8872007a07cc109003d03d632483b881e704c400f40cf819e007a078c231003d03be280801e81db079400f40dfa0ca007a06cc7c1003d030e3249180816f192427e40b58c922472051d1bf003d027e3248854813b4d1400f409b8c923e6a047c1c5003d020e324880080e7190400f406d8c7a007a02bc625003d0156164801e80a31ba400f404b8c92177a024c6ed003d010e47588f3119a240c2a78631125900a6374800680471a444844009838e0f62003c01f0012001c20f892a800f0dec98d8007050a0e9a003c37b0a1a4574011938106f60bb4339931b04aa0d4432380b70566001c09486070096020c4774007a702191c12a837b056602dc0dd850d00324c6c0b283510dd6007c2af80c90052001c1464029803e001c833402393fe02ea00cc2eb08bd0026024838f06f600241728fef00860c32007c6ff0ebd00260078009005201241bd850d0dd612ec028400f801200a4024837b0a1a446c1438c23071e0e4c375833d06ae06240c1928b00ae05740189067163a03ec435825f06ba1dc43988c23001e4a9478f83c32149003e9ab84a31b263ba48cf8f0e801300a4024837b0a1a0e4c00f8007001206240c1902f01be1254236400980520dec024805102ba01241bd802900a205d41c78287172e0e4c00f8007013e114c88d8c23067a00c41cb800f04be125420d83af073609f421f8bc1214a006409080ef02ae172c89a849100aa008c004850f13aa066467a40238242027c00f87050dea41ac3b8877d00da0d74251802280db0ff415c84212616066468640559172026c33f809c801f0dec024911b006200a40288175071e0a1c5cb8393003e001c04f8453184613f448e8f93024a172c5e0833700aa120478f898b0016275481a871b001e0cc404e4055850e012448e838f06f600a40288b972236105400f8007072609c4365812d09160d3c1cd827d214a18bc36f807280a30e4c7cc822e805301241bd8393050e440c014806d0dbe01540b9805080ab0dec024839300aa3e643f284ec80ab00a403681110216007c00384c70092440c1bd911b050e1bac0b08b97014600c4024839306f60ad4375801f0c6209c42af899b011e11ec1db83c10d1610fc40082db026e253424e810d1116077c02a406d8216007c003804922060dec88d83930dd60a1c13886e50e9e0f643ff860b02c205cc7ce80310ce62e2c827827d0fea2a2c58c8470805301241c9837b0dd6007c3b0806d07b205cc01487f480db0124881837b050e0e4c37586df00a22e5c0b2817320ce11ea028c6cb09da019c30181528093007c03680b506f6446c06c82b70dd60a1c0e185f100921d3c2548051042605bc061404986f601b414381c30be20c6488d801f01b20adc076804921ce0682024c01f01b20adc03680ed06f60a1c0e185f1063202d446e8391029e0dc4080819f009103b61bd8287038617c405a911b0dd605940b780a30426030e16d826881470594051855e816b0dec3758287092a3e640b5924702da09ec4c4816f207a09a48338007205d01b61bd806d016a09c4372860b067e0e5205ac06d0d960e540f9867321ae0d4a036c0ed00ce0364375827102c205940ae911b072a02d436f8287003e157c1fb871505ce084c867864b00da1d7c0ca81990512325a05ac0b50e9e007c1ca82e7219e030a076c2870dd609c42f889ff07ee11fa06cc37b01b103ae0c6819119d5036606c80eb00ea069486b839481d7036414380eb21920d22075c489017a19cc03d812881b3))) (q (q (ReplayFast.packedGroup 6 0x3e0058009000e00a40a2839102ca05bc0b58309050a158c08381dd1086042417b813680170024003802909aa006400b850d02ca05740e38049223600c400583950b0a435c00d800f2516436c4ff8003060a029c1d68042801f01d4325800f01be08f423d809b08121472005c01b0012005c5cb911b0a1a05740188049038e006400380b5007a0094015807f071e1614005804f019a03244c980830d6e003a015c025002e071c0248009007a02d45cb80190d9609141728435026a020c066838f001e029c35b800a804b00240b280650031005e00c802505960b1c8ae90ff21e60b341c984d50ad200240038585071e00ac370803b02e2017c0198845006e005c62f826711ad00de0b88c49081a3b7a00bc221002e235c13383df18e5005e01b80171d3e103461c40338dc23a447ad8df118d23cf476b80d307be011c019919080bf42ec027c12b023e0bd4005403b858e0b3407b402b803200ac012401989aa00240e380190076400c881807b00362bfa00cc00900de4322004c019009e086c004404f8032018402f8355038e013a030c0192206103a02fc019000e068c2c38066803300a41aa850d010e251418c80630032017c2b1401986aa1434043894507260c64105835305da00648a68a671f32001c014817902f60a64044839b00c2073c1d680630aca2694252833701fa212412e88e312350226043831906aa14344a2806303820e4c276861506a60bb4343867b003200a41d180890ac615941f683d0810f13b4305860306a60bb41aa8f990d96021c0bf928b00ce049403d81fa810f13b4881842d00cd02061d482d080ff236c7c9839480fb0f2c01d40658052159a003c0070052019201ed0d7200602dc1ca402ba2060b1c1c984d51639009688d835522ba09542c3802a800f457412a8363011a0d5488d802b071e00f4012807d06aa42f41b1911b011a0124003915d1f2643fc33d815d02c200c422b80290132161403f8081020a002c06684bd01920bd435b83c1010604047324081804a01f410d808d0092001c8818b1c80fb0d8c88d835502ba0584018808d004a012400390ff007a40fc014915d013209544cc81e7078200ac7c990bd08aa00ec04b8147220604340cc808080570e54060802a807b0d8c01e806f86aa45745a54007a2ba001a01ec08d04aa0d8c037803d06b101be014903f011a0d8c81385670075009681f808d06c600a41aa8025013e409c037402580fa00a40468363207e0d5400d80870e06027c8138561012a03748ae90ff004a43cc1c78938813f40fc052809e812b0d8c0468355217a0e5203ec36306aa006c03e402b80560e5203ec09504aa02bc9a091b500fa446c29240a58052158a04fd0ff011a40fc1aa80290e0645740528257010e027c85d90bd00fa43cc4e8409f8052027c07640a586c6446c046903f06aa05740b090ff13320294339845700521c0c0ba8171238212348338468813f09241ba8712811b40fc0464099932e0dd44ac408d86c60e4c8ae8029038e0d540e1816d069a0be492580870e06158c4e8408791ba0dd4481407f95560dd44e3406581f2272c1b8895680972a34077403d94d6019a015c0dd0a49009e0e380130dd600ac23c8027020602fc36c803b02ca0e02015c527007a11e401380bb0b22113c03f83c700fa406c8e08103021600ac2b4903f00920aa4001804b0cf6495c8eb82090672027c1d8829b04de2ae4046836c8097149c01e8479004e02ec2c8804900fa030c025404d86da189c0cb826a8097149c01e8479004e02ec2c882a90092000c227807f078e470401586c913fe012400186eb054e3eec04c86b3060500f6081810b08f2149c36c803b02ca00f40438389009a03d4103806500920cec998874323ca012c18e805908e20cac10040658db205940858fa726aa00ec1c3806481eb094c0eb82472561021e01e81030db2059401d810b0a4e1eec1c482471f4e4d54043823500c9021e081810b007a1b6429387bb00760e241238fa726aa059407a81f5015a021c173806481eb1b649aa87f2807b040c293844f01f64bd41b08479004e118401d86d902161b242b486eb071216f402686b30732110c277915b00920e1c1e783ef26620c3c238822502e203d42f3803c821711e4013807b017600ec0858117021e149c2278479004e11840aa830e822f11e4013807b0176042c36c81650076043c273815500c9043e1c3815682171b640b2803b022205c4087814d0e864cc41c483410216048c195831c820711e4015903101f7149c2c840f986ee0dd448b40f39fda4df2046c36f04e5015602a90468077023401d40f1a13e1b6205ed0450009011607c80bc800301140008cba811b040c04640db91d2121c4cd839b0b6903363928bda811b036c64f819b1b6102260d080ee80c704ec031407986f24322037c4970ac200ee09083688037006c066915d04a23fbc1c481cb03d607a417282c3116e00a4962816126e60bc419e904509360e2c1ce810f02e200ec0378585011243243708031223e097c42c808701e2159c63283cf066e15a40188715078201e401983d301ea127c2e9814a80f331942f382a3011a01e2078c04b01bf03242b340cd85ca4b1412880df02e2126c461401b8052006a051c1f714ea170404e401b800e012407880070036028c81e834506c603cc314806d0199) (ReplayFast.packedGroup 6 0x14004838b0c2600440068453070e0d8c0c4817f0a52409c0098f431e4a35fc6fb822508460102009c007006e000402f827f0c6e06d2008c003001a002402b801b00b61ce400880cf005207c2008c00300ae002400d805b006244e2006c00300120e1c1c58007000a091445f890b022a45a418580150d0219ec006805300da01cc0088057011e44e40f080ad01e10046001807301e61b647f18010801b001c00a80548017001c01d40098012005a003c00b001a00dc00b8007098e0594247852f004220243d480e7002600dc34d841d0161005e00b8012801700dc009800b0036008a005c0130032005c0018005240a4544025800a8033004c0068165002f008c01b400d8026000c00b80370a86003401088090eaa1ea401286a7003e29e451380650032002449a8387121625dc183801d2076028c43f401f801a00dc2a18027003e117400c801b125602cc4724027883a00da012c037083a268a00fc51f006d005e01b8543001a0084403901d002e007c4d840178006005c00d8019006e150c006802110121ea4353802514f224d4479824107e61704183800b223e027453a86331411009601b8543001a0084403901d003f10cc2f74017806e150c0068021100e407422980652082005a00ac529003e0052011c41d08b900865c380128017002c4b540178e8e2762009c003009201a2008cfed04550036003885a80170e1c0044003804a15a4001800b003200aa005c00300a218c401285690016006c009400b8006003401e8051004a071c02180110016001c1c484d5201a005a008c61d0006013c01c8046801b000c0288631004a15a429383570025000e013805d0032001c1ab801b014e496c4058745000624d44798bcb1411000e2a7800700360064053925b10161a6c012800b00ba18b40e3861b07f2087401a8003001a0044113824e801b195c3488023001a1faa008c003000e006c00c80a7004a15a4008925b10121ea43aa88cd11ba208440e88d708522294217829305be176c2ec80208023000c30d800700360064053925b10121ea440587b70d36004422d80930e3e00cc19589168023000c003801b0032029c92d88090f521d5401285690bb6176400882b700660af4417882b01aa245a010c0211ff1004600d8019014e176c30d800724b620243d4869b004a002c1c481c70ad2107c008891710a221347ca818b1699004600d8019014e001c92d88090f52202c34d802500160e2431686c1038e15a4008892a806b0fe430d80a724b620243d4880b0f6e1a6c1c4862d0d82071c2b4892f11d626ac15b871f01663e5432b80108053015c1268fdb0069009e20f845c803f091408a8443120e1234907930902c600a40af86b900061b240479211004e114401f80050076137c06c881b015a007a01fc11518b9005e00b803e80bb005c02e406d802e01c2035c017010900b600b802c80d3005c0634067802e0dca032c0170ee9018e00b84b280c3005c065405f802e13e202dc0170701015600b856080a3005c4ab404f802e27c2023c017143d010e00b8902807b005c53e4037802e00f44f08019127626d40038a8f0fce00dc541854f205a202c40487c50f9e1d54545801b246a010c47a8a8712fa1e3c03682df06560a4c2e08a010832294201bc03714dd010e0508760807b005c54789b501d22a2a01dc0170ac900de00b87611516131c3b2403580e60152019c909056e235a018c0ab015a02ea017c17302e211f401740278b0a009a017c04d02920602015c0170152004e00b89f113960d9c1718a8f0056004c53e861b10962aac295800309b61a844cb832b005e0c8418f81190236036c07f80330062255c01c8a1e8067265c34889cb06560b8c48180e105fe1c82018c28703ee272c5558003132e0cac3508a8f038e14ac30d825f153a02049038887245a0e943fc81d9042e052c961898f137e06fa017c003132e1d643fd802e8057005c53489cb00561d643fd884b1556000c4cb802fa40e2a72015c9f113960d9c4258aab00060a4c4cb40178dd6005a014c02f01c5009621387e680330de4004401780a2109c499400f87fe05cc63f8c25032e30fa000c00f00120de400b928b000235142378025191900060048387002e00a41bc928b001e0e2400085bd1d0203ac0628e3702ea4b2479d806b05a63cda000c009070e005c01483792516003c365833d0056044c00c920503061b6426a800100623882000c22501a200c400088d7006a098436b8e25012244cc0f6403193061c743b9835e803300240078387002e0de494580290056044c19e80190062235c13088c7223e00cc0c9849319c100ce06b8908806336e4668849301ca0abc298924b1195006600c80168057069c746906f02ea4b240688f531e9e15e4169402980120de4945800f00b604b401482f70032069a014c00f00120de4945805b1a8a00960c68d310033400c03d846c802f00241c3800f07120de40bf8017112600640968c13004a35ac6bb808b05ea356c88f8d50804b0bdc17d8f171da6022c88f8ef680330024007837911ae24240c4851b02fe05940038029132e02cc4bb4017801e00241c48387002e140c2de806904ca235a00bc00f02fe01e4004400f871600260058029017a002c0048029001e005c1ca90d700fa4574864401780122d2c007800b001200a41ca90d700f9)) (q (ReplayFast.packedGroup 2 0xc45983870716001c002851b139a05cc241817d001e2434141820d0172000c442807707b63932006c00723520e2c03084eb005e01348da86d8800300dc0038067001a0044009800100be016418e81b509921da403540138026004401b800700ce00241c5895b1d2e44a48da877e8027000c01b800700ce) (q (ReplayFast.packedGroup 1 0x12400b80010012001c1c5802d00c612ec01d848e8003002c0018009070e0e2c0038067000204448d48127000a018400682b1005e0f9402286d8800b) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30085 : (runProg 6 (evenMask 217) (s30085,get4 s30085 0) p30085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h38 h40 h62 h64 h78 h91 h94 h96 h102 h103 h114 h124 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30085 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R (R (R Z5723 u62 62) u103 103) u126 126),Z940,Z940⟩,⟨(R u117 Z1917 117),Z6716,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z7262,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4624,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1126 u94 94),(R Z5839 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2179,Z6884,Z2179,Z2179⟩,⟨(R u121 Z2941 121),Z7431,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5190 u62 62) u124 124) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1312,Z6142,Z1312,Z1312⟩,⟨Z2320,Z7002,Z2320,Z2320⟩,⟨Z3351,Z7601,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z700 78),(R Z5404 u114 114),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6406,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2481,(R Z7135 u94 94),Z2481,Z2481⟩,⟨Z3645,Z7801,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z5754,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u40 Z2038 40),Z6755,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u53 Z2760 53),Z7304,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4680 u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1163,Z1163⟩,⟨Z2215,Z6910,Z2215,Z2215⟩,⟨(R u57 Z3003 57),Z7458,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,(R (R Z5233 u62 62) u126 126),Z517,Z517⟩,⟨Z1364,Z6218,Z1364,Z1364⟩,⟨(R u38 Z2353 38),Z7041,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3422,(R Z7647 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5456 u91 91) u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1700 65),Z6484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z7183,Z2581,Z2581⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4305 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5783 u124 124),Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z6790,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2836 117),(R Z7353 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z334,(R (R (R Z4723 u62 62) u124 124) u126 126),Z334,Z334⟩,⟨Z1205,Z6002,Z1205,Z1205⟩,⟨Z2241,Z6933,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7501,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5299 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1455,Z6280,Z1455,Z1455⟩,⟨(R u15 Z2410 15),Z7074,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3531,(R Z7693 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5502 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1793,(R Z6556 u94 94),Z1793,Z1793⟩,⟨Z2666,Z7206,Z2666,Z2666⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4552 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,(R (R Z5809 u62 62) u126 126),Z1087,Z1087⟩,⟨Z2151,Z6831,Z2151,Z2151⟩,⟨(R u57 Z2925 57),Z7407,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z384 u104 104),Z5114,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1242 57),Z6066,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,Z6968,Z2273,Z2273⟩,⟨(R u128 Z3246 128),Z7536,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5338 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6338,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R Z2450 u79 79),(R Z7108 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3586,(R Z7739 u94 94),Z3586,Z3586⟩⟩,⟨⟨Z885,(R (R Z5570 u62 62) u126 126),Z885,Z885⟩,⟨(R u40 (R u4 Z1837 4) 40),Z6634,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7235,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R (R Z5730 u62 62) u103 103) u126 126),Z956,Z956⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6728,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u117 Z2744 117),Z7275,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,(R Z4651 u114 114),Z175,Z175⟩,⟨Z1134,(R (R Z5848 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2185,Z6892,Z2185,Z2185⟩,⟨(R u121 Z2945 121),Z7439,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5206 u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1334,Z6160,Z1334,Z1334⟩,⟨Z2325,Z7007,Z2325,Z2325⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5408,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6422,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2492 128),Z7155,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3677,Z7825,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4228,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z5768 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6762,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2806,Z7323,Z2806,Z2806⟩⟩,⟨⟨(R Z249 u14 14),Z4696,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,(R (R Z5871 u62 62) u126 126),Z1176,Z1176⟩,⟨Z2222,Z6915,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z7466,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5265 u103 103) u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1396,Z6226,Z1396,Z1396⟩,⟨(R u78 Z2381 78),Z7050,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3470,Z7655,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5470 u91 91) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1726,Z6502,Z1726,Z1726⟩,⟨Z2623,Z7189,Z2623,Z2623⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4312,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5788 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2121 121),Z6797,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z7367,Z2859,Z2859⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z5058 u91 91),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1212,Z6020,Z1212,Z1212⟩,⟨Z2248,Z6937,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7510,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z5303,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z6294,Z1472,Z1472⟩,⟨(R u15 Z2414 15),Z7083,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3546,Z7702,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5507 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u103 103),Z6570,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2671,Z7218,Z2671,Z2671⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4573,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5816 u62 62) u126 126),Z1098,Z1098⟩,⟨Z2162,(R Z6839 u94 94),Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z7412,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5154 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z6086,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u124 124),Z6978,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7562,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z651 u79 79),Z5375,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,Z6354,Z1566,Z1566⟩,⟨Z2454,Z7114,Z2454,Z2454⟩,⟨Z3594,(R Z7759 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z895,(R (R Z5579 u62 62) u126 126),Z895,Z895⟩,⟨(R u68 Z1854 68),Z6646,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z7243,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4127,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z5737 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u38 Z1949 38),Z6736,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2749 117),Z7287,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4665 u62 62) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z5853 u114 114),Z1151,Z1151⟩,⟨Z2189,Z6901,Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z7444 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z5213 u91 91),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1338,Z6178,Z1338,Z1338⟩,⟨Z2342,Z7028,Z2342,Z2342⟩,⟨Z3376,(R Z7633 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5413 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6442,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2502 u104 104),Z7167,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4250,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5773,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2086 57),Z6776,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2810 53),(R Z7333 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,Z4706,Z281,Z281⟩,⟨Z1180,Z5974,Z1180,Z1180⟩,⟨Z2233,Z6921,Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z7479,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5283 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),Z6250,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2402,Z7065,Z2402,Z2402⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z5486 u62 62) u91 91) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6524,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2647,Z7193,Z2647,Z2647⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5800 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2128 121),Z6816,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),Z7389,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z351 4),Z5079,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1219 96),Z6038,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2259,Z6943,Z2259,Z2259⟩,⟨(R Z3233 u64 64),Z7518,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5308 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1495 u94 94),Z6306,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2418,Z7092,Z2418,Z2418⟩,⟨Z3563,Z7725,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R Z5538 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z6592,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z7223,Z2678,Z2678⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4584 u62 62) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,Z5822,Z1108,Z1108⟩,⟨Z2167,(R Z6846 u94 94),Z2167,Z2167⟩,⟨(R u121 Z2933 121),Z7420,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5163 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z6110,Z1288,Z1288⟩,⟨(R Z2293 u124 124),Z6984,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3317,Z7575,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5388 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1570 15),Z6370,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u40 Z2459 40),Z7120,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3601,(R Z7766 u94 94),Z3601,Z3601⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5586 u62 62) u126 126),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1865 u104 104),Z6680,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2729 53),(R Z7248 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1990,Z6746,Z1990,Z1990⟩,⟨(R u53 Z2754 53),Z7296,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4675 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R (R (R (R Z5860 u62 62) u114 114) u124 124) u126 126),Z1156,Z1156⟩,⟨Z2198,Z6905,Z2198,Z2198⟩,⟨Z2999,(R Z7451 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z493,(R Z5221 u91 91),Z493,Z493⟩,⟨Z1347,(R Z6196 u94 94),Z1347,Z1347⟩,⟨Z2347,Z7034,Z2347,Z2347⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5420 u91 91) u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),Z6462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7177,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4275,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5777 u62 62) u114 114) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2095 57),Z6784,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),Z7341,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4715 u62 62) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1189,Z5986,Z1189,Z1189⟩,⟨Z2237,Z6928,Z2237,Z2237⟩,⟨(R Z3073 u64 64),Z7484,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z5294,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z6262,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2406,Z7070,Z2406,Z2406⟩,⟨Z3501,Z7680,Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R (R (R Z5497 u62 62) u91 91) u114 114) u126 126),Z758,Z758⟩,⟨Z1782,(R Z6538 u94 94),Z1782,Z1782⟩,⟨Z2661,Z7199,Z2661,Z2661⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4528 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R (R Z5804 u114 114) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2140,Z6825,Z2140,Z2140⟩,⟨(R u57 Z2917 57),Z7399,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),Z5087,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),Z6053,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2268,Z6957,Z2268,Z2268⟩,⟨(R u128 Z3242 128),(R Z7527 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z599,(R (R (R Z5325 u62 62) u91 91) u126 126),Z599,Z599⟩,⟨Z1499,Z6322,Z1499,Z1499⟩,⟨Z2428,Z7098,Z2428,Z2428⟩,⟨Z3579,(R Z7733 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z864,(R (R Z5549 u62 62) u126 126),Z864,Z864⟩,⟨(R u40 (R u4 Z1831 4) 40),Z6614,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨Z2683,(R Z7228 u94 94),Z2683,Z2683⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4608,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1121,Z1121⟩,⟨Z2175,Z6861,Z2175,Z2175⟩,⟨(R u121 Z2937 121),Z7425,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5183,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z6126,Z1302,Z1302⟩,⟨Z2313,(R Z6997 u94 94),Z2313,Z2313⟩,⟨Z3335,Z7586,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z691 78),Z5398,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1581 96),Z6390,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2467,Z7126,Z2467,Z2467⟩,⟨Z3620,Z7788,Z3620,Z3620⟩⟩,⟨⟨Z922,(R Z5716 u103 103),Z922,Z922⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6694,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2736 53),(R Z7255 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R Z5724 u103 103),Z941,Z941⟩,⟨(R (R Z1919 u102 102) u103 103),Z6719,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2741 117),Z7263,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4642 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5841 u62 62) u114 114) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z6885,Z2180,Z2180⟩,⟨(R u121 Z2942 121),Z7432,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5192 u62 62) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,Z6150,Z1316,Z1316⟩,⟨Z2321,Z7004,Z2321,Z2321⟩,⟨Z3352,Z7602,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5405 u114 114) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1637 96),(R Z6410 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2483 128),Z7142,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3651,Z7810,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4186,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R (R Z5759 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6756,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7305,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4685 u62 62) u114 114) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R Z5867 u124 124),Z1165,Z1165⟩,⟨Z2216,Z6912,Z2216,Z2216⟩,⟨(R u57 Z3010 57),Z7459,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z523,Z5234,Z523,Z523⟩,⟨Z1366,Z6220,Z1366,Z1366⟩,⟨(R u38 Z2359 38),Z7042,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3424,(R Z7648 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1706,Z6486,Z1706,Z1706⟩,⟨Z2582,Z7184,Z2582,Z2582⟩,Z3727⟩⟩,⟨⟨⟨Z88,(R (R Z4306 u62 62) u126 126),Z88,Z88⟩,⟨(R u53 Z1027 53),(R (R Z5784 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2115 121),Z6791,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2843 117),(R Z7359 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4730 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),Z6010,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,Z6934,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7502 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5300 u114 114) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z6282,Z1469,Z1469⟩,⟨(R u15 Z2411 15),Z7077,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3538,(R Z7694 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1794,(R Z6558 u94 94),Z1794,Z1794⟩,⟨Z2667,Z7212,Z2667,Z2667⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4556,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5812 u62 62) u126 126),Z1088,Z1088⟩,⟨Z2154,Z6835,Z2154,Z2154⟩,⟨(R u57 Z2926 57),Z7408,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R Z5141 u103 103),Z387,Z387⟩,⟨(R u57 Z1248 57),Z6070,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2275,(R Z6972 u94 94),Z2275,Z2275⟩,⟨(R u128 Z3247 128),Z7537,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z634 78),Z5339,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z6340,Z1553,Z1553⟩,⟨(R (R Z2451 u79 79) u103 103),Z7109,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3589,(R Z7744 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z887,Z5571,Z887,Z887⟩,⟨(R u4 Z1838 4),Z6638,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2715 u114 114),Z7236,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z5731 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6729,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u117 Z2745 117),Z7276,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4652 u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1135,Z1135⟩,⟨Z2186,Z6893,Z2186,Z2186⟩,⟨Z2946,Z7440,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z473 78),Z5207,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1335 u94 94),Z6162,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2330,Z7014,Z2330,Z2330⟩,⟨Z3359,Z7616,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z706 15),(R Z5409 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6430,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2493,Z7156,Z2493,Z2493⟩,⟨Z3684,Z7827,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4245 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z5769,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z2047 40),Z6764,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u53 Z2807 53),Z7329,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4701 u62 62) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1177,Z1177⟩,⟨Z2224,Z6917,Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z7469,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z5266 u62 62) u103 103) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1398,Z6234,Z1398,Z1398⟩,⟨(R u78 Z2387 78),Z7051,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3471,Z7656,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5471 u62 62) u91 91) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u38 Z1729 38),Z6506,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2634,Z7190,Z2634,Z2634⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4344 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z5789,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2123 121),Z6798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u40 Z2878 40),Z7368,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u4 Z345 4),Z5059,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),Z6022,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2253,Z6939,Z2253,Z2253⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7512 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5304 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,Z6298,Z1473,Z1473⟩,⟨Z2415,Z7086,Z2415,Z2415⟩,⟨Z3547,Z7703,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5508 u62 62) u91 91) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z6581,Z1815,Z1815⟩,⟨Z2672,Z7219,Z2672,Z2672⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4575,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,(R Z5817 u114 114),Z1099,Z1099⟩,⟨Z2163,(R Z6840 u94 94),Z2163,Z2163⟩,⟨(R u121 Z2930 121),Z7416,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5155 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z6090,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2290,Z6979,Z2290,Z2290⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7567,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u78 Z679 78),(R Z5376 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u15 Z1567 15),Z6358,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2455,Z7115,Z2455,Z2455⟩,⟨Z3595,(R Z7760 u94 94),Z3595,Z3595⟩⟩,⟨⟨Z901,(R (R Z5582 u62 62) u126 126),Z901,Z901⟩,⟨(R u68 Z1859 68),Z6674,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z7244,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4135,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5741 u62 62) u103 103) u114 114) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1982 40),Z6737,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2750 117),Z7288,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4666 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5854 u114 114) u124 124),Z1153,Z1153⟩,⟨Z2193,Z6902,Z2193,Z2193⟩,⟨(R u57 Z2954 57),(R Z7448 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z482,(R Z5215 u91 91),Z482,Z482⟩,⟨(R Z1339 u94 94),Z6182,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2344,Z7029,Z2344,Z2344⟩,⟨Z3378,Z7634,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6450,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7168,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4252,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5774 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2089 57),Z6780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2817 53),Z7334,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4708,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1181,Z5978,Z1181,Z1181⟩,⟨Z2234,Z6923,Z2234,Z2234⟩,⟨(R (R Z3050 u91 91) u124 124),Z7480,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z5285,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),(R Z6254 u94 94),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2403,Z7066,Z2403,Z2403⟩,⟨Z3493,Z7670,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z5489 u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u114 114),Z6526,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2648,Z7194,Z2648,Z2648⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4368 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z5801,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2136,(R Z6819 u94 94),Z2136,Z2136⟩,⟨(R u128 Z2903 128),Z7392,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z5080,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u96 Z1222 96),Z6042,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2264,Z6944,Z2264,Z2264⟩,⟨(R Z3234 u64 64),Z7519,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1496 u94 94),(R Z6310 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u15 Z2419 15),Z7093,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3566,Z7727,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z6594,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2679,Z7224,Z2679,Z2679⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4596,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R (R (R Z5826 u62 62) u114 114) u126 126),Z1114,Z1114⟩,⟨Z2169,Z6851,Z2169,Z2169⟩,⟨(R u121 Z2934 121),Z7421,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5170 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1289,Z6114,Z1289,Z1289⟩,⟨(R Z2294 u124 124),Z6989,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3319,Z7576,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z685 78),Z5390,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1571,Z6374,Z1571,Z1571⟩,⟨Z2461,Z7123,Z2461,Z2461⟩,⟨Z3603,Z7778,Z3603,Z3603⟩⟩,⟨⟨(R Z915 u114 114),(R Z5708 u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,Z6682,Z1871,Z1871⟩,⟨(R u53 Z2731 53),(R Z7249 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4175,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2003,Z6748,Z2003,Z2003⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z7297 u94 94),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4676 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R (R Z5861 u114 114) u124 124),Z1158,Z1158⟩,⟨Z2207,Z6906,Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z7453,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z5224 u103 103),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1349,Z6202,Z1349,Z1349⟩,⟨Z2348,Z7037,Z2348,Z2348⟩,⟨Z3417,(R Z7643 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z714 15),(R Z5424 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1689 65),Z6474,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7178 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4283,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5779,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2100 57),Z6785,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2822 53),Z7344,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4716 u62 62) u126 126),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1195,(R Z5990 u94 94),Z1195,Z1195⟩,⟨Z2238,Z6929,Z2238,Z2238⟩,⟨(R Z3074 u64 64),Z7486,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5296 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6266,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2407,Z7071,Z2407,Z2407⟩,⟨Z3506,Z7682,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5498 u91 91) u114 114),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1787,(R Z6542 u94 94),Z1787,Z1787⟩,⟨Z2662,Z7200,Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5805 u62 62) u114 114) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2145,Z6826,Z2145,Z2145⟩,⟨(R u57 Z2920 57),Z7400,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5095 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1231,Z6054,Z1231,Z1231⟩,⟨Z2269,Z6962,Z2269,Z2269⟩,⟨(R u128 Z3243 128),(R Z7528 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5326 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1505,Z6330,Z1505,Z1505⟩,⟨Z2439,Z7104,Z2439,Z2439⟩,⟨Z3581,(R Z7736 u94 94),Z3581,Z3581⟩⟩,⟨⟨Z869,(R (R Z5557 u62 62) u126 126),Z869,Z869⟩,⟨(R u4 Z1833 4),Z6618,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,Z7229,Z2684,Z2684⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4612 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1123 u94 94),(R Z5836 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2176,Z6866,Z2176,Z2176⟩,⟨(R u121 Z2938 121),Z7426,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5184 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,(R Z6130 u94 94),Z1305,Z1305⟩,⟨Z2316,(R Z6998 u94 94),Z2316,Z2316⟩,⟨Z3337,(R Z7593 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z693 78),Z5399,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1583 96),Z6392,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u40 Z2469 40),(R Z7128 u94 94),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3637,Z7789,Z3637,Z3637⟩⟩,⟨⟨Z928,(R Z5717 u103 103),Z928,Z928⟩,⟨(R u53 (R u38 Z1881 38) 53),Z6702,(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨(R u117 Z2737 117),Z7257,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z942,(R Z5725 u103 103),Z942,Z942⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6720,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u117 Z2742 117),Z7268,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4644 u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1128 u94 94),Z5843,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,Z6886,Z2183,Z2183⟩,⟨(R u121 Z2943 121),(R Z7434 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R Z5193 u91 91),Z464,Z464⟩,⟨Z1328,Z6154,Z1328,Z1328⟩,⟨Z2322,Z7005,Z2322,Z2322⟩,⟨Z3353,Z7603,Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5406 u62 62) u114 114) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1638 96),Z6414,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2486 128),Z7143,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3671,Z7812,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z5760,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6760,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u117 Z2783 117),Z7317,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,(R (R (R Z4686 u62 62) u114 114) u126 126),Z225,Z225⟩,⟨Z1167,(R (R Z5868 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2220,Z6913,Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z7461,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5261 u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1367,Z6222,Z1367,Z1367⟩,⟨Z2375,Z7044,Z2375,Z2375⟩,⟨Z3430,(R Z7649 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5463 u91 91) u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1712,(R Z6494 u94 94),Z1712,Z1712⟩,⟨Z2585,Z7185,Z2585,Z2585⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4307 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2845 117),Z7362,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4731 u62 62) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),Z6014,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2243,Z6935,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7503,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5301 u62 62) u114 114) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z6284,Z1470,Z1470⟩,⟨Z2412,Z7079,Z2412,Z2412⟩,⟨Z3540,(R Z7695 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z799 78),(R Z5505 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1805,(R Z6560 u94 94),Z1805,Z1805⟩,⟨Z2668,Z7213,Z2668,Z2668⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4563,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1090,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1090,Z1090⟩,⟨Z2157,Z6836,Z2157,Z2157⟩,⟨(R u57 Z2927 57),Z7409,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z6074,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2279,Z6973,Z2279,Z2279⟩,⟨Z3263,Z7549,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z635 78),(R Z5366 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1564,Z6342,Z1564,Z1564⟩,⟨(R (R Z2452 u79 79) u103 103),Z7110,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3591,(R Z7745 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z888,(R (R (R Z5575 u62 62) u114 114) u126 126),Z888,Z888⟩,⟨(R u68 Z1848 68),Z6642,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7238 u94 94),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R (R Z5732 u103 103) u114 114),Z966,Z966⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6733,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u117 Z2747 117),Z7284,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4656,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R Z5851 u124 124),Z1137,Z1137⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,⟨(R u57 Z2948 57),Z7441,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z476,(R Z5208 u91 91),Z476,Z476⟩,⟨(R Z1336 u94 94),Z6170,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,Z7017,Z2334,Z2334⟩,⟨Z3373,Z7627,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z707 15),Z5411,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),Z6434,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2496 128),Z7164,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3691,Z7843,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4246 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z5770,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z2055 40),Z6767,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u53 Z2808 53),Z7330,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4702 u62 62) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1178,Z5958,Z1178,Z1178⟩,⟨Z2225,Z6919,Z2225,Z2225⟩,⟨(R u121 Z3036 121),Z7471,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R Z5267 u103 103),Z546,Z546⟩,⟨Z1403,Z6238,Z1403,Z1403⟩,⟨(R (R Z2395 u102 102) u126 126),Z7053,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3472,Z7657,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1736,Z6514,Z1736,Z1736⟩,⟨Z2635,Z7191,Z2635,Z2635⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5794 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2125 121),Z6803,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),Z7374,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5071 u62 62) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),Z6030,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2254,Z6941,Z2254,Z2254⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5305 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,Z6301,Z1485,Z1485⟩,⟨(R u15 Z2416 15),Z7087,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3548,Z7708,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),(R Z5534 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),Z6582,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2673,Z7220,Z2673,Z2673⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4581 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z5818,Z1103,Z1103⟩,⟨Z2164,(R Z6844 u94 94),Z2164,Z2164⟩,⟨(R u121 Z2931 121),Z7418,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5158,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6092,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u124 124),Z6980,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7568 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5380 u62 62) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1568,(R Z6362 u94 94),Z1568,Z1568⟩,⟨(R u40 Z2456 40),Z7116,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3596,(R Z7761 u94 94),Z3596,Z3596⟩⟩,⟨⟨Z911,(R (R (R Z5584 u62 62) u124 124) u126 126),Z911,Z911⟩,⟨(R u68 Z1860 68),Z6676,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z7245,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4159,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5743 u103 103),Z970,Z970⟩,⟨(R u40 Z1984 40),Z6740,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2751 117),Z7290,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4668 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R (R (R Z5855 u62 62) u114 114) u126 126),Z1154,Z1154⟩,⟨Z2194,Z6903,Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R Z7449 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z5219 u91 91) u124 124),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1340 u94 94),Z6190,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2345,Z7031,Z2345,Z2345⟩,⟨Z3412,Z7638,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z711 15),(R Z5416 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6454 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7173,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4256 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5775 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2091 57),Z6781,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2819 53),Z7338,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4713 u62 62) u126 126),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1182,Z5982,Z1182,Z1182⟩,⟨Z2235,Z6924,Z2235,Z2235⟩,⟨Z3060,Z7481,Z3060,Z3060⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5290 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),(R Z6256 u94 94),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2404,Z7068,Z2404,Z2404⟩,⟨Z3495,Z7678,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6534 u94 94),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2649,Z7197,Z2649,Z2649⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4414 u62 62) u126 126),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1064 117),(R Z5802 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2137,Z6820,Z2137,Z2137⟩,⟨(R Z2908 u104 104),Z7395,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z5084,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u96 Z1223 96),Z6046,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2266,Z6950,Z2266,Z2266⟩,⟨(R Z3235 u64 64),Z7520,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5311 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1497 u94 94),Z6314,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2420 15),Z7095,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3575,Z7728,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R Z5541 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z6602,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z7225,Z2680,Z2680⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4600 u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R (R Z5830 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2173,Z6853,Z2173,Z2173⟩,⟨(R u121 Z2935 121),Z7423,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5176 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,Z6118,Z1299,Z1299⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,⟨Z3321,Z7584,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z687 78),Z5392,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u15 Z1572 15),Z6382,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u40 Z2463 40),Z7124,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3604,Z7779,Z3604,Z3604⟩⟩,⟨⟨(R Z916 u114 114),(R Z5710 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6690,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2732 53),(R Z7250 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4181 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R Z5751 u103 103) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6749,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u53 Z2757 53),Z7298,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4677 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R (R Z5862 u62 62) u114 114) u126 126),Z1160,Z1160⟩,⟨Z2210,(R Z6907 u94 94),Z2210,Z2210⟩,⟨(R u57 Z3001 57),Z7456,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z505 15),Z5228,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1358,Z6206,Z1358,Z1358⟩,⟨Z2349,Z7038,Z2349,Z2349⟩,⟨Z3418,(R Z7644 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1692 65),Z6478,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,Z7179,Z2573,Z2573⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4292 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5780 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2102 57),Z6786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2833 117),Z7350,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4721 u62 62) u124 124) u126 126),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1198,Z5994,Z1198,Z1198⟩,⟨Z2239,Z6930,Z2239,Z2239⟩,⟨(R Z3075 u64 64),Z7492,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z5297,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z6274,Z1447,Z1447⟩,⟨(R u15 Z2408 15),(R Z7072 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3527,(R Z7688 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5500 u91 91) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,(R Z6550 u94 94),Z1789,Z1789⟩,⟨Z2663,Z7204,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1070,Z5807,Z1070,Z1070⟩,⟨Z2147,Z6827,Z2147,Z2147⟩,⟨(R u57 Z2921 57),(R Z7401 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,Z6058,Z1235,Z1235⟩,⟨Z2270,Z6964,Z2270,Z2270⟩,⟨(R u128 Z3244 128),(R Z7529 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z631 78),Z5331,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6334,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2448 u103 103),Z7105,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3583,(R Z7737 u94 94),Z3583,Z3583⟩⟩,⟨⟨Z879,(R (R Z5564 u62 62) u126 126),Z879,Z879⟩,⟨(R u4 Z1834 4),Z6620,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,Z7233,Z2699,Z2699⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4614 u62 62) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1124 u94 94),(R (R Z5837 u62 62) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6875,Z2177,Z2177⟩,⟨(R u121 Z2939 121),Z7429,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z436,(R (R Z5185 u62 62) u126 126),Z436,Z436⟩,⟨Z1307,Z6134,Z1307,Z1307⟩,⟨Z2318,(R Z6999 u94 94),Z2318,Z2318⟩,⟨Z3339,(R Z7594 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5401 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1588 96),Z6394,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u40 Z2472 40),(R Z7133 u94 94),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3642,Z7791,Z3642,Z3642⟩⟩,⟨⟨Z935,(R Z5718 u103 103),Z935,Z935⟩,⟨(R u53 Z1885 53),Z6704,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z7260,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z944,(R (R Z5729 u103 103) u124 124),Z944,Z944⟩,⟨(R u38 Z1931 38),Z6722,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2743 117),Z7269,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4648,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5845 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2184,Z6889,Z2184,Z2184⟩,⟨(R u121 Z2944 121),Z7435,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z466 u14 14),Z5194,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1329,Z6158,Z1329,Z1329⟩,⟨Z2323,Z7006,Z2323,Z2323⟩,⟨Z3355,Z7609,Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5407 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6418,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2490 128),Z7150,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3675,Z7824,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4196 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z5766 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6761,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),Z7320,(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩⟩,⟨⟨Z228,(R (R (R Z4688 u62 62) u114 114) u126 126),Z228,Z228⟩,⟨Z1172,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1172,Z1172⟩,⟨Z2221,Z6914,Z2221,Z2221⟩,⟨(R u57 Z3012 57),Z7464,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z5263 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,Z6224,Z1394,Z1394⟩,⟨(R u78 Z2378 78),Z7048,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3465,(R Z7650 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z720 15),(R Z5466 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u38 Z1724 38),Z6498,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2613,Z7186,Z2613,Z2613⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4309,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5787 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2119 121),(R Z6796 u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2847 117),Z7365,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4732 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),Z6018,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2245,(R Z6936 u94 94),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7509,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5302 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z6286,Z1471,Z1471⟩,⟨Z2413,Z7080,Z2413,Z2413⟩,⟨Z3543,Z7701,Z3543,Z3543⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1813 u103 103),(R Z6562 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2669,Z7215,Z2669,Z2669⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4564,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R Z5815 u124 124),Z1093,Z1093⟩,⟨Z2161,Z6837,Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z7411,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5148,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z6082,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2281,Z6977,Z2281,Z2281⟩,⟨(R u128 Z3298 128),Z7558,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z645,(R (R (R Z5371 u62 62) u103 103) u126 126),Z645,Z645⟩,⟨(R u15 Z1565 15),Z6350,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7113,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3593,(R Z7746 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z891,(R Z5576 u114 114),Z891,Z891⟩,⟨(R u68 Z1853 68),Z6644,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),Z7239,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5736 u62 62) u103 103) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u38 Z1942 38),Z6734,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2748 117),Z7285,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4660,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R (R Z5852 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2188,Z6899,Z2188,Z2188⟩,⟨(R u57 Z2949 57),Z7442,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z5211 u91 91) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1337 u94 94),Z6174,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z7020,Z2336,Z2336⟩,⟨Z3375,Z7628,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z708 15),(R Z5412 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6440,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2499 128),Z7165,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3706,Z7844,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4247 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R (R Z5772 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2083,Z6770,Z2083,Z2083⟩,⟨(R u53 Z2809 53),Z7332,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4704 u62 62) u126 126),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1179,Z5970,Z1179,Z1179⟩,⟨Z2230,Z6920,Z2230,Z2230⟩,⟨(R u121 Z3037 121),Z7472,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5275 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,Z6242,Z1404,Z1404⟩,⟨Z2401,Z7056,Z2401,Z2401⟩,⟨Z3489,Z7658,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5485 u91 91) u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1740,Z6518,Z1740,Z1740⟩,⟨Z2639,(R Z7192 u94 94),Z2639,Z2639⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),Z5795,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2126 121),Z6815,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2894 128),Z7375,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z5072,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u96 Z1217 96),Z6034,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2256,Z6942,Z2256,Z2256⟩,⟨(R Z3232 u64 64),Z7514,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z5306,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,Z6302,Z1490,Z1490⟩,⟨(R u15 Z2417 15),Z7091,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3550,Z7724,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R Z5535 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6586,Z1818,Z1818⟩,⟨Z2677,Z7222,Z2677,Z2677⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4582 u62 62) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R (R Z5821 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2166,(R Z6845 u94 94),Z2166,Z2166⟩,⟨(R u121 Z2932 121),Z7419,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5162 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z6094,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2292 u124 124),Z6983,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),Z7574,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u78 Z682 78),Z5382,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1569 15),Z6366,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2458,Z7119,Z2458,Z2458⟩,⟨Z3598,(R Z7763 u94 94),Z3598,Z3598⟩⟩,⟨⟨(R Z913 u114 114),(R Z5585 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1864 68),Z6678,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z7246,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4171,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u40 Z1986 40),Z6745,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u117 Z2752 117),Z7295,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4672,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R (R (R Z5858 u62 62) u114 114) u126 126),Z1155,Z1155⟩,⟨Z2196,Z6904,Z2196,Z2196⟩,⟨(R u121 Z2982 121),(R Z7450 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z490,(R (R (R Z5220 u62 62) u91 91) u126 126),Z490,Z490⟩,⟨Z1346,(R Z6194 u94 94),Z1346,Z1346⟩,⟨Z2346,Z7032,Z2346,Z2346⟩,⟨Z3413,Z7640,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5417 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1659,(R Z6456 u94 94),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7176,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4259,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5776 u114 114) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2093 57),Z6782,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2820 53),Z7340,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4714 u62 62) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1186,Z5985,Z1186,Z1186⟩,⟨Z2236,Z6927,Z2236,Z2236⟩,⟨Z3072,Z7483,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z557 4),Z5291,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),Z6258,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2405 15),Z7069,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3498,Z7679,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z731 15),(R Z5493 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z6536 u94 94),Z1765,Z1765⟩,⟨Z2660,Z7198,Z2660,Z2660⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4524 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R Z5803 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2138,Z6821,Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z7398,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5086 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),Z6050,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,Z6956,Z2267,Z2267⟩,⟨Z3237,(R Z7522 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z595,(R (R Z5312 u62 62) u126 126),Z595,Z595⟩,⟨(R Z1498 u94 94),Z6318,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2421 15),Z7096,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3577,Z7730,Z3577,Z3577⟩⟩,⟨⟨Z859,Z5544,Z859,Z859⟩,⟨(R u4 Z1828 4),Z6610,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z7227,Z2681,Z2681⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4604,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z5833 u62 62) u126 126),Z1118,Z1118⟩,⟨Z2174,Z6860,Z2174,Z2174⟩,⟨(R u121 Z2936 121),(R Z7424 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5181 u62 62) u114 114) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,Z6122,Z1300,Z1300⟩,⟨Z2299,(R Z6992 u94 94),Z2299,Z2299⟩,⟨Z3331,Z7585,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5395 u62 62) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1573 15),Z6386,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u40 Z2465 40),Z7125,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3613,Z7787,Z3613,Z3613⟩⟩,⟨⟨Z917,(R (R (R Z5715 u62 62) u103 103) u126 126),Z917,Z917⟩,⟨(R u53 (R u38 Z1877 38) 53),Z6692,(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R u53 Z2735 53),(R Z7254 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6752,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7303,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4679 u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R (R Z5864 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2212,Z6908,Z2212,Z2212⟩,⟨(R u57 Z3002 57),Z7457,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z512 15),Z5231,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1363,Z6214,Z1363,Z1363⟩,⟨(R u38 Z2350 38),Z7040,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3420,(R Z7645 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z716 15),(R Z5430 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),Z6482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7180,Z2576,Z2576⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4296,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R (R Z5781 u62 62) u126 126),Z1018,Z1018⟩,⟨Z2105,Z6789,Z2105,Z2105⟩,⟨(R u117 Z2834 117),Z7351,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4722 u62 62) u124 124) u126 126),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),Z5998,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2240,Z6932,Z2240,Z2240⟩,⟨(R Z3077 u64 64),Z7499,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5298 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,Z6278,Z1450,Z1450⟩,⟨Z2409,Z7073,Z2409,Z2409⟩,⟨Z3530,(R Z7689 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5501 u62 62) u91 91) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1790,(R Z6554 u94 94),Z1790,Z1790⟩,⟨Z2665,(R Z7205 u94 94),Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,(R Z5808 u124 124),Z1076,Z1076⟩,⟨Z2149,Z6830,Z2149,Z2149⟩,⟨(R u57 Z2922 57),Z7402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z5101 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R Z6062 u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2272,Z6967,Z2272,Z2272⟩,⟨(R u128 Z3245 128),Z7535,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5334 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z6336,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7107,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3585,(R Z7738 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z882,Z5568,Z882,Z882⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6622,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R (R Z2713 u114 114) u124 124),Z7234,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4622,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R Z5838 u114 114),Z1125,Z1125⟩,⟨Z2178,Z6878,Z2178,Z2178⟩,⟨(R u121 Z2940 121),Z7430,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z440,(R (R Z5188 u62 62) u126 126),Z440,Z440⟩,⟨Z1311,Z6138,Z1311,Z1311⟩,⟨Z2319,Z7001,Z2319,Z2319⟩,⟨Z3341,(R Z7595 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5403 u114 114),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1594,Z6402,Z1594,Z1594⟩,⟨(R Z2477 u64 64),(R Z7134 u94 94),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,Z7792,Z3644,Z3644⟩⟩,⟨⟨Z938,(R Z5721 u103 103),Z938,Z938⟩,⟨(R u117 Z1914 117),Z6714,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z7261,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30085 ok30085)
