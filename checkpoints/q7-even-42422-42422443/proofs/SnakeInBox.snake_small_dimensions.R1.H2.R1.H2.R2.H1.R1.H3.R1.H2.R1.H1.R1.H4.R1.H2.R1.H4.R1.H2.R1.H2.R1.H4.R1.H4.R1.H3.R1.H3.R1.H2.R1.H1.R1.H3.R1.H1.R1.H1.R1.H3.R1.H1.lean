import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 12080889908) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672815) (lf 1117012562409111630) (lf 69823216672815) (lf 69823216672815)) (node (lf 893027) (lf 936852087592419364) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3506539) (lf 1646761) (lf 1646761)) (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 855787289937690684) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 1153040264211398712) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 11678031918) (lf 5570256915) (lf 5570256915)) (node (lf 105015105872015) (lf 102261024309302) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 1153011674090078222) (lf 48934106488855) (lf 48934106488855)) (lf 1007707)) (node (node (lf 12550627475) (lf 16912523388) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 138552156323916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 1153018271696814102) (lf 1826911) (lf 1826911)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 10773132750418941878276) (lf 15436333158) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13624729795) (lf 1135043453861691476) (lf 13624729795) (lf 13624729795)) (node (lf 1663147) (lf 1153022670817132582) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 117659421818926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 17181925584) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980582645) (lf 936857586895470654) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925139) (lf 1089590) (lf 12147925139) (lf 12147925139)) (node (lf 97318524526737) (lf 7516831798) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116066455) (lf 1153029266276384782) (lf 135804116066455) (lf 135804116066455)) (lf 16980549821)) (node (node (lf 1548443) (lf 119855827861588) (lf 1548443) (lf 1548443)) (node (lf 136901614280873) (lf 16643981396) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610177982622) (lf 936836693758312474) (lf 122610177982622) (lf 122610177982622)) (lf 3162395))) (node (node (node (lf 188423) (lf 3211609) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1144031963700510806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 139646433362016) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 1153022671488221232) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318390243469) (lf 1135002771931168814) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920480632667160590) (lf 936833394283855884) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986667575) (lf 1153040265150922822) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 13691297868) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 6789122476433113088020) (lf 66526426865737) (lf 66526426865737)) (lf 9445881521099734106334)) (node (node (lf 122606352326807) (lf 1117010363385823239) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124557991190806554) (lf 15435874400) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134156258181284) (lf 6125057710773940551712) (lf 134156258181284) (lf 134156258181284)) (lf 3211559))) (node (node (node (lf 598041) (lf 3514795) (lf 598041) (lf 598041)) (node (lf 3825541157) (lf 119858310889516) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 846766896543399972) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992432) (lf 8560262124484747264048) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 119857371734106) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994343) (lf 12080234548) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 1153029266142167052) (lf 14430134467) (lf 14430134467)) (lf 141303956283609)) (node (node (lf 12416393365) (lf 14630838362) (lf 12416393365) (lf 12416393365)) (node (lf 103915996995749) (lf 9150548933142830039098) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909905947) (lf 999913476418420756) (lf 52232909905947) (lf 52232909905947)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 136347495694343) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423171021246464044) (lf 1117004865827618892) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1108016365720617126) (lf 1153029267484344352) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3293509) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 117658348077110) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 138546787385422) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007727) (lf 936857585150640164) (lf 1007727) (lf 1007727))) (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 3154468899) (lf 9298276000423524368428) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 972880880249536572) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 936857586761252924) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 981880385338818606) (lf 10403111059) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 14362001462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110882003) (lf 1153012773601722382) (lf 122610110882003) (lf 122610110882003)) (lf 2056411)) (node (node (lf 102815008776339) (lf 17046683655) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 14630469710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690001999) (lf 936852086652895254) (lf 53332690001999) (lf 53332690001999)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3457359) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 17046945918) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 9298140915524447191126) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 936853187238281254) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 11677859886) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 6493893502061884063756) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549813) (lf 1044949475510779966) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256632912558071889926) (lf 126452897726518) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97318457409680) (lf 7516880950) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076770979996205891734) (lf 1044949472289554446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902529118)) (node (node (lf 1319053) (lf 9060614228) (lf 1319053) (lf 1319053)) (node (lf 136351858458776) (lf 14362083414) (lf 136351858458776) (lf 136351858458776)) (node (lf 1585320401457315872) (lf 936845489851465754) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178785))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 139648580960352) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 846753702403866636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735143) (lf 1153024870511509552) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 1035923578652721198) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912656949392) (lf 1153009474932572172) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783975) (lf 140752388227166) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893719) (lf 638983) (lf 5972893719) (lf 5972893719)) (node (lf 31339638579221) (lf 12483166266) (lf 31339638579221) (lf 31339638579221)) (node (lf 103972048106303450790821912) (lf 936838892378947604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 9408965512754617893054)) (node (node (lf 87421577519247) (lf 1144031962157006934) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911276699) (lf 17046683744) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 7305658338692754096160) (lf 1892455) (lf 1892455)) (lf 3326247))) (node (node (node (lf 1253511) (lf 3457383) (lf 1253511) (lf 1253511)) (node (lf 7046897705) (lf 136350985551916) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 114360350171174) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 936852088934596664) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 138549069406332) (lf 14026940559) (lf 14026940559)) (node (lf 34637770743823) (lf 12080382004) (lf 34637770743823) (lf 34637770743823)) (node (lf 981902380672499858) (lf 999913475881549836) (lf 981902380672499858) (lf 981902380672499858)) (lf 141303956185305)) (node (node (lf 14564139161) (lf 1106016) (lf 14564139161) (lf 14564139161)) (node (lf 101716973625493) (lf 102262098362426) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 8559982887014198624278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529)) (node (node (lf 1318945) (lf 126452897808486) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 9371981929517390020684) (lf 12685107373) (lf 12685107373)) (node (lf 62129454243881) (lf 999913477223727136) (lf 62129454243881) (lf 62129454243881)) (lf 3227961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 801734203301724323) (lf 981886983952089146) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 139650796044446) (lf 1135043453861691470) (lf 139650796044446) (lf 139650796044446)) (node (lf 811051) (lf 6789194543922755797030) (lf 811051) (lf 811051))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 11611234467) (lf 11677384750) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 140754334220348) (lf 1679437) (lf 1679437)) (node (lf 1126035163149123762) (lf 972891881338503228) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14161240211) (lf 1116988374160179246) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 917558) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653084887) (lf 936849887092736014) (lf 135804653084887) (lf 135804653084887)) (lf 14020088513050675347516)) (node (node (lf 8043618172539877081226) (lf 8926265422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339772813353) (lf 16643981390) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 936853186164539414) (lf 69825364451415) (lf 69825364451415)) (lf 3293461))) (node (node (node (lf 172037) (lf 3424597) (lf 172037) (lf 172037)) (node (lf 12148121765) (lf 139648580960334) (lf 12148121765) (lf 12148121765)) (node (lf 11953832472922519257092) (lf 1144031961552781398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315497005) (lf 8191246172719034187814) (lf 7315497005) (lf 7315497005))) (node (node (lf 11610988683) (lf 3375485) (lf 11610988683) (lf 11610988683)) (node (lf 59927477723173) (lf 95663149400110) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480325) (lf 5682263784414951669772) (lf 15906480325) (lf 15906480325)) (node (lf 8121147495) (lf 8560289153779092930622) (lf 8121147495) (lf 8121147495))) (node (node (lf 87421443301523) (lf 12483338298) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 1117012562409111606) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1153049057485979662) (lf 53332287348821) (lf 53332287348821)) (lf 115457101795695841518534718)) (node (node (lf 1548429) (lf 138547525812308) (lf 1548429) (lf 1548429)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 1153025968546758682) (lf 811075) (lf 811075)) (lf 3293473))) (node (node (node (lf 204807) (lf 3490139) (lf 204807) (lf 204807)) (node (lf 1035923583082487942) (lf 98967589650476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 963880284776317062) (lf 846758100450377748) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735087) (lf 1153029268558086192) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908614) (lf 136348368306183) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707709976289488486564) (lf 1035923579323858990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912656949392) (lf 936845488911941644) (lf 114912656949392) (lf 114912656949392)) (lf 66527500640313)) (node (node (lf 3825475609) (lf 688135) (lf 3825475609) (lf 3825475609)) (node (lf 31339638464533) (lf 918836583800078394) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 1153018271562596372) (lf 136903762043033) (lf 136903762043033)) (lf 17249059068)) (node (node (lf 122606218076303) (lf 119855828041818) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150619963546) (lf 139653412798566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563297027211302) (lf 1153018272367902752) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408175))) (node (node (node (lf 1253509) (lf 3228009) (lf 1253509) (lf 1253509)) (node (lf 15637749927) (lf 918828889500385324) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 140749300326448) (lf 14027399365) (lf 14027399365)) (node (lf 1007735) (lf 936853188446240824) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 97318524510351) (lf 138550545711156) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544182333624451366932) (lf 1153002877996924942) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 9445854497302812360920)) (node (node (lf 1270046982567772170) (lf 917509) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9002857885867424759972) (lf 13690847308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569931) (lf 7969714098252183502870) (lf 14698569931) (lf 14698569931)) (lf 3326217)) (node (node (lf 158336117121040) (lf 139646903238768) (lf 158336117121040) (lf 158336117121040)) (node (lf 139100905971885) (lf 7516880974) (lf 139100905971885) (lf 139100905971885)) (node (lf 16712016103) (lf 1153049058693939232) (lf 16712016103) (lf 16712016103)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1294420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 138546787385428) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 8560081975002093977638) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 837765194645454894) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 118761215254616) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121131061) (lf 8191327249606954909756) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981044251920580612) (lf 98964972666932) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 62125695672361) (lf 5637783606) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 1153024868229808142) (lf 122609976631447) (lf 122609976631447)) (lf 1711436585663037500)) (node (node (lf 10403094669) (lf 138547525812302) (lf 10403094669) (lf 10403094669)) (node (lf 66524279119913) (lf 14630469716) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245099679) (lf 999913476552638486) (lf 122610245099679) (lf 122610245099679)) (lf 3227927))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 981902377114878038) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931139) (lf 1144034160576036954) (lf 13758931139) (lf 13758931139)) (node (lf 16980484301) (lf 8560262118987189125158) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 95665028448302) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435743043599) (lf 936830095748923404) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800663) (lf 140751448604740) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 981886982408585274) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 1144052852273938486) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 1153003977911222292) (lf 53332287348761) (lf 53332287348761)) (lf 141304358887615)) (node (node (lf 105014166282395) (lf 117656804655190) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576050203) (lf 14630649946) (lf 34638576050203) (lf 34638576050203)) (node (lf 16443580581) (lf 999913476821073946) (lf 16443580581) (lf 16443580581)) (lf 3227941))) (node (node (node (lf 204817) (lf 3408225) (lf 204817) (lf 204817)) (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 792721501991600160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718383) (lf 999913478297468976) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 1294469) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488437388) (lf 98963563135028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 936852085981806604) (lf 6107619411) (lf 6107619411)) (lf 141303956299993)) (node (node (lf 10805780631) (lf 14362402902) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 1135009369000886330) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117012018962432152) (lf 936852086518677524) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195139)) (node (node (lf 122608365592727) (lf 1144034161180262490) (lf 122608365592727) (lf 122608365592727)) (node (lf 33539064504365) (lf 138555109113976) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805189808295) (lf 1153024869437767712) (lf 135805189808295) (lf 135805189808295)) (lf 3260721))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 12416589993) (lf 1135001672419491884) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 882806688678707256) (lf 15638077641) (lf 15638077641)) (node (lf 811091) (lf 972891881070067768) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 94567060602924) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 9298140896832749518900) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 6493974567954688507918) (lf 1761367) (lf 1761367)) (lf 9445854497302006923448)) (node (node (lf 10671579283) (lf 16644087928) (lf 10671579283) (lf 10671579283)) (node (lf 9002857885867424645268) (lf 13690994764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794253) (lf 936839992024809494) (lf 1794253) (lf 1794253)) (lf 3260685)) (node (node (lf 10805829777) (lf 11544018988) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 1117010363385823310) (lf 1564735) (lf 1564735)) (node (lf 16712016073) (lf 8560081973902582349860) (lf 16712016073) (lf 16712016073)) (lf 3244349))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 1294390) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1432213954964701230) (lf 1135026961187029070) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 893003) (lf 1153024869706203172) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 9298140892434703007788) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 882808887701962812) (lf 6107553867) (lf 6107553867)) (node (lf 2056437) (lf 936853188714676284) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 11678048302) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 13690830902) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641372183) (lf 6936723447322287325198) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 12550627467) (lf 16912539772) (lf 12550627467) (lf 12550627467)) (node (lf 34638307680279) (lf 139651667968076) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034775) (lf 936849887629606934) (lf 53332690034775) (lf 53332690034775)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 99517145063587) (lf 1294448) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1144052852273938516) (lf 14161600707) (lf 14161600707)) (node (lf 1126030764565676202) (lf 7010609516003201613862) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 119858445107246) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 999917871176597592) (lf 13758980293) (lf 13758980293)) (node (lf 2040053) (lf 1153030369009254462) (lf 2040053) (lf 2040053))) (node (node (lf 12147957909) (lf 1105974) (lf 12147957909) (lf 12147957909)) (node (lf 797232803100295312) (lf 136347495546934) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571270) (lf 936857583674245134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980484285)) (node (node (lf 10805747853) (lf 126452763508820) (lf 10805747853) (lf 10805747853)) (node (lf 136901614280857) (lf 16912449620) (lf 136901614280857) (lf 136901614280857)) (node (lf 139652943790238) (lf 1153009475872096282) (lf 139652943790238) (lf 139652943790238)) (lf 3195163))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 119857371414618) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 1144052852273938544) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523751535) (lf 7010609521500759752752) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 963865985285799982) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920488879339945998) (lf 1153006176397639692) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17114800375) (lf 999917878491463768) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910037) (lf 13690830855) (lf 1677910037) (lf 1677910037)) (node (lf 837768498751226002) (lf 119859250413626) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769417) (lf 936836693355659284) (lf 66526963769417) (lf 66526963769417)) (lf 9445881521099734106302)) (node (node (lf 105014166282383) (lf 1117010364392734806) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559987) (lf 917600) (lf 105016045559987) (lf 105016045559987)) (node (lf 129757942939812) (lf 936838893184253984) (lf 129757942939812) (lf 129757942939812)) (lf 3227943))) (node (node (node (lf 598057) (lf 3359079) (lf 598057) (lf 598057)) (node (lf 7046766629) (lf 11543511084) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 114360215953444) (lf 5973286981) (lf 5973286981)) (node (lf 1657386792662171696) (lf 1153040263674527792) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731956877) (lf 126454441500774) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 12080283700) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 936857583540027404) (lf 14430134419) (lf 14430134419)) (lf 141303956283577)) (node (node (lf 14563877013) (lf 786437) (lf 14563877013) (lf 14563877013)) (node (lf 99517816152213) (lf 981886980865081402) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002698) (lf 1044949472692207636) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 138547391594592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 112156629172300) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 936857584882204704) (lf 1908841) (lf 1908841)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 10603986998) (lf 11476983971) (lf 11476983971)) (node (lf 140200551768223) (lf 139646433230926) (lf 140200551768223) (lf 140200551768223)) (node (lf 909387) (lf 999913477492162596) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 3959808043) (lf 9372080991117006307372) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 999902478013808700) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7969885255928744820796) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 95666572099630) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 14630469686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 6936768483318561112078) (lf 119311441748167) (lf 119311441748167)) (lf 2056379)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104703966975552176150) (lf 786510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825498701911) (lf 7969840199041750106134) (lf 69825498701911) (lf 69825498701911)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 119857371365454) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412128323) (lf 9371927891819419615318) (lf 46734412128323) (lf 46734412128323)) (node (lf 7584194605) (lf 8191210143922015158310) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 136351119769646) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513101) (lf 6936615359831718608908) (lf 15906513101) (lf 15906513101)) (node (lf 2007221) (lf 140751448555582) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 8926396470) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97318457376912) (lf 138546787287094) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798002144061472918) (lf 140751448162318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544902529086)) (node (node (lf 1548449) (lf 136347495596037) (lf 1548449) (lf 1548449)) (node (lf 1116994424494424216) (lf 126458199326806) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 193520556818464) (lf 1153018271965249562) (lf 193520556818464) (lf 193520556818464)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 139648580960368) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 846754801915494414) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 936853187909369904) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 95665028595758) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912656949392) (lf 936838891842076684) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783959) (lf 140753059315816) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 1105998) (lf 2214797333) (lf 2214797333)) (node (lf 33538661834773) (lf 136351925076026) (lf 33538661834773) (lf 33538661834773)) (node (lf 103972048137830297584074776) (lf 1153012774004375572) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 141304359002361)) (node (node (lf 105014032031895) (lf 119855693693018) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911211163) (lf 15435956326) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 936839992695898144) (lf 57731273252903) (lf 57731273252903)) (lf 3162411))) (node (node (node (lf 1384583) (lf 3506535) (lf 1384583) (lf 1384583)) (node (lf 11342766245) (lf 138550008840236) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 846773493613166640) (lf 14027399367) (lf 14027399367)) (node (lf 958563) (lf 7969840217733447778360) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 783720902222528556) (lf 10805715085) (lf 10805715085)) (node (lf 34637770711055) (lf 126455917625396) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 1044949472155336716) (lf 48933972369429) (lf 48933972369429)) (lf 141303956185273)) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (node (lf 134702591025317) (lf 1144016568389992506) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 1153006177068728342) (lf 14967070931) (lf 14967070931)) (lf 3227913)) (node (node (lf 158331889188880) (lf 1117019160485757030) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100906021037) (lf 1144026463994773580) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642313) (lf 1044949473497514016) (lf 66528037642313) (lf 66528037642313)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 102265185501242) (lf 1351717) (lf 1351717)) (node (lf 1144019321196232862) (lf 1144052852273938510) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 6936768496512700645414) (lf 614443) (lf 614443))) (node (node (lf 2885902347) (lf 3359091) (lf 2885902347) (lf 2885902347)) (node (lf 12550774955) (lf 981880382318624814) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 114361960783934) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 999913479102775356) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 12080021509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 16912449590) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 1153022669206519822) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065756220)) (node (node (lf 10805797013) (lf 8926396494) (lf 10805797013) (lf 10805797013)) (node (lf 66524279136309) (lf 16912449614) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451407) (lf 1153025968278323222) (lf 69825364451407) (lf 69825364451407)) (lf 3326229))) (node (node (node (lf 303109) (lf 3473749) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 117658348077140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 1135024762163953750) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2072813) (lf 1153030367398641702) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 3391869) (lf 13758472331) (lf 13758472331)) (node (lf 90673421238059478307651620) (lf 981880382318821422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758931085) (lf 5903624713299868942348) (lf 13758931085) (lf 13758931085)) (node (lf 8121147479) (lf 936857587298123844) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 12482723847) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 7516979254) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 5903633724897170210836) (lf 48934106603593) (lf 48934106603593)) (lf 141304358953183)) (node (node (lf 846764701211852940) (lf 139647037456468) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638710399019) (lf 139652339056726) (lf 34638710399019) (lf 34638710399019)) (node (lf 811043) (lf 936857584479551514) (lf 811043) (lf 811043)) (lf 3506467))) (node (node (node (lf 335879) (lf 3539291) (lf 335879) (lf 335879)) (node (lf 1035923583015338118) (lf 11543167020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 792716004433461270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449731119) (lf 936857585955946544) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 95668115922990) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 9298194936729743179822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1153018271025725452) (lf 1728595) (lf 1728595)) (lf 13872496543863466164312)) (node (node (lf 5972959257) (lf 1106004) (lf 5972959257) (lf 5972959257)) (node (lf 33538661720085) (lf 102261024473146) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354006221000) (lf 936849887495389204) (lf 136354006221000) (lf 136354006221000)) (lf 17249059064)) (node (node (lf 122608365592731) (lf 1117012563415990362) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224218816401005428890) (lf 16643981424) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777095) (lf 936849888300695584) (lf 131407277777095) (lf 131407277777095)) (lf 3457327))) (node (node (node (lf 1384581) (lf 3260777) (lf 1384581) (lf 1384581)) (node (lf 11879653541) (lf 9298077842039919706156) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 140749300523056) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 1153025970560024632) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 981879285827190828) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155303) (lf 139650057355316) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623764) (lf 7305586271203111387150) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9445854497302812360888)) (node (node (lf 1270064574753816586) (lf 1089648) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9002857885867424759956) (lf 13690896460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 1153009475603660822) (lf 14698569883) (lf 14698569883)) (lf 3178765)) (node (node (lf 1297089471455625232) (lf 139647037456496) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 136347495596110) (lf 16980091061) (lf 16980091061)) (node (lf 15638257865) (lf 936839992964333604) (lf 15638257865) (lf 15638257865)) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 14362591318) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 139646433230932) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 1153018272770555942) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 1495254455082893324) (lf 122059750137950) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8389566549) (lf 1153040264479834172) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 98961684070407) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695672337) (lf 117653516173366) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 936853185627668494) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719037)) (node (node (lf 12684845205) (lf 117653516222469) (lf 12684845205) (lf 12684845205)) (node (lf 11511025036863824265240) (lf 786516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612319) (lf 1044949472826425366) (lf 140202699612319) (lf 140202699612319)) (lf 3277079))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 117658348159062) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758963909) (lf 9298194960918998990938) (lf 13758963909) (lf 13758963909)) (node (lf 16980484269) (lf 1153040263003439142) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 1135002771931119662) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 1153002877862707212) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800631) (lf 999913479773864006) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 102263641866298) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 936833394820726804) (lf 53332287332425) (lf 53332287332425)) (lf 141304358756543)) (node (node (lf 122606352326811) (lf 1035945571099918422) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665770) (lf 136354072559706) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15637979301) (lf 1044949473094860826) (lf 15637979301) (lf 15637979301)) (lf 3260709))) (node (node (node (lf 335889) (lf 3440993) (lf 335889) (lf 335889)) (node (lf 3825541159) (lf 11543363628) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 828750299010629664) (lf 1646665) (lf 1646665)) (node (lf 139654017630382) (lf 1044949474571255856) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3288473615) (lf 1294343) (lf 3288473615) (lf 3288473615)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1153024868095590412) (lf 6107586627) (lf 6107586627)) (lf 141303956299961)) (node (node (lf 12416393367) (lf 14630469637) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447603) (lf 102261024522298) (lf 103916265447603) (lf 103916265447603)) (node (lf 1117012018962432152) (lf 7969840197942238478356) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227907)) (node (node (lf 122608365592719) (lf 126452897726560) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 139654620758136) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365787996358) (lf 936853186835628064) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3309873))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 15637815465) (lf 963864884029325356) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 114361558130744) (lf 15638143177) (lf 15638143177)) (node (lf 811059) (lf 999913478834339896) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1135001673023848492) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 1144013269855240244) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106587159) (lf 936836692953006094) (lf 48934106587159) (lf 48934106587159)) (lf 9445854496202495295672)) (node (node (lf 10671579275) (lf 16643981319) (lf 10671579275) (lf 10671579275)) (node (lf 31339772796967) (lf 126457528238156) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072795) (lf 1153012774138593302) (lf 2072795) (lf 2072795)) (lf 3326221)) (node (node (lf 88521290481808) (lf 94568603877420) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576148527) (lf 1135024762163740750) (lf 34638576148527) (lf 34638576148527)) (node (lf 16712016041) (lf 1153018272636338212) (lf 16712016041) (lf 16712016041)) (lf 3162431))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 10603839542) (lf 11208532131) (lf 11208532131)) (node (lf 105015911243935) (lf 1144034160575987790) (lf 105015911243935) (lf 105015911243935)) (node (lf 892971) (lf 936853187104063524) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 3959791659) (lf 1135001672419639340) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 891816086956720188) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 1153025970828460092) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 95666571952174) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 639030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215151174) (lf 7305658328797149446158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827)) (node (node (lf 14698111115) (lf 17046683653) (lf 14698111115) (lf 14698111115)) (node (lf 34638307581975) (lf 688206) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 1153022669743390742) (lf 53332690034767) (lf 53332690034767)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 16644292728) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 981902372954128470) (lf 14161633475) (lf 14161633475)) (node (lf 1941613) (lf 936852087726637094) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350187) (lf 11677728814) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980237) (lf 140751984681048) (lf 13758980237) (lf 13758980237)) (node (lf 16712114357) (lf 972891881472720958) (lf 16712114357) (lf 16712114357))) (node (node (lf 810731505810817156) (lf 8926167094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318457409704) (lf 138546787237942) (lf 97318457409704) (lf 97318457409704)) (node (lf 8191327264458147414166) (lf 1153030365788028942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345131196)) (node (node (lf 12684894357) (lf 126452897726548) (lf 12684894357) (lf 12684894357)) (node (lf 101716906541208) (lf 17046683732) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690018337) (lf 1153012774407028762) (lf 53332690018337) (lf 53332690018337)) (lf 3244315))) (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1144034162723766362) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 9372081032898448162936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 936852088397725744) (lf 7584211023) (lf 7584211023))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812916909) (lf 8486484154289517969454) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 6493974566855176880140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130791) (lf 140751985573976) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 13691314252) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 12483035194) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 7969714097152671875092) (lf 66526963769369) (lf 66526963769369)) (lf 9445881521099733975230)) (node (node (lf 122606352326799) (lf 1135024762768031830) (lf 122606352326799) (lf 122606352326799)) (node (lf 105016045559963) (lf 16643981408) (lf 105016045559963) (lf 105016045559963)) (node (lf 134155989450916) (lf 8560027928508030550048) (lf 134155989450916) (lf 134155989450916)) (lf 3260711))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 126455380754476) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 828753597545512998) (lf 7047028805) (lf 7047028805)) (node (lf 1657386792662138928) (lf 1153043562209460272) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715087) (lf 10604290160) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 117659824472116) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 1153030365653811212) (lf 14698569923) (lf 14698569923)) (lf 136905641238745)) (node (node (lf 12416458905) (lf 1089632) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 9150566947541339553850) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844703002650) (lf 140751448211476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 138547525812320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 1117004865827668044) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642343) (lf 8560181050895361425440) (lf 66528037642343) (lf 66528037642343)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 138549069316150) (lf 12013854883) (lf 12013854883)) (node (lf 105015844126878) (lf 1144040757645852750) (lf 105015844126878) (lf 105015844126878)) (node (lf 909355) (lf 1044949473765949476) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 90067113590792198824411146) (lf 98967723868206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504331) (lf 1044938474623098940) (lf 14698504331) (lf 14698504331)) (node (lf 2056403) (lf 8191246184813662093372) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 1035923580867362862) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 786486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 936845489046159374) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 120407194820747) (lf 112159246516300) (lf 120407194820747) (lf 120407194820747)) (node (lf 93696104730988573316399126) (lf 15435874382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701903) (lf 8191201127926667378710) (lf 69825498701903) (lf 69825498701903)) (lf 3227925))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 11611218085) (lf 10603987022) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 117655261151318) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389501005) (lf 1153025969352065062) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 138550143057966) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432077) (lf 936826797213990924) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 8191327250706466537534) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 138547525812278) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318323159184) (lf 1035945568885194806) (lf 97318323159184) (lf 97318323159184)) (node (lf 9076798001593970114710) (lf 1153040261392826382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902398014)) (node (node (lf 1220749) (lf 136347495596039) (lf 1220749) (lf 1220749)) (node (lf 136351858360472) (lf 14362214486) (lf 136351858360472) (lf 136351858360472)) (node (lf 193520556769312) (lf 1153022670011826202) (lf 193520556769312) (lf 193520556769312)) (lf 3244321))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 114358739558414) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927727) (lf 1153025970023153712) (lf 7449927727) (lf 7449927727))) (node (node (lf 711647915559436422) (lf 8925921287) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739076749) (lf 1135002771931267118) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027423888) (lf 1153011673955860492) (lf 14027423888) (lf 14027423888)) (lf 16577781975)) (node (node (lf 3825410069) (lf 688133) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 138550948364346) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297449857048) (lf 7305703368091958116372) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 141304291885304)) (node (node (lf 122606218076311) (lf 119855827910746) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150620029098) (lf 136354877866086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 8560036935707285307424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457325))) (node (node (node (lf 1646727) (lf 3178857) (lf 1646727) (lf 1646727)) (node (lf 11879653543) (lf 139649520484396) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 114361021259824) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 8560136028093227171896) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 837764097751072812) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943850287122169894) (lf 12080513076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 140751448145932) (lf 48933972254741) (lf 48933972254741)) (lf 141303956054201)) (node (node (lf 50031738707987) (lf 15436128358) (lf 50031738707987) (lf 50031738707987)) (node (lf 134702591025301) (lf 1144016568390123578) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070923) (lf 6789122477532624715798) (lf 14967070923) (lf 14967070923)) (lf 3260681)) (node (node (lf 1297089471455625232) (lf 1135033558995271782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091067) (lf 117653516222542) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 140751448309792) (lf 66528037642281) (lf 66528037642281)) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 13691502668) (lf 24741763391523) (lf 24741763391523)) (node (lf 139650795946142) (lf 117655261069396) (lf 139650795946142) (lf 139650795946142)) (node (lf 109412288176133264657432618) (lf 936845490656772134) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 95663954509870) (lf 11611234443) (lf 11611234443)) (node (lf 1495254455082893380) (lf 140750239850558) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8389599349) (lf 1044949475376562236) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 17046683702) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 7010609502809062080526) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065690684)) (node (node (lf 12684894363) (lf 9060614222) (lf 12684894363) (lf 12684894363)) (node (lf 66524279136297) (lf 17046683726) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364418639) (lf 936857584211116054) (lf 69825364418639) (lf 69825364418639)) (lf 3162391))) (node (node (node (lf 565253) (lf 3490133) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 10603987028) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 1144031961552912470) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1941709) (lf 999913477626380326) (lf 1941709) (lf 1941709))) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 90673421238059478307651596) (lf 95663954706478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906480269) (lf 6051198665889813790732) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 999913479639646276) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 12483354682) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 139646433230902) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 6789077440436839301140) (lf 66526426882133) (lf 66526426882133)) (lf 141304358953151)) (node (node (lf 88521357615255) (lf 981902375437156438) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638710399003) (lf 14630518874) (lf 34638710399003) (lf 34638710399003)) (node (lf 15906709701) (lf 1153030366593335322) (lf 15906709701) (lf 15906709701)) (lf 3178789))) (node (node (node (lf 598023) (lf 3318163) (lf 598023) (lf 598023)) (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 846759199962005526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 1153030368069730352) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 10604306486) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 12080037940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 936849886958518284) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164280)) (node (node (lf 5973155865) (lf 14362001413) (lf 5973155865) (lf 5973155865)) (node (lf 64324987297813) (lf 102262098214970) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374549144) (lf 7969822183543728963604) (lf 119311374549144) (lf 119311374549144)) (lf 17249042680)) (node (node (lf 105014031999119) (lf 1135026961791287386) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 16912449648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805324288167) (lf 1153022670414479392) (lf 135805324288167) (lf 135805324288167)) (lf 3211569))) (node (node (node (lf 1646725) (lf 3309929) (lf 1646725) (lf 1646725)) (node (lf 12416524453) (lf 94563637772332) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 140754334122032) (lf 15638012101) (lf 15638012101)) (node (lf 974931) (lf 936857586492817464) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1035922481355735084) (lf 14027202705) (lf 14027202705)) (node (lf 97318524477583) (lf 918833287546896436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 1153003977508569102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445854497302812229816)) (node (node (lf 1270064576834265106) (lf 1106032) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698504347) (lf 936838892513165334) (lf 14698504347) (lf 14698504347)) (lf 3195149)) (node (node (lf 1297089471455625232) (lf 1144052852877934716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091053) (lf 981902372551442510) (lf 16980091053) (lf 16980091053)) (node (lf 15638257833) (lf 8560036937906308562980) (lf 15638257833) (lf 15638257833)) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 10773132748219717271556) (lf 14631026778) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624713411) (lf 1117019159478976596) (lf 13624713411) (lf 13624713411)) (node (lf 1958091) (lf 936849888703348774) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3539315) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 11677581358) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 17181573219) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566517) (lf 1153043563014766652) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645083369476) (lf 98964972896308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11215841098488869093392) (lf 119852807864374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1153025967741452302) (lf 122609976533143) (lf 122609976533143)) (lf 17249050861)) (node (node (lf 1269909) (lf 117656670355540) (lf 1269909) (lf 1269909)) (node (lf 11511308765289750265880) (lf 15435874388) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202699579551) (lf 140751448227862) (lf 140202699579551) (lf 140202699579551)) (lf 3293463))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 117658348290134) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 9372081016405773746266) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906480301) (lf 936849889374437424) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 963865983540953134) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339946054) (lf 936831195260567564) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986798679) (lf 1044949476047650886) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 102263507779642) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170899) (lf 12482887738) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1153006176934510612) (lf 66526963769429) (lf 66526963769429)) (lf 140204310257855)) (node (node (lf 88521357582479) (lf 117656670568534) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443285669) (lf 140751448260634) (lf 16443285669) (lf 16443285669)) (lf 3309861))) (node (node (node (lf 598033) (lf 3473761) (lf 598033) (lf 598033)) (node (lf 7046766631) (lf 11543412780) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 846764697520144416) (lf 4899528773) (lf 4899528773)) (node (lf 1657386792662171752) (lf 140751448440880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731789) (lf 1294471) (lf 2214731789) (lf 2214731789)) (node (lf 26941189349415) (lf 837768494254080052) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107586579) (lf 936853185493450764) (lf 6107586579) (lf 6107586579)) (lf 136905775456473)) (node (node (lf 14563877015) (lf 14630821978) (lf 14563877015) (lf 14563877015)) (node (lf 101716973740197) (lf 1135009369000935482) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006106264) (lf 1153024868632461332) (lf 136354006106264) (lf 136354006106264)) (lf 3260675)) (node (node (lf 7010483411371519295630) (lf 8926396512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 139654889193596) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365787996326) (lf 7305793446681575456800) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3391797))) (node (node (node (lf 1384601) (lf 3441003) (lf 1384601) (lf 1384601)) (node (lf 15637881001) (lf 1116987273641623596) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 972878681226281016) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1044949475108126776) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 95666571755566) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 9372080995515052818484) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 1153009475066789902) (lf 52232775721031) (lf 52232775721031)) (lf 1024123)) (node (node (lf 12550660251) (lf 16644104312) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930791) (lf 13691125836) (lf 34638441930791) (lf 34638441930791)) (node (lf 2072781) (lf 936845489583030294) (lf 2072781) (lf 2072781)) (lf 3162383)) (node (node (lf 1335331) (lf 11678236718) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 1144031961552699470) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117020816129196200) (lf 7010591500505180471332) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3350935))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 10603888694) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 7516979278) (lf 140200551866543) (lf 140200551866543)) (node (lf 909411) (lf 1153029267752779812) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 3020251147) (lf 1144008871808729132) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 114361826566204) (lf 14698520779) (lf 14698520779)) (node (lf 2007219) (lf 1153029269363392572) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 688182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 936839991487938574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 14698373275) (lf 17046741118) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407855654) (lf 14362001486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701915) (lf 7305757412386998288406) (lf 69825498701915) (lf 69825498701915)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 16912728188) (lf 11611185315) (lf 11611185315)) (node (lf 945866985711370435) (lf 9150566962934502342742) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8389533805) (lf 1153024869840420902) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 126455514972206) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432133) (lf 5903597691702104670220) (lf 14027432133) (lf 14027432133)) (node (lf 2072821) (lf 999913479236993086) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 119855827861558) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 6443139126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571222) (lf 999913476015767566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 1319061) (lf 8926396500) (lf 1319061) (lf 1319061)) (node (lf 136351858458792) (lf 119861129461846) (lf 136351858458792) (lf 136351858458792)) (node (lf 193520556818520) (lf 7305703371390492999706) (lf 193520556818520) (lf 193520556818520)) (lf 3277083))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 127005338443943) (lf 10604118112) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 138001326563388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 8191201142220318539824) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 9298140893534214635566) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423944) (lf 936836692818788364) (lf 14027423944) (lf 14027423944)) (node (lf 16712130775) (lf 1044957173300133982) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410071) (lf 1089614) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286643) (lf 126456320278586) (lf 33538930286643) (lf 33538930286643)) (node (lf 103971162662587912732344344) (lf 1153009475469443092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445881521099197104318)) (node (node (lf 122608365609119) (lf 1135024762902249558) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399648923) (lf 16912449632) (lf 103916399648923) (lf 103916399648923)) (node (lf 134156257886372) (lf 1153011675298037792) (lf 134156257886372) (lf 134156257886372)) (lf 3309863))) (node (node (node (lf 1187975) (lf 3424615) (lf 1187975) (lf 1187975)) (node (lf 7046832169) (lf 11543642156) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 846767996055027750) (lf 7047159881) (lf 7047159881)) (node (lf 1657386792527921200) (lf 1153049059767681072) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11879456911) (lf 136350046150776) (lf 11879456911) (lf 11879456911)) (node (lf 25841409253391) (lf 119858847760436) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569875) (lf 972891878117277708) (lf 14698569875) (lf 14698569875)) (lf 136905641107641)) (node (node (lf 14563942553) (lf 786439) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447573) (lf 9298140900131284402234) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844702937114) (lf 936833394954944534) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 139647037456480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 963882477960216652) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243913) (lf 1153030366995988512) (lf 62129454243913) (lf 62129454243913)) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 12483543098) (lf 12013887651) (lf 12013887651)) (node (lf 139650796044462) (lf 139646433361998) (lf 139650796044462) (lf 139650796044462)) (node (lf 811083) (lf 140751448342564) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 11745468587) (lf 810743595673223214) (lf 11745468587) (lf 11745468587)) (node (lf 981896882577490058) (lf 140750105632828) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 1153030368875036732) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 95666572230702) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 15435874358) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1153018271159943182) (lf 122610110881991) (lf 122610110881991)) (lf 1711436586065756268)) (node (node (lf 120409073901723) (lf 1117004866834595916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 917582) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 1153024868766679062) (lf 52232909938767) (lf 52232909938767)) (lf 3277077))) (node (node (node (lf 106501) (lf 3391829) (lf 106501) (lf 106501)) (node (lf 12148088997) (lf 10604118094) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 1135024762163822678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389500973) (lf 936857585284857894) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538124849165) (lf 139649654702126) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 1152999579327774732) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523817079) (lf 1153040264614051902) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044238889312262) (lf 12482723845) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1466419) (lf 117655261069366) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1153043559927758862) (lf 1777753) (lf 1777753)) (lf 14093884496544365527102)) (node (node (lf 1548437) (lf 136348502523988) (lf 1548437) (lf 1548437)) (node (lf 1116994424494424216) (lf 136353804124246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 843875) (lf 1153024869035114522) (lf 843875) (lf 843875)) (lf 3277089))) (node (node (node (lf 139271) (lf 3473755) (lf 139271) (lf 139271)) (node (lf 1035920284480454790) (lf 783720898799976492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 140754333843470) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 936856486444302384) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 8926167047) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936768500368374268044) (lf 1144009971320225838) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027391120) (lf 936839991353720844) (lf 14027391120) (lf 14027391120)) (lf 2039929)) (node (node (lf 5972893717) (lf 1089620) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286613) (lf 139650460008506) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 936845489448812564) (lf 136903762043081) (lf 136903762043081)) (lf 141304291885304)) (node (node (lf 105014032031887) (lf 1035947770123173978) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 138553901154406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 936845490254118944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359023))) (node (node (node (lf 1187973) (lf 3211625) (lf 1187973) (lf 1187973)) (node (lf 12416524455) (lf 918828888426643500) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 114361021456432) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 1153024871048380472) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 11543814188) (lf 14026940557) (lf 14026940557)) (node (lf 105015240155307) (lf 136351522422836) (lf 105015240155307) (lf 105015240155307)) (node (lf 12544308436063486623812) (lf 936830095883141134) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136904835801273)) (node (node (lf 50031738707979) (lf 15436144742) (lf 50031738707979) (lf 50031738707979)) (node (lf 6936804533563976614036) (lf 9372080998813587701818) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070875) (lf 936836693489877014) (lf 14967070875) (lf 14967070875)) (lf 3293449)) (node (node (lf 158336117121048) (lf 138547391594608) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685058221) (lf 126450682986574) (lf 12685058221) (lf 12685058221)) (node (lf 13282196222757367775272) (lf 1153043561135718432) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 29140078338083) (lf 1294414) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 7516979284) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 7969786164642314584102) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 102266258800686) (lf 11745452195) (lf 11745452195)) (node (lf 1495237412451287052) (lf 114362497654854) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121131093) (lf 140751448539196) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182836929063844724740) (lf 12080021511) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695688721) (lf 112156629106742) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415255) (lf 936852086116024334) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516)) (node (node (lf 1319067) (lf 136348502523982) (lf 1319067) (lf 1319067)) (node (lf 66524279136281) (lf 14362001492) (lf 66524279136281) (lf 66524279136281)) (node (lf 140202699612375) (lf 972891878788366358) (lf 140202699612375) (lf 140202699612375)) (lf 3211543))) (node (node (node (lf 1155205) (lf 3359063) (lf 1155205) (lf 1155205)) (node (lf 30239321546787) (lf 136350046027860) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495683) (lf 119854284406874) (lf 13490495683) (lf 13490495683)) (node (lf 1941677) (lf 140751448358950) (lf 1941677) (lf 1941677))) (node (node (lf 13758734477) (lf 3441021) (lf 13758734477) (lf 13758734477)) (node (lf 103915728511147) (lf 1035923578652573742) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 7231790286609372577804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 1044949475913433156) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 963872583899070522) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691405347) (lf 1135043453861691446) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769431) (lf 7969669061156398088212) (lf 66526963769431) (lf 66526963769431)) (lf 141304358887647)) (node (node (lf 88521357615247) (lf 981902375571374166) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064422427) (lf 126458467762266) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443580613) (lf 972891879056801818) (lf 16443580613) (lf 16443580613)) (lf 3195173))) (node (node (node (lf 204805) (lf 3375457) (lf 204805) (lf 204805)) (node (lf 2751782949) (lf 837764094328520748) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789254) (lf 846761398985261082) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911023) (lf 972891880533196848) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 1294341) (lf 1140973581) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 1035926877187260468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1153022669072302092) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466033208)) (node (node (lf 10268893333) (lf 14362001415) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 1116994970222968890) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354006220952) (lf 1153022669609173012) (lf 136354006220952) (lf 136354006220952)) (lf 3162371)) (node (node (lf 122606218043535) (lf 1135026961925505114) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 17046683760) (lf 1548349) (lf 1548349)) (node (lf 128108608413863) (lf 936852087323983904) (lf 128108608413863) (lf 128108608413863)) (lf 3244337))) (node (node (node (lf 1253521) (lf 3342697) (lf 1253521) (lf 1253521)) (node (lf 15637749925) (lf 1116987273641574444) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 846777891659677752) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 8191246182614638837816) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252850316) (lf 94566926385196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015240155279) (lf 1116991671688134708) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486509076) (lf 1153006176531857422) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 9187586568371679461560)) (node (node (lf 1270064576834265098) (lf 16643981317) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9002857884217955877012) (lf 119860458373196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 7305658333195195957270) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 10805829785) (lf 94568603631660) (lf 10805829785) (lf 10805829785)) (node (lf 1135011022429913260) (lf 117654187327566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136904835915945) (lf 936845490522554404) (lf 136904835915945) (lf 136904835915945)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1294432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 139646433362004) (lf 14161584323) (lf 14161584323)) (node (lf 1958059) (lf 8560118003799113007142) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 11677630510) (lf 12550758539) (lf 12550758539)) (node (lf 1495254455082844172) (lf 17181573243) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7852433461) (lf 1153049060572987452) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645284720644) (lf 1116991671687872519) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318524526761) (lf 126450682937398) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068439) (lf 936856484162600974) (lf 135804653068439) (lf 135804653068439)) (lf 17249050813)) (node (node (lf 1269901) (lf 117656804573268) (lf 1269901) (lf 1269901)) (node (lf 11511308765289616048152) (lf 917588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139652943790294) (lf 6493974574551758274586) (lf 139652943790294) (lf 139652943790294)) (lf 3326231))) (node (node (node (lf 122887) (lf 3178841) (lf 122887) (lf 122887)) (node (lf 88858040197222780681601030) (lf 1117010365936238678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 138546787516512) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 8560118009296671146032) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915728511141) (lf 1035923578652622894) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322848423038629232654) (lf 1153003977374351372) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986798647) (lf 140751448621126) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191810515078) (lf 13690830853) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 12482936890) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 6493974571253223391252) (lf 53332287332377) (lf 53332287332377)) (lf 140203773386943)) (node (node (lf 105014166282391) (lf 117656804786262) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134156258181316) (lf 1153043560733065242) (lf 134156258181316) (lf 134156258181316)) (lf 3162407))) (node (node (node (lf 335897) (lf 3490145) (lf 335897) (lf 335897)) (node (lf 3288670245) (lf 117659287601196) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 140754333990944) (lf 5973286983) (lf 5973286983)) (node (lf 13577312605488510992432) (lf 8191327243009885143088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 117658348478550) (lf 3288473613) (lf 3288473613)) (node (lf 26941189349391) (lf 112162266251316) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 936856484028383244) (lf 14698602707) (lf 14698602707)) (lf 136905775325369)) (node (node (lf 10805780629) (lf 14630469639) (lf 10805780629) (lf 10805780629)) (node (lf 101716973740181) (lf 963872582355566650) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 936857584076898324) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 9060614240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 112157702864972) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108013067185733798) (lf 8560172043696106668064) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424565))) (node (node (node (lf 1646745) (lf 3457387) (lf 1646745) (lf 1646745)) (node (lf 8560118009301034123428) (lf 1135001672419541036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 140749837197368) (lf 5302231115) (lf 5302231115)) (node (lf 111830139851395718072385586) (lf 140751448506424) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 11677319173) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904783) (lf 12482723894) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775720983) (lf 936838891976294414) (lf 52232775720983) (lf 52232775720983)) (lf 1040507)) (node (node (lf 14698143899) (lf 16912449541) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930775) (lf 136353133035596) (lf 34638441930775) (lf 34638441930775)) (node (lf 16913219788) (lf 8191147084731138834454) (lf 16913219788) (lf 16913219788)) (lf 3211535)) (node (node (lf 2617548835) (lf 963865988372807726) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 119853210615886) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 936849888569131044) (lf 909421) (lf 909421)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p31328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe401d86a51de93fde3d081708e271bf43894ee185163b82798c2b70c451cae3888f310e5520a644788288fdf164439447178e2e1fba7fac3430d213fce381828b07f60eea7f8c03900760ce41f283769fdf1f4c3fa4f059e0a19fa612cc2500c93fb60328c25015d3fae29785a69093212446088570b4d219e43388a7104d3fa62c385568efb00fc456877d017d1dae44f876b00c93f0e0328fc304313f9e3d481069fcb056c041450f8a1e14540f24fd783e63f5c2a54fe3907e1e5645687949f9b05947e64895916a225433f4fe19fc229541ed8a509fc30f741ef8ada8edb1db40324fd583da3f543cc4fdf85c614044834c3190821e2e457878a985701940548c259fa21da2605c7ad03e92ff607d812a97ef2fdc2c185850b0e2ff25fbcbf71816163c6184bf78b22164c5fb4bff97fe16546124c05985616246024bf58b1616345fa477582ba04da0bbc1770ee91f9645387e4912f229c44b867e8fbb22d43ee4843913e210a7eec7a91fb722b43be4fd983da3f5e4218fd5913e1eb27e9c8690fe93f4645787749f9f059c7e6c0f101053f2e07980829f9305a43794fc78eea22bc3cb4fc580ca086c7e1c7b70ed11db63b68119110a1e3a794c54d00ca3ca442247b9913e1ee27e0c0e901053efe0b480829f7b3b5434d86030e1d3eee26f842308a13ee60be8edb87d23b6a7bbc341067e3db23ffc7070cb23dda3fbc7f70ffe214a7dbc7070d9219543a14fb58e060ff442f4ef99df221227d9c0f103f520ee453883a905721844154fb181ea020a7a1c7ff0fed21a644788689e7f18547a187f4917f1c0c1fe8f3e8e5722fc3f786ff0e5619dc1dd45a990b216a27d7ceff11613eb626c85830ac53eae040832c9f531c2c392868707993e9e45a8858904723044114f498b5e3d227d2c6b70c921ca27d1c0e701993e8622185cc9f3f11d404147a1915a1e827cec7af1f373ca40324f998f5a1fa644f87e88fdb21543f64f978e16101c3a34f958c861ca243fc87f0c293e4e36587409edf1c2c347833f06823dbc2bb4af78d362bda3b0c76111653e4614c86229f1f1c2c14c84070cb20f3434587489f1718f47c54f8d85260fa47c5c0b705a93e2646088488e5f1bfc3974f8790b216aa7c2c64f0e5d217e35d872c8ec71d8c42f4f83821204fa7bcc5310a0d155e3178f790e51154e2a9807f0aad0ca638584090e910c961948079064914ae385818f1ec9149629586890a493e0632886ff0d7610043954f7f8dfe1c3c7a88f7d8dfe1adc324872a8ba316bc2e84f7b8d9a178238cc62d0d361c627bccf510e293dde203874290f309c413585c08ecb1d9443c861490a31d8c4284f758b261bfc7b9870f11621d9442488bf1dd93dce2c984830c9e1bfc334866d0e5213342b1484b916a212a7b8c48d1edf122c0154f6d891212140154f6b8e521336266884a9ed31a440518425022200aa7b3c3eb0c760b427b2c4df0b3215da7b1c6b90b2a1ca240fc88f103d3d8645988b5111137f613482631bf93d7e76988868f9f18ac7a5865f0f9e23044434f5d8c7a37327adc6431eb31bfc3954f578d4e18cc2e04f55841a094a7a9c6371b993d4679888be9e9f229c4334f4d85160bb27a5c28306260bb21d4c3a90c293d2622185d09e8f03b41954f458c2a213c7a1c88f10fd3d0605b82d69e7f0cd41dd4f3d8c0a184c33182df09853cee145833507813ce626a85048e531bfc3944f378ac6126c42488c110313cd60b483ae9e672124798c8c111611f4e44787d29e5f092c32b824e9e5b040c0924f2b8096092c32b8f108fd70e7403287eb1e5322143b643798836114a1b7c36f0d0e0de2735c04b04da0bcc1254d5b8f1605de45787aa82eb05dc0038174820f03740f54105820e04143484d5586720f321a5c68b0d1e148a1a3c34706920d2c73543479ab60d1c6aa4f278a1214443484f1f807205840414de58bae11bc78f4ddf84da09ac1684ddd9bba379422e8dde9bbb11842328ddc9e4b10842284dcd8e160a4c3114dc582d211ec7914dc19b82373412b8dc49b8309741318dc09e3f012c78f4f23809609bc0414411881a19642084f21851e18f424386229e3f093c01484549e3b11ac2674f1b809a11bc0414f198e0e1b243484f17875a0e9435283769e2b0d941d247b7915e1eda787c04b1e1d3c461358f109e2705940fd4f11809608141274f0f849e0054041480d915a203238bc76511621c5a786c29305ae067c1e94f0b8e0a18cc35387249e1311e40414f079e0e1c5c45887650fde224c1dd86110cfd3c1e30086050cfe0eec782c897114e1fca781c0770aa9063641086150ec622020c5c18b031a00aa780c4df0e1215dc24584529dff23043f74efd8dfe0cd435d83c11dc61caa77dcee90b4d3be64608856899b1d8446144c7898e01ec2664ef788fe126a768ced10aed3bd619c83769de7078417b81de9de314c42d34eef8f32227c3c04eed8dfe193c24187290cea158a775c4730de13ba676988569dcf10e40154ee58d3a18bc1ef87109dc7230c3f8c8b50fe13b8619983ba9dbf11d42fe4edd8dfe212442587650ec222c4461870f0bfe1ca276dc29307a13b661c986d69daf14f436b487b8c2a230c1d4c8b510f50e9e1d4807d074d3b5638084d70ac53b4e46088be9da31394273802a9d9f162423f844309793b3603b807d0659) (ReplayFast.packedGroup 6 0x135c46050798d8a41e2846c0e909a1422e2f886f0a1131a44843c41f0879421636486550e813b7676e85630c06182c3878f510e51420634f889691831a6c4608edd0ac6230c84050839da6158c840c60b0e5141fe2f1843f0bb541e62f888798bb6177c30b865710f241e4125507d9ea21c4283dc209046520d641a88baa0f308142e0507387b641ca83bc41b08a141d68118fcd117541ce3888faf077941c6277849520df207c419506d907a21f2835c6550d9211b423d85daa0d309c4125506782c20e92832c20d0495418e4258562a0c31bc435283a4a0bf1a6c811505d915e1b4c431c86311413bae2fc8eea887718d421d85bea0b72254461502d8c6640b282cc103026d415e3b088a2a0ab0424829c15b026d41460b4855ca09f0a4c1e9504d84fa17f22d4c531118216a2825c831109941261f283d2a08f1a5429e88c111461b5a822c27907491f6e3ed8768a08709743b5504185320f3281fd0330acd40f604d80d2a077185c2df50399f423b5281bc8c310963b5281acd930a023aba819cf330e2140c631787109183212c3b088c0a05f1d643bf502d8d4e16fa815c09b019940a632c90278d861d02812c481111d408e316870ea0433ccc387501381d203427f6c829109d18e631c87249fd314f42d34fcd8ec6169a7dec4810ac53eb624185629f4313bc7a5c80b10993d0608481369e7b1a5c29e86d29e7714dc3694827904e20ec2824f37850621fa78ac41b08a93c3642885629e0f1d5c3af4f018a6a1b4a76ac4811da93bf60178fec9ddb194c79e4ee18e023cda2abc6fd0aad3b463858f0c9d9f1bf47834bfd8dfa3fa2460c6fd1f791f3e18987ce916b1c2476848af8d7a3e82456c04d1e01229e2c98eec914b0ff477e489f8c963b3a44ec5af2025226e3818ee0913301045fe489384f23f32447c7011f5922360ad83a4910b191c7a548838c7a3d02440c3fb1e75217e37f885e90e709d478a41178062045a2e6c5af0b99087e019821e843700cc10d421d8066087210cc033043110c601a8430885f00d42174433806a10ca056c02f015902a601780a8815700bc05540af805e02ba096c041025904ae020812a825f01040974129808204a208dc031023502f601f80bc818300fc06040bf807e02fa061c03f0185090602182408487010c121423f808608fa08fc031023d10d601a8434844300cc11042458086091208ec031023904660188118888f01142234449808a1122222c0450889112e022844a8e5b1bfc39645cf8b5e173a40dc8b5103520be45a882e8f6723043d948639182218a41bc8c1106d1f8e46087e28ebb22143ae4807910a201a3e2c8850f891eee44287ba8ef322143bc4871910a21ca3ecc8850fb11e0e442878290272214409475b913e1d6a430c89f10e1201644f88048f87227c3e14799913e1e623c6c89f0f19204644f8810907b218441e483590c220d2410c861104121fe447887e90ef223c4464831914e22923efc8a70fbd202e45388308ffb1ff440548758ffa21da423c7fd108d205e3fe881690ab215443a47db90aa1f6a3e3c8550f8d1ef642a87bc8eb322bc3ac4803915e200a3d1c8af0f450a36456828c8eaf22b43ab47fb915a1fea3dfc8ad0f7d19fe44e867e90fb226c33f47cb913219fa3d9c8930cfd185644186148ee3220430a476f90fa1852146c7cb0519080e3d9820280cb1dc403247698ede01923b3c76900c91d7e3b3806480231d7c008475d8eba00423adc75b00211d663ac8010a023232c3984f858dfe3e121ddc70307750f0638183c0877b1c0c1de43bf8e060efa387c6fd0e1d1c5637e87148e631bfc39845678e02159a2b1c7010ac5159638085648ad31c042b4500f809a40427ddc047201d1dd602487749f47011c7d14f8d8c7a3e327dcc04d1f753b6e3858eda9f2f1c2c7dc4f938cb23e5a7c1c7071f253d560258f549e5709ac7954f2f80963cba796c0391e590de602683789ecf0a4c7b34f6580923e0a7b1c64f1ec53c963848f649aab1c2c6aa4ee5809a3c926f2c2711bc9092e025824a849b012c126424f8096093a129c04b04a51156026845488b3013422c4453809a114a228c04d08a1115e02684568e8b1c1c3a247438e0e1d0a3a3c7070e8d1d0638387408e931c1c3a44251809609421eac70b07a915de3848576819f011c06740d3808e034a09cc049027104ee024813a827f012409f413d809204f2068c04701a1032e02380ca819b011c06640b9806e02e2092c039024904de0248136846700ec119443d807a10f21e6c70b07990f3e38583ce87a31c2c1e843d38e160f4a666c6fd1dc91c96382872485530ab41548ccc8eaf1d5c008501f813e188a80ec065022e1e2c3b4501b9c3639041c08d80a0332f54556831314d5405e14f829d0d22405627084e30055404e32485cea0231084229500f813e0332806c6a30b821bcc13a9004a0134024805c04d0a49347623f84c2985f34741718e2c97f730bc2c6858b17f530be6048595185d3bae3518eeb0b7d402636385250a4e108c22946fb8b1a161c60146f98df21a0437d500782ba056c37a50058de21bcc801c16907491c5e37e87169f4f16bc32686bf200522ce7d388b2a00708f42e7472b8dfa1caa3f5c14d0fd51c4637e8710a0031b0c3ff47cd911e1f327ffce031aba0d447374ffd89063b527fdc3e51ff3)) (q (ReplayFast.packedGroup 6 0xd141af8cf11faf07cc3d5878b022d3c56027805100aa3f5a029cd2d008634240228d251e2a17242eb85d9245a34c4627922b00863424027805100aa014c9198d130da207cc3d688610bdd48ce0ad91a702760cf408686909e2b010c68480451a4a3c547888de50b8948c6137824ea45f040c0ab813aa45b175c2ec86f0a457011469285a51a5634bc235916f0a3a009c09d80771e393cb60ab8f2ca45308141194e1385d6384a913c26d04f6177a89fc4d9227d489619f829d079941a62f090690bb5488e2e382770b7d488631a84390b8d487e31e82d6a43b03b407a84b6a4371b6c3718690a433012402381e6a42f063c7b79212a42b48441e95213831e48441ea4f6f8d1e3dba908c621053a0a7c45a48c189ae164c460520f8d763d6287ec6a121f948363c187a6a417228436b52098d72136476e5207a0fa1ca2902c4d9240122be2d788aea4070e4c74052018e1e47fe7998faca3fb21247d651fb9df23fa282bc70f20ae1b4a8fcc025049547de2cb8748a3eb476c32e505d8c8a16bc2f2905ca3e7056c09e51f18b5e179436a8863115d47be45c88770cb93dbe2bb848d1edd47b626f85228fdf1ae43f751eb8ed6302a8f4c63705a9479e2f1865ca3cb14ac0c7862107a9478e7a188cb1eb147862438f248fab037c18e80a91fa21f528efcf590c1a0eea275c7df1062225c1ac84eb0dad477636a91db9062222a8ecc6cd0bb544a643f87caa11344a47ac5009a10e10f420d852286b71b1c37885f10bf21bd413e9009200e2234439835b2112171a8ebc4431ec6165446391d5905212f28e9c429092947467d6885111761c528e7c6430c5219728e6c2850775472e3458370a393059c8e3c0f303f547167698f58a3870cf40908372a3830b6416a8225052a00aa8dfc69d07b61c42862c6372189437e38590dea0cb1a6c38745f78bee41942f046dd8dca1b7434851bd85d608fa8ddc0d903d508661a88218a37304ec8dbc10d02161a423c3c445102e1e1a8dac025037a42928d9c15d0a2a04e28d8c0fb023546be30b861d096d129625a84a50c4546b619f829d07a546ae08b839b0fda1e428d4c45d083204648c4842ea34f056c13783aa8f93172c120844b102e1f228d2c79502513dee2a9855d00fa3dec2fe51a381ba00bc02080fb0ed9468623c84d0a33f0da40924d7f89f2140409d8d7ea33b1aac2e3519b902e1e7a8ccc6550e9145f68be87b4a32f1ff43bd519580fa156a830c47908ee020403f90610759464e72a84bb1a1d464607a84d0a31f03bc267510580fa44128c6c129001a08fa8c5d18902312a06237845694fb1964205874694f729f429e853714f529f653e8531150146263fe87929f8b069c6a845e78066179c7e2518788c21daa8c2c0f5099e460e040832aa30312842578622a0b3055c82c517f90d21f2a8bec7bf048145160719144821f043c348517b81f604628b5c0fb22d545e6135824aa2ef045c00380a8a2eb145409d51738dde0eaa8b8c0fd023145be28e8450a2db129c21e516b913245a63cb91678f1604628b2c0070155458e3df87b4a2c31ef43c8515f870207fc1215155810e45528aecfd10efd456e31b8623057a17028acc117222a04aa8aac0bf22aa1dfa8abc0ff02e604ac3cc87a4a2ab3f440555153811202a40b987a10ee5454604a80e30199453e339867b229b3d648a5cee3077545260a2913301fe1e043cc812a9f3f00f47cf51479fc22bc453583d91699451604a80b8a28720f4455514189d21a4289fc6b30a6e160c282513d8bfe3d62782cf05113544ee3d988a0a2730cd4767513781fe04a289ac0db01b2373a899c08f017d44c60b08376a25f415c389512da02a149a895c07707593c562348f14a25320c4462512783fe0862892c2f701ce0c8a891c53d20e9425e1e99097079d447e149911f21f9448614983d0a23f1a1c1e9511d89aa13ca88dc1590279446607280d0a22f045c88ac78b0f2d444e2bd8bb8a2230cc4861510f8532438a886c2631f35442e20382990ffe1a2c1ea51098d261c4a883c69b2061441603b832aa2070a641ea51019f3621142a450ff8d421bc287ec63b07d61c9287dc1090271436614c90d9208143e614983e9079943de30f83d4a1eb18ec39250f38d762c4233bc6770e6143c61ed889aa1df1a6c38950ed8d521c92875c6a10de942fe85f83bea1d30a3c16a4a718c5a29c2873c4d70ac943961188376a1c70f946aa50e187ca430286fc339202e355286ec2730655436e3369022a1b306841ea47d78fae1fa41cf50d78e1e3d4439650d5a02e0f4a869c6cd0d21434631a90cf8d5616fa83cc6a320f143363078562a1971b0c3a250c98c5e1c3a568c65115a1431e29a8506a18b08c42e04a718c5e29c2861c5af0d7e225a860c339079d42fe30985669e6f194c79b50bd8bc61772258c4b10c4542ee09f8f6502160f3a85cc7b311613e767ce81eaa16f1ad48234f7989aa3de285ac695204542ce31082d4877b0cd41de50b182ba04f2857c26f04a13da639c87351ed23732856c165075942ae42888bb204542a603b84d0a14f0ce41b9504f87d2413a165c2cb0c4542960ac8136a14708c4850c6370b8d427e03b855ca13b1a6c8118f331da9426e14983cca1330ce434850978532105284ac80b1062225c27983490dad424e46187610e1d42461498d54a11f) (ReplayFast.packedGroup 6 0xff48f188bea63f0a141fe83baa63b1b24834487b8b5e21ec7be531ba126483a975c33d25d53dde7b68f7703020f4a98cd07d241d4c5e11890a30966487a618c14f186148867a188bd0e2507de0fc81f7010543b635582311106488414a829100560cf4090837687e30fc4876514d8bfe18148a653158b3a46627dfc2791f7d4c4e13982c106594c461398232a61f145c09d530d8a1a04ea967d2cf08794c2e2358456a6131b342ef5307810201fc125802502754c168678232a6070974980c1ff0435495635185c0a03f039c0679255203d465e031805b015e465c21840c18016030297fc5d708a54bf607492fb83a240aa97cc279220a0eb297bc26902aa1daa97ac177020d1df63d480070ef94bce03b84ce8f631ef43d852f18fb21eba977c6c70a594b5e07792d69e1309ec78452ed8146028431145d38ba6114a975c33b005545e61029178a5d3106c92552e78c5a120424a4fcb82b23f2a84cc70b21314b9632c840b0e85302e23f84948ce33d84331430b81b2302a182c30b0c3e0c1230ac6730ce21852971c5af0c821d92465c8cb0e5d4b86351841b0d220cfc01552df8d7a14d482e52138d1e15ac90952dd8b361d1296dc7a10f1145a607d9168a2f7050c8bd4845908a152a96ccfd125454b5e25480b8a5ab172c58741118f024922087c111021d4b4e04380d701554b46248927ca59f18d42e042bd857a188a966c1ff047d452604780d9028a45248ab858525414b2e2368082a4ff051493f52c98dbe1b9c0824d2f9a5e02aa963c1d722a14b162358450a58707148a852c1902e019295fc10903654af637086d9236d4aee248843ca5730d441cf52b782ce157216cc6cf074d0b3e167861b05b14ad623d855ca567021c02e8fd10f1602ac21681188a9315248b38840a2e705a48b952b18bae093a957c16907594ab60278232a55705a4377847b0ab1313e62781eaa5534a3c08b52a7883611a421e52a588e61552951c08901554a860a28fd502554a7e13e8082a53b059c0fd529b828e09a4094923f873a1fb63f6879ca2d3050c8b4923ea53309bc1d250fb836a43ea94bc08701ae02fa94ad1b702714a4e0ae813a9f3307ac7cc839ca5230464947c78b251b1eac0f5528b88da1142944c0fb24a54a1e8a8840522e94a1613b8f1aa30f01148c3528384120d0a940c013002e020a1b5c36b06ba1a4293cc1cd24f149fe0208f9ca4fb11dc4f045d1912a21942e8527b88ee133a1b6c12506be0db43484099829645c204bc0970132188a93cc51324dd49de23b815d0a26155293ac2eb017948a61359228a4e71eb40f5527180f2020405c802308791db6018876ca4df057487d526d88ee1342935c40b049549a62bf81a11e150bc617882fb0c45499e0e690faa4cb1404095526381fa0d4408b52618ed21fb41cd525f806605240208467221949760a280ff1faa04a2618c1191862151a92dc1090ee9496622b845900f6008c0674f0380f63c0a92bc25703fe08728b5c14322d5495604e82f1019d494e0f68d5b023141de23490769e1303d4784525185ea0934927c021019d493601a84631f35492e238916ca493023c05e524781b245228fec4d723f949165a283fd1619490e1a7814d022d49060a1923f81f604a291ec477232148ee23b855ca47321dc427523786a6449a91ac03b006e0b5a919c0dd245b0224054522b82c61572898c3a722620eb27e1c1ff1f851fe63c687f8a2ef1dac3b387770f1645da8d3c0e7234b0bdc1955175812a033a862c79b02550ebe03f8081075d3c5606e8089015234be0bb81ec989f46943d44bff828a04aa4e0c73b0ea515962c184d90ac925ee42a8768923f3f44054491b88e203bc25484d08fb71f6c18e48d18e4e2fdc5ff48cf88f2176607a84ce8b6f190c3578f5882371aac86240038082000c67a4055841a0d0a027c6370b7d00160ae91748007013c0228d250bb2145469689c119e2000c69086a30d5616dc4688d3080072704678897b008a34942ec85151a5a147469784f90086342427688cf0006246c48f80490b4a33f4695815901e6020c791826b1a260d44680400389da34bc27c80050006014402a834502361e3c3c98807108e10bc2a384910b4a33f469589e181e613224e0c04f135b1aac796497b808a34942358d2a923f001402880550a8e10cc40388448bb3176469680451a4a010c6848de51a62247c09d815b1a261be436889ad138214c44f0491f809e040c67886a30d56234602780431a12469c68986d1135a247c27683511a4216f468045d9808a3494027815d08da1a8c2ac404f808634240228d25189e013c0ae851508da04ec01391b70bb21152027c0431a12013c13782710df2344c4bd8d2c809f313c0228d25008634240278cfd02b223446898f15027600948db85d9049d3c560218d0902b201146928c4f00a60834127922d075923460278cfd11a203cc69548d1809e33f40ac88d092f725ec69848d1808634240228d25189e23441278025041a014c09d48d19a5a010c68480451a4a012462785d70bb248b469891b70da204ec468844d0105014e28d85210d21013e69680431a1201146928c4f00a6146c2908691041a013c127827104de34c43788d1312f71b444bd404f808a349462785210a361a4427c8d2d2456010c6848003009e01442eb922d1a623c543688d13234e))) (q (q (ReplayFast.packedGroup 6 0x50be36690d49ed73dac76a542d90a23b52a15c62d21e150a60c79062a84f164c7fe5425912e212c866467f8dfe19faa11c591211d47168e288b0a3bf13347d6514f8fe6453a33fc6110cfe225c7a1914f918a477a308c611229d488699f88c283cb07940f0809b019d226e910889a945b292452185931459508674d8e8709da3572a0fc19f096d02b604380d701595076239855ca837149c29284e108a53e4638386591f2143860c390e0a8331b2c2cb8744a30701ec8c14f218e0e196479054178b024212a0ac59d0e89504e0be85a0a823165c7c153658b3610240c79364a81f1b2c2ce8328a81b0ce41f29404a8170fbc1498dcd110608947bb540983ba1cec0ef511781f6050c88b53ef8a6a4fba834d34d20d1501e1f5909aa3f716148fd93f4a80b101c82045db8caa176a89dc6b322763c020c6c18d18154fc6365865927e1500e43b885ca8031a9c31985c6a7ff16743a453f18b3a4fc29c5c4d727154ff62c288491da94df601e803b0b8d4d669ac937ca7f710249f053f9a1320ce427090d526fa060c11490149df33be476a53f788123e5a9fac5851ff94d5e2f19356a7e719649f8c40b0e91174622185d0a0a30ebc82853ef888614129f6c5af0c96120c43f53eb8a6a4fa678093e7a7a213ba9f2c04d202a014c08953e382fa10529f0c17d21c14f7e19e86908d4b1b1c3528339202e41229eec42d09290cf619d833ca7b74bac34853d989aa4e529ebc6110cf60eea9eac8550bdd4f4e3519336a0930ce482453d18bc610a42df53cf85324f3620283d0a7971b142ed53c98d0e1a2c37b53c78b1e3ff29e2c47f10fd4f0e329887e8f8b1f143d753c1809601342f053bf8c420b4a9dec23f27771f143cd47b18f62087289cc6b522714ede35a93b6a773120424d53b7866213aa442c23d11094ed6102824c8b9f19042f286b10b9d47b636591eca7670374331860b09354ec601a802f093d3f767ee81ec9a5f022406e8d2ea75f18d42df5117a22e04a29d6c0fd022d3f5e07e814b1fad4eae6ad81ec89eb00c401a84f4a753179435886d4a74f18d42e153a587f246629d1c6450cbd4e562d793949feb009c0148ff4a7430454279539f90d222ba063c0c701ed4e762d7864b10fd4e6e26f8690a73300a421c93369e031a5c78053518d2e4d429c7c697271d4e5e322865c9e031acc780538ba7164d8a9cac6bd112d4e4e851936121da0a449539068a7231fd485ec7d310ee0bb432f823521794e3e2d786b1267d4e3632a86c90bb94e2e381884d10a6225c7a18611078113ae34b84eaa71311cc21e5361a1da4d829c3c6190c420b5a9c2c41f26fd4d8631b90a326c24dfa9c1c2350bb94df68ce937d0b814e0620f937ca18f1acc863537fa146046c9bec47508794dee0138190a6f3043c0c850e58d5643929bbc0ed01714dd60cc82d6a6e718c443f5371844a0b5a9b7c41d091d42461f19090a6db19143314863847a218a895c07922554dae203936985320f429b3d2111ede0f4a773c6ab1dcd4d961ea861f0c421d243448576a207101c881536389ae12042b45361883a188a9afc27907594d76323865ea6b717c436285dc9dcf18d42df8ee70b814d66114802aa6af474c2df5345a66e4d1421e5355883a10f2999c40526654d4e35185f120f211a62e085c508d2106c31a843ca6a31acc29a86d6a69f058c092534d809a113c015534b8c3a15da9a4d2a70b7e11bc9114425884a13a28a1d1430da54d1e1a587750a59488e91185fd0b7d4d1699b808108ea08cc2e0534382fa0f42431c6b10c8217942e788630da94d0663e88a3267f1c0426b88949dbf170476f85c6a67b0eb41ba533b81ce0cb299cd2111ede0f52773c2291dcd4cde2e39223046540ee81d85daa0c70a6420283d48fdf1fbc26c859120c6230a3f3c38705da1f4c3f351cb8d02472a99ac5e30cbd4cce14c8d54a42b063c90a40d3a07a034c04e83d28273040c09c4f718c1a3d6219ec68f067a3dc42bb531d8052108c98e5331882a103c0be932f8672413a996c29305a14cae2378450a07f120481f51dda3ba197a994c17f0aed3ea631d82931f5141f683e8f58a1e346fc7d790f0a39b0ccc1ec91cca64f0e4c35a86d48ba316bc2e845e78bd2179a7bdc47b1ef535fe27e8d7ea1ab1c2c86a487b8dfe21ea98dc62726354c663139318a567052c9595289828a4a222a4c14f0a910db60b0836ca4a7052c929532588d615528e8c58523a146ae0a691aa8f9311843e445f78d1617da82ec6bd20b9405e38590169dc3120477051e38d76478a98bc6ab262d43b61f790eca5ef119c97b514981fe4522950c0ff2541468e0a291a2a64705448dd51d78c9e475a8a7c607229d16a62c185a8a073135c81c47cf8c8e1f3a98fc335263d4c7632a931ca41f190c907530d82ba4c327e5c0491f95498e0a69262a4cb0524932523784ae48da78ac1451e2949460739250a643052c08c515581ae455210cc2610431080e2d98202a62b1b2498a531381da4c4a987c15d261d4bfe23792fe8ba711bc2e9528781c64a1a8b9c27d22e54ac613892b0a24f095c893519f82c2467a457c64b115d45be235916ea23f0fac88f4a718c4e29c244ec6b7113922660a1889891031c0c4404003807e000a8bac0e322e946663649198a1471aac851500f88d6403a795c2051e550de62348378a3c7) (ReplayFast.packedGroup 6 0x1e74894c7bd0435316e1eb8611050a478c3218b9e98630fcc3088ae28cff0f5c35a83fd066a19fc8a788310fca1f7c3088393264e0d6436b838901f6119c27d8c308c2344a41eb869718b60ff435a8335229a1844578913917aa190c2db88c710ee479c08d513987ae29ac14291e30c9e2e4a894c3f30d2e0f5c1fe86b5066a19fc30884d70af62b9a7d3c58d0b4d31661428c589ee3193c2c9873098b71ad445fc33507fa453438888bf28a9316632191e287833dc41e04c538b5e45fc7d343378b660cdc3d941138c6a1aac2df84390b8208a4773901525d604840bc81350225259614991e88eb70e0c58645d18d2e4faa1c1c75b0ba20fb43ad83831e151f3ea2294108eb7512c3e78bc8870717441c1875b1b611f3e2e883830eb7102450f45f38d564d622e8c5f307ae17445a2833507060fe434b83f507e6298c5748393239a1fd43f9881f0fbe0d5c10986a70c66171c2bd857d08522ed45bc84810c6212522f9c5f31e1617422f9d139176a135c2e8945b17864e541c187350e721c1c5a283350e06259c4b1896912ca1ad41fc86970d9e287c2058aa50516191c35386330afa2de4240938b225205b40b785af0b6216cc5e0875b26821eb42f185f50be607bc3e7939315d20e9c1c981f718b51f3e5e18aa50c8e1ad41fc8a63064a0c4c3e791dd18b20e040df8c52a27315ec2e8ca1f28d22f1ca2d8b4512d2259435a838307f21a5c2058aa50ba22ed426b913907b60f745748a6321da15fa2e8cb45066a1c0ca20859b1752421426a8bc10ba22e2aa34c6cf0ea9516e5a28bc928b651a41eb861107e62ba2a34d45b28cb36c4785545b9792512e1c1869728962f1aa2ad14d20f9514e26b8eae917f22c43068eff117d512e1fc8fb517854f1e3669340a38b00649e347178e2e0eea757ceaf0c02181c8e2870ea88f187418453198c864c629c1c6550d924e0aa19c3350a0d4d369a685e0a7df0f4430f940ea7d3189c38753c780d204929dbc2791e3d4e3e42584d70ad2183c99f53738092011c0ee53438a6a1a5c9f453418b7e4a9c43c52df902e0042869c4df21a518461c983fd066a1abc381914f0c224eda866c23d0fe61f941c3507f88fe197483f84bc83e322dc45888971f1243320f7c1ef00b207c28f6c5af23d948868118f511ec547b62f2913aa18f056c09d4fb58c864c6a780c28b28b1218e2cb91ec8a0f0a141ee94511f5e0eea1c1c3830a0e157ca2d450790c6141c1c18eb187da3c2a756c2991c570fb49a14863976a1b3c3a985070706218c75683ed1c553ab65d485350d9e154c58686b50d2e0cbc19c8ae9074e0e4c9a093509c570f3c0be8a1e90c72f0c2838383161a25a44b286970d9651945748393143e4c549f88bc110c62a9264ac703050a230623f93728a0f23045a28b0d0a0e2f241fe83350d6a1a5c6d88bc30b6e32549104db18d9e1d4a651cfb5118a225c303942491832ed42bd83828a0f2c345a283350a0e16048cc8bc1143e23045d493f1288e2a945da8bc3047a4e3ca2548c18a0e16048cc8bc10b5e2c3419a8703227617945e14507961a287c4608bb50a0e166ca199315154a2f045e183fb047a17947588e2b147709c412845cf847a173a460c4d7143e2c3419a88c11f6e2f049c7883914761d1436592de94772c3435a859d17524fbc5c548c1943e2c3419a8703178623048cc8bc10b5e4e3c2f2886522763e9c5d493f11549230658683350e061ccc2ce873717523ab45c545078e061b3c2a98ca317510e0e4b489651b620e0c2c08507242e287a283cbc71e022f2458686b5176a23045c543839b622f1c7808bc90d9e1d3c37e8b0d0d6a25a44b28697211e2ed450f91e50aa62ea451d8b8b09aa14d48638f63194a141c4628383112d47960c785991ede47926d8cbc71e022f24367874f161a1ad434b8b45066a0ff464a8a3b1b622ed426b8eae9b632f1c50f8c950dfa05fc2bc8f251b622de45c5847d0c5a408c327907d11720edc43f4eaf8dfa225444b88c3116e3aba863c8390ec21a5ca294f01a8d25152756d3c71e022132651cb0d066a14d426a86b50d2e287c2cd8ca31d5a21f43d9883d1142431c1bf86d6a8d31b3c365943b0b3a287aa33c6af1f29519635483e721bd50963808729118a5094461513b8d2e135489d53eb89aa4faa9f4c7b3105a22849f44a6f8c5618a45375463912e21342b1546189e63d2c2b1545f8dfe16bc3249128a72b18a49ca545d8d520fcc392545b8af62ed29cac57d16f13c0626a86971e024e545e054598ca611fc3b253c389064f0aa2bc2691f3944f630f82d49d5f44f43874a3b8d9e154c3a78ba90a6a3aba0c2c185091a15da2c8c591147540868108ffca8ab1b3ca2692de9e031acc29a84d5107620c4282907f1e01514e811857916f151461ee910691370f6c44d50b9866642e48df544f9e66439a96fc69717862ea45e092df171551363aa8fb6a4a309b4928544b90ca173a2e8c23d0c9a1742a23d44723ed5106a209449a822511e0bf9444a8333a6c74f86d11cdd0f16a0c9411078a511630e9438a8871b2c3485441a8321044a085359a6fa4d62a1fc3610d214f5e3f893d7075150f60d08576a8771d543a2543989be165c2bb54378b32137c384852703964f7aa1ac03b00720ddaa19c65923ed50c677f91cca3ef1b2c8fb413982ae04e243dc64910f5)) (q (ReplayFast.packedGroup 6 0x1c74419881d109a222c4478bb9229e2dda3eec6b5066a20bc2c187dc8f671aac29a86c90caa1a5c35a83350e0622543d9913b107220b42f184ef0bb61774214843f0b8a1414114822f0b0246649358a2690170cdc35a83350e062eb45d886a70c660e0c40588330c02183c303881d1116453c2be8b74a0df14f43ad449da0de12725f4c6a70c66202e29e8697112a2fa22e8c80b1062174229ac3370d2e0f0435a86cf066a1c0c5d984d50a6a154c3a98ca5112e22543d988b7114620b49a884ef072610a457990a30d5629b49a194510c662f72838c63326f927c6039803b007201c41d6836e866f0cdc4f883b128821b3c2bd87549f5f22e440f8c0a98cb01ec84f418d88fe063257dc6410bca433a4f8c3c114521b3c632874d07822f745eb898b130e0cdc384869702fe15e41c18f25172a2bec263853d08fa188430e8645117232744f8903715e64d845364c658af60cda57ec8590b4d22ae7d78ff2915320cc42645ed8c8219721cbc08f22ad0e2605b82ce866f0cdc1c486970d6a257c4ad8bb915fa0e0c29e88a9177a189c27988b9116e22ec5c4887710621d8c3228f3d0dae16b433185ed0bd60e5c62d48a9870614f4269833707121ad43538c65176e19042f28f3d115222ac43487630b9e1734551843f27e241c4897c7070d961a44296834b21af05747e6d1b7026d319619b83890d6a3f342f18f3d10623192838c5810b4d31963658c6515464fc450e4c658c8e31942be862916ed3f3631986a70afa4f1a57ec33707122ee436586970d6a1b3c19a83830a7a20bc2d786010c0e2edc32a8afd177a1d542798741117616047e64afd866e1ad436586a70c662bf4419c6330d4e14f434b880b106220ca632c6330d4e2bf6445857d23ce4d02417c7030d2e14f444b87b3116e20b445084f309de3cf45de87e38852178c81647dd8d6a1a5c29e8335267e216445190d687131a5c35a84d70e060cd41c4870d0d9e13cc45b81f1218616041c187550b0a42145c644f38e1e1c4c81190c90c4e0f6c4ba897315da299c8768b7c87130e0c35a869709ae1b3c19a870307122f5451387550b3a4fc48428aad15fa2f3a1c4c53d0d6a1a5c26b83350e060e249f88a230afa285424086290d4e18cc9f385af0c0e44bc83843898a7a1ad434b84d709f21b3c19a87030afa1a9c31993e70b5e180430785b10b66181c83885e31e7a22a445188a1103e21dc425882f0fba4e3c3f193f509ea13bc279816f02da10a42e3821322f251141d391df072631941ab8043076a1d641c487971131477e56f91df15d951161188b8f23be197c9f5ca9b06262962838d3c70b7e2dec2149070a7cf14f426b8697267e2fa2897c5e3219f47d479e4c5395da2a341898a5095fb179462949f18d6a0e4c1ed912f0dad0cde1e08bbf066e1a5c1e086b509ae0e0c29e857f092227c4300860f0b622f7483288b71162202c4188f8909e613bc79e86d70ad211942188397072605b43fe8793022d27c638183350d6a0f0429e84d70d2e4cfc3d988a311621b5c1c98afd20ca432431389f095fb18d457e4ff3866a3fca57ec4d70d2e0f0435a83350e064cfc3d988a3105a1b4c36b84ef0bc60e4c21490cf15f92bee38790230c4e2faa4f8c9f313e22bec8768a8697d31ecc451882d10674f9c79e433787820cdc5df83830a7a1a5c1e086b50d9e0cd438184d70afa1a9c31988330bc63cf4451882f0fba4cfc27784290b8e084c5f483f315e60e4c1ab4be98ea6323a19bc3c1177e0e0c29e84f90d2e0f0435a83350e06135c2be86a70c6620cc2f18f3d11462284417933f271e1f8c19b84f509e616c41da816f02da0e343ab875d0f121e6c44c8389072e0e4c08b483389ae16fc21484ef106620b440f88770f6616bc30393c71796477c5f4515981f645629e8c28b07754f16314936ca3c72f0c2c38bb88b6f2e242c38b8a87830ff435a83c11eb2193c2db8b8e8c2318ec3a9945c87830f04308917d8e4e519260cc7531e150f06461876107fa1ad419a8c190d2a478c1e08a5d28a6408c530857914b10f0660c917d0d2a230c3b088c510620ff435a83350d5618dc08d937d0bc61b4c9e893c50782514c4a990ed16e54f4634a857920462de429e8b72a78b1aac31b937d12c2408c8768b76a2fb30648be83db0d2a230c3b083fd0d6a0cd4571945320462b9c2bc8adea72b0a441254c19a72a0e0c60c4ed98d6a2ec476c8af0a72b2314464876310622e8c34b853d1726163486b53938cf23ef29c5c6290cc54d5e321865c94e718a453953278c9e2302978c58d0b55435e35a86d30dae1b442d34eafa5e207aa1c6c04300820e3224cc65d27a212622b0c62d27890f0631690d720463abc2b088b11da63bfc1e051e387ba45f28efc6290902453e9ab865ca2531a6499350378e060a14315887e99470cd4381858709ae328a76cc5371db1316e0708f9c8f2340dc398467f9ee2164c8ef43f18c760fc2308c3d70cfe45f462d861123c62bc2308c3d707fa0cd435a914f10621f943ef861107261a64993835906ae0e241c3825d22521e448bd512983fe44a29acc5370b4d47a6233876aa3c70fbc535517d8d6a1a5445f51398b0e3ef2618c1ff22fa087233fc67f0d3230c233fc3d707fa0cd435a914f10621f943ef8c3107264c9c1ac83570cfe1b5c1c4838704ba07fc29b8c5b1132) (q (ReplayFast.packedGroup 6 0x1d844c989dd13be2cca4c9c18f0b0216344ca899316673dbc9b383d716d92b2e565858d16423e0455c4acb95963e045994b6d8e122db46038595185a44248694b6d8b1a43bc5f848f9a05e02fa1e5c18f0b020f2c2bb848714e223e44ca858d13bd29c64c9858d13b923e69b3933907ae0fe47be88c30ec21c4c38a869d0c5a29c41f18af48797172434784df2852196c47c8b6d07961a6c5f8859518292db64df8595132923e64de859513250f2e2c0818f0d1e23e41eb84df0c921adc384921307960fe483e86250c5a188c2438bdf0b2a2f9a47cc3d3079e0a4c1fc8f7f0c5e23e447b936696d328f45b68b690b1a2d5251eca3d28f6288aa3ec6a30be21ecaa3dc409169151460bf8f248e434d9c7b787211ee128f6a288b49147a061c8fb4a3d945e291c2c48a3ca8a316045a49365831e4d94345868f28a1253e4a78953010551e60a49156a8ef0e0412152cb809a4b2a9efc589098e3b0a8fbd4390c3a47da933c15b24cd111e421854c818301943b588170f02030422342ed8c9a0bb29edcf890cf23eb2756c4051d59452e241914f1fda131238bc3330d3a1c5a7a4c6bd1e9142063558709091a4f6a7b8c7090d213b3e355870909be165c36593de8fbb1afc3ee472b89ae420230ac6151ee1127e33c866b0ce619ec7674497893e180c24b466f8e5651dc337914aa8ef3d64334872aa8eb0ff4907532b8c4e1c427f7c5e10bba108499542ed87f63fcc11e8fef05d951ce31390f0a8e31aac8bc824b04de0dc214ec33f053a0f52898c26f226151be355837706e609d485647ff8ffe0c927a4c64b1e914e6e384939aa09305f48244c0597ee301299ec6ab00e600ec01c807126794d0e9a18b0e8f671b2432a85350f66177258ec5830b122c72601c5830b12300aa36c337167951ae2ce93509bbf377c1285469a8d22c42a32d465168151a619b8b48a8cb0cdc584545b969a0cdc58954558af22d0a6d6c0431b59514e2c1935887130fbc1c45451a6961d22908cf61272d476e9cb91db1e750f2e1e592109e771acc79d4f018e063c02a27c1b1096d02460488b14a8972dbc19b8b38a88b0cdc581542f8bc610fc29a4b5b87fe100457f4b2796b60f0459342b58b56038406e82b4964b2d641e08b24a1073e24841533fa7ea1336266933ea4c30c6c18c92608e5f3d44397511d8a62447245fc3dd117d508e2cd93f2a06740cc7fe46778dfe193c23f887f0fea231c33b83ba9f5f3ebc82f4ca38d76328aa0bc6b9284519fe35d867ea82b190c39753e7a0ca22cc77853e3a20a3eca9e6d44f20c94ece26b858524014e7e9cf884ea73303f4954c14b25514e3e35d88bea6f3189c83253518eaa42127fbcff70f114d0e19b8b46a0af1ac431385e520ad4cfe32785930e514cce7af8f58a62f1b1c37b530da5da4de2973c0f106594a7e23c929e8fdf190c3f752e18b123bc2935c58b0d723e52904c58923cf189c2d388b30e1d46363578728a247083c1a150478b0e423a81fc3310d3e22527e1c66d0e1d3b5e36187489b5b095c7e14c7f8f321f0c8c64989810e02f22edc491254d15a609e81370d8e46da143ce631aa213b4728421787d242aa080c17d20c502460488bdd103a2d3c6d88eb0812320745a78091177e061c8238b830d2a262c4c3810107ca4d9c5d28bc90b02448a080c5db0d6a040445b88310d2a2f2476b8ba48203411c85a8b8281232e540808aaf0ca615a457983310bb61b3c1d3904717061a5437e870d1312261440e8b4f0d6a28a40be82170e9e42d463f8dad117207c4414856109ba136c1448d1d012247b210bc287172904062b48af30662176c8238b830c5a2e5434a881d169e1ad48f383d707d21c4453688b70fbe0d5c10b8101050f16145e441018c5a1c4445c86fd1312261481f81f1020219e426d91ed050e23043228bd6a3db1d743d38170a3cf20745a78a2921570a640be93cc8ad3411c5c18b95103a2d3c1f291e70ad24ccc514456986720f9423f862d0d2a1bf455791df14da3cdc2d7867917a21aac855898b130e3eb42b4858f02d650bc5d951e7a08e2e0c34a88b92045411e8238579177d411e8238a6d0d2a2f2486488b11f122e549fa8ba4a08f2e5440e8b4f0d6a0a4c1f48579177e2f245d28585208e4c5c2ed51dfa1f24f8c827514f89b2163c7d650cf88c64b9a866c48110fd427e7ab92290bb942561ed8af29863095c6184fd38c6a4e627d4c58724113da636594149db30fac7d44ca5821a4c3263ec70b1ed10d6e351835a97d31a6484a482f809a4b8240ec33707822e92405cff31fa6173a3eec335219a3fca3b7c28b1e7e3fca38ed0c30edd18061fd89fc8bb70e4c57945358d92176a279c27706dd10460b581b287071d042088744866f13cc26a84d7066e2e9c38e86010a6a1a5c35a83830a7a15e45ba9023116e22ec41887631e7a2eb42f285a7282e2eaa3d9d17908d11c76300870d28d1094e10582528c030cdc27984d509ae2ec42bd8ba689e71804837870d066e1b3c2a984f30eaa3292279c6970c021ad43818335112e22dc27946a981c24eca300d06f066e1a5c35a86cf066a1c0c40583830aa618045ea875523da32945e788950f66228c76c46018d6a1b3c30083a70d5231f42bd857d07262b7c5738833109a4092354c6b5066a1c0c5f446018d6a15f4354857b0fba18043078607194a) (ReplayFast.packedGroup 6 0x934683492b8c5200b400a807305be0b8ca2c824b18d1249631084b692431a749f4491d87f643c248cce4919a60abc6fd4901805a24044778313005a24044b6893112420bb614582ec91b3191c9c845dd8bba261a466ceb51a3d22fe2418f4527e9177683885dc913b21dc01d803d26fa171431293348fbf1aac77a45dd8bba260236ac03b007a4e9a2eec3ab0bba01c4037807300ea253c4b986430d364c6c490466f8d363ed2275c6b909d5177620089208a830f7433744eb8b161ca21d5c02d12010d663558ff0860f12ec8aa402d89d600b418383591ff20a3c85b88d9124225cc498898128ea3d441d544eba98e0d621d5c3ab006e00ec995905f07ae487c4a04359805a0c1c85b88d911de24841d5907113020d6435d88be87571a6c787438b8c86197a183d0b7005a2364038806f007600f40398075122a1a7c1c590710d4617142e385f1130225cc19686170c3625b47bf83f9060d0e2e016803b007a42821accffb126100b6016891d11623b4c45b88310fca227446c8f0f12f21a5401d803d0a8217142e186810d0a185c1c58915123a22dc41888d91e1e25e434a86af06b2278c36b43599e1e28f41ef807300e200b41d5891d116e23644bc86950d5e1bfc01e89210fbe0e4c19884eb06b213b463c438b8d5e24944d18919134e17741c9833128ce08d436b8581071614bc09384ff0a4e26722a0c91d116e20c478789790d2a236435785e30daa278c48a802d923a22dc41888b910ee3c3c51e862f11b225e434a86af007600f41a286ab13ba17142f186d50da600b49ab893c805b055401683c1124a233449585410c86498432f491d9e1e28f431789790d2a247244ecf0f147a18bc4bc869521263c3c51e862f12f21a5444e891d8e220f5c4f88f0f147a333448a489d91b23c3c4bc8a3d0d5e1bfc45b891d116e20c445c886911b23c3c4bc8f7d0d2a1abc36a889d06fa248248ec5af007600f42f185e50b8a1aac49589a7123a0f7c5234a3d91de25cc14788d91e1e25e434a8037007600f432186270c6e0b4c91a830f07ae4cac45c88770cbe178c2e149e3872624824eec339267927567d38ee9147919d633a8f94939716343279206938b13648e849b589b2264631391d092bb189c38a48d992ba261c46c86c327e24b949f994230e96160485b8991128e26d44b94991939626444ee89e30d36189c81049b5936a27544e293f50a6221224dac69b0c4e408488589b4a21f189c88550a18d4642824aec95d12f1442e2c493e692bb257485b8931066e24824aec95d216f01d4038807300de253a4aec95d07da261c0d08755221525764c38407221e0a641e88f8f030e16047878fbd1242257448a90b712f13c3e8388980860f3c3c1834ff987c63fe24c4c08701ae45744c454c9851e0cb282bd06f20ad41ce199869f0c5a41ca7bfc6271efd41c63539070a98f0fd4147863b2469531602580470c421874186516181d245820c4c1890682418a8b0c46b0995086610c916124c5313e0a28c4ea16f0e4c85b4eb59d6a12ec75954c389fe04aa121c1ff00ba016c3e387bd10aa090c92b83930bdd530620c8444a77b4ef409454bf81fa494a9d5c4611f35047e9d5811e9ddf3bbc92052d9a5b21d9a97dc0e725f51db607e876c9f3f09f47cf54bd9f7a2e6aa5dcfdd249152e638f87549e3f09f478f515982864562a5bc58d145952d63e38784a967140c8ab54b187ba1c425faceef113123465fa88d0a1f7056487d515da2ba02a2a57c0dd254123f61c288fca90f1e54a4354ad9fa24a32a55c4770aa952a623b922a8a8f151c837854aa94f022406f80a89147228c369400d8f561edc3c5814d04c20d4408b800d043952961339186a947021c054549781fa525aa50c4f91131527e06b8988a93b06f40fd549b808609743b35499801202a280ec0fb2039525e0a58116a92b0abc893423f84b60e0411f4eaf81c23abc18e5493808e012c18654918cbe3d84995548f81121f52a46c0d9291702f4a44cfdb290f1ea40f5544ba896308aa42c07f01020eb2a41c07f01020e92905d20b17ad2fc60b08bf0a9031c7c3a8547f81222f6aa3dc1c31e2550d65a783fb162950a65ee9347a12a2d3a942c2710499484e86c83f6a3570d448d54c0d8c821914606520b955e0c4c53651ef98ca49ea60dcc1b1789437e355943521bd463606e9109829607aa60dc75b1835436e3ad8b9aa1a712042418b709f8311dc7e0502f8c4e3dd27dec75b1789335679990ee999f2a8c1898a609867397470782ab19d930b631b85f124a9305e35785870d2e41bc841920a982b41bc36b4bf186ce0e925f3c62d0d2a17945efd1ef20452db669584bb1d7d2da675d8ec91c6a1d2c2e585fd1d8d2cce36584df14e12b2e2c28afd10961d8486d8fbc947b193c8c64a2f8caa1b249e049df96260fec55649bd80764a124cac46d000a145401384508e43333c66a826f04950f2e51e8b6907961c844ca89bd1866162c61f49bd87da061c2c089df0b1626f44df936693bf27744ef93668e431c844cac57b18851c8626f8581132a063c5c7858d13ba277c61f8c170e421d6c3638bd2879728f41e58a2e94e30124026852c948f0cc41c984ea945f2f5c4caca470b1a28ba4c9c68b268d0f2e51e8bd716d2063c2c083cb243229c490b43cb96d228f420283cb031e16045e58acb1186))))) (q (q (q (ReplayFast.packedGroup 6 0x381e0178033006a381c9898ce0a3871b0c97251c181da0c9a8cec105269d13d626b84f4a2972cec1ed8adea25b03fc0b8512985ca2cca886c381222d309606f8259184a529a7e0d23706a61eec3c789dc904f1af4221864b0b1e120c26c88270979004e0098fc09d9f004c7675081802642020fbc01303ed442e00992caa1db004c99c5069802641a286fc0132699044e0098112a1ab004c90b50c580264d9a0c5c013031542de00991e4a14f004ca1b50a180264f9284cc01327f11a9600986a4a127004ca054ee780263b9a83fc01326c10cf6009833ca0e3004c90a4fcb80263f2a7bbc0131eed40ce00990eca043004c9754fbf80263efa417c013105d3c260098f08a02f004c8e04f6f80263dba80ac01321a93fee009912c9ff3004c80a4c7d802631f27f8c013202d3f3e0098fce9127004c4494f6d80263db245ac01311693c8e0098f229b8b004c6e24f1b80263c6a015c0130055020e00980829fdf336c1558e028147028c2474fed8e0e510a7f2c17d08124fba7ecc251215e09c437c4fb189ca137c22c472f8e5e4caa7d3c6590caa09327bfc01308ee3ec27bec14702513c3e254822d24e13bd624893de9dd3160c90246a98c521aa2395c7010e55313e07f8c4e9d6b0ce486f4df78b1e452a38bc3db0e2d264e34789929b5b00cc6d64b278eb62c9a68fc69b204133be34d903299971a6c9d94cb98c5e52c2659c727296d324e072947a98f318747f747dd87f61f724eec14313b931be07e924298d303a40664c6388ba530201dc46d0075313612b92cc966703649244afb88124d9257bc6ab214d291e3559098947f1aac8e143718d560dc21bbc6ab06ed0dce3558372947b165c59946838d061a14340836c86b71c1c1ad4a378d622bea0f8c70103e128d635b945e8ac31bf42b04a338dfe4c9a44dc69d113528b638093c28f9309743e449f18b0e3b724f7c6291815278e009847b04f63f3a4eec0fb022d23be0a180fb0a0623bc86249a7944e283c1ee89f8934728a42c68a16933b1b349e0498780ce005c1fa80b89303054c0a886d692f314047614973809a012426f92ee92db01a403381fa913f40947f6889e929f4de47a8926a843307fc10c43758d560dd24a3c513216125067ec8546927b24f48378bc50a6228fa49eca35146614dc51b493182b604dc09e851f236d24aea5b8a2d0b0a291248ac013253d240628192a091f700bc96c48f781b252ea477c783102602fc005844491cb097c17092cc9183106422e8432913b09bc0b0835f0749219e01780d70ebd15660b181250d56467c239855925561b7c967841f06d91d360b184730aba155437386df0dde4b241b6919f09c24b3a390c0dd19d91b56221913e8bbb01ec03c85fc8b9b173443384bc8b2b1a5434e8af689e303749514499806200bc65944139436288c50a847f0c5213c4514859523ae3d8c51088c70bba1b1427b865713fa126420945dd94462854314864514523d8c46388770cba178c40f847f0e9a474c81644f19446286c2ee84f1143d177650d8a1f10ba4b8450c44f18b1218a4278441393fa283c145870314462854314847f0c8a28a42098f6307fe231c43f84c719251266314847f0d4619142ee8a290dfe16548eb8f631442231c46186c509ee207c41488770ec2185c30f93c51dda1264187831310fe029c4fc866b05aa0fac1eb932b144d1776314874b143e289c8858a1889e320a4278889f144113de3228877105241fa1c3c8310fca1ad41c99129070e178c9c144f1905221dc9cb942f08fe191425e439d873a1fb40974455a04a160c7c4885726b10ace315828306260aca1d5c463085d0d660e5905486ab00cc88642dd829204aa03ac4f70cda13c2039c01301063efc13d86f280e3004c07a8f091f7e1bca037c65726b648a49a9403d802601247f2403b8a2a00140138454806f0dfc920402d8c2e187c16b4013805a24c4009803d214623bc01b8f0f07ba00ec78783dd07563c3c00986ab12f21a544b987110c8e0c4c44e88b88077004c01686ab007600f42e285f1120225ca01bc013007600f4312919c805b0d64009c013128200b42f186d4805b25cc1d58013122a41c4323898112821a74313802d11de0f7c1899490805b00b40378073065600dc01d803d00ea18f41698621099e12da009c013128d00e672985cb1c29004e1d5801305b9005625d8e52802701bc016807300e20c9c03a84910996004c0678915006e00e4189894f0556005465640398c620a0c037802d00e601c4193865308fe01d424884cb122a41c401c803b18de353c6fb8c6d06aa0d4c1d488c1111222e4331871113dd0b76038907111ee0b7447d4015805a00e401b8015007632e46658cd106a20b8c39040719256245403780750922132c009802d019e01c401c8073129e17746778351074a34422eec92b20e227bc31689150d3a1bf403780750922132c47285dd05ca0ba449e945911621c3a49ec02d00de01cc1958c6c8bbb41c44f7862d0bba245487893f71279253e83889ef0c5a245434e86fd0ca601bc03a849109961774009802d019e00ec6318cff11ca408c45c88b10ac23c04174893d08123812495cf0f05bb18a448a86fd0d3a1c3c314865308fe01bc03a849109961774009802d019e005403988b9116220a443b86630cba178c49584c1189a10fca2c853505ba) (ReplayFast.packedGroup 6 0x44226fcc26104d237e2a71c18300552b5e2e58ad69aef01140218d768323012c1368082814310340508190a9c3395c6e785a51cb12c065808ec8a9bf19643114df384c609746f954dd81ae34aaa6dc2eb131135b60a6814b028635b2a6ccced294634aaa6bc03524fd4a0694080b8a9ab012c0414e4f9cb611947274ee59dca14d2a69cecb08c23afaa68cd0f22aa334aa67c27304f20dba67ccdcf01ba3342333c66719f2035c6624cad995a331c06b8cfa995b037406c8cac9c9738f41bf8e4aa99b396c9d58e529a6b05440a28d34a6af011c0718082a5af03646955135a26a3432654c47125ad199e06e80d91951104e2098a168ccb2d1c59e88af168117fe33385ff0cc94cce32193570d724cca96bc0ef25ad532e04d81b2a46b48d452c54c786262aaaa61c903062623c23ebc265029a1f5aa60cdbd273237b29e0c6572781025e04b81b2a97716145c84d71829635c23ebc7d7063952de06d8cfaa96317f45178082a9431ba43aa549d997a0ab46c4531b8e0e04ec39a91b69faf36ec7eb8d629aeb32f46ba931b1acd33ce01f8cf2a933099c7ce4ca781b6037c6535493a7e6033aa31c0e128c552463768754a9130ab4a51547b9dae1d526b8c14f028635c2a33d489017d34de0a281531a6d518e06d8cfca5af4a0496b545fa57a04eaa21c4671f394eae02293aaa87f298c1898aa4823f052c08f54378f564632050c0a1061150be28e813ea85b0564072949ca8172d6c55754038c6e4fe635185bea7df0104018875f27cf1e54a508554a7cb11b428a855b82ba156a9efc0451f3932ce6598ca0a6ef059c9524cb38e0e1c143a84a9387fa0ffc5494a318b0a16345df492b996624ac5184e3f8d56387e1b186909c330b049bb4dc9808a010c6e44e119c32384413382591c3d384670c8e1104ba38fa70cc25b04d2099470c53c39c42096472053bd840a39aa1f0c34f07c14ae68c488c08fdb098495c439b82860dfc01b87ed0735305e26b8c1697df0d044c945cf97de2c645f985cf15614ed60149336800f0b8c00348ef897623ba9d9c2e5070a001a88cc1c322314e069c08690a6fb12ec9be47418e82071c3a14fef84c209946fd49198e9606ac78542a992320aa47f753a789362624261533585164cd29cad2612849432631782830dfa120c329939510fe213c45c8fad0cda43229cac6790cd64802519c88b272d155e2c6864f0c5a0f7414285570e2a19cc51988b88fc718a443b881f092a1f8c32e4f5d9eda3d729c9c16501e62452883c6370c453cce8738f33220d15061428540a7231aaca1f53838e021204331888910964e4c1d44013808e004a9bec0d711dd088620c88050861087e4ee878f0ef21eec110821f00b652629bac47123213f8e8378fe2884b15fc2748425035a107c25b5177806245da9b3c479099d1dee40b877aa34303d48d0536581f62ffa8a0c1670aa942e637e90b89e7316147644efba2f209c419d45c78cae4d6a104c5c727a6009410491408b1714c4935858b1df520e6221889510723ce21a1c0210685382e106824e965b33ec6e582e31b9d292670583511cf528e62cf88d11d4d1ae635d86b70d722cb22c8ca390b2229221a1c01f06853d2e19886bb28492fde025827101052dae9b09345087a2fda56ecf5f1eb52b6677d94149487191c3228641156d16462c88a42948b2b741fe8ad894833d2c76a4a39947229142c18a409473162c2c38a38966b34aca4f8cec960316947624acf839206ca54cc61b0c2e524a54aca9516d62cd41fd8ace952b2a5454c840116012a561ff83fd15292fde10485c680eb10a403a48d197ee23429b0c02700520d0a659ccb30b0e28aa61cc4e90db93016040807d0aa923464688c0518714d76301866d0ac54d4e395884ca69b0fb48d6533d84ca47aa840c48b210122ce2d588b30e2918e6350874b0c714ce636194229fd301dc1d24c158d2e305277ccef91fd14c9e993824aa66b191c3b2532784de09c437950a980fe42a22f6c6290bd92b46324864315a14c6e1559232a5df02240b852eb851e4e528d5c0fd23550cee1b8833b04954b6607d9242a59b12a421e522d81ae48b2965c02f01be3e6a7f1c1490a963f8c16e529f8d5e161c39449d58b1a27524c2c64513094986305860728c52d6e5ad8a9107fa2a5a91bc0ff02e543b60c390eca46b2df41898a9aa43f1a8c34852178e5a161ca164c7f8c6e4952004c031029603843af400784b231fc3c080bd000e00249de521582c64a92903c513038204e281fc0ff29853f7606b8fdd293d1cc635d872d10a2161c37f84d70ac6182c3078731207e230a902c6c50be2479635186f28e5b161c464872d11921aec2c394151621475e13593b4a2bb4a5c043915c812f025c05c50cd87c64cbc149833921ca18dc11893748bab175478849858b4e500c32e497f86264d724b8c7012199258e07a88cf0876133a31ac381189d13d636c919c853f18d438586231eba0a7c7e9802a893b25ac4bb8971240a256c27a897f12c62614391871f0afa24fc4a6945d093a1a7c48949859e161d2c4c285871f4a231c40f91d723c9481627a857b12fd13d627a89710af224fc8eb881f11724de44a644f592b625c427a894ca3cb15f449f51d7805e00d424b44f58d3613d441a93e8899711c426551d384ea0e9224ec02f006a1204314849d09e9)) (q (ReplayFast.packedGroup 6 0x247e201840908251fee2bf8f03180a0cb493d937722824a740e181bf035206ac236832927e616fc30c85770d1e0dcc668948b19b1100e2a986e10dd20b3476b86170e9615fc30e857709ca4e242df42cd859a06747ae82cd0aa61bb43748425080606842bc8a3f0b4205ec7734403859a07ec39d85530dda1d2c7ae84031e0649e493d85810af21f649148d7914111f661fb8dff15e22b845728ae3221e2ba225ac56f0afd100e0c39412859b154c37086e91eba0b340b1831c859b3d742a986e10dd20b340ae831d88761552166cf5d0af207ec39d85530dd21bb4370874b1e06301493d8581059a28246bc84850a6a41dc86842cd940e3c0c602927b0b020b3425984b50b7d0b362bc832d0e4e06cc1fb83b1053a08cc67c8d35141235e46cd82cd0496247c16d81eb0f521ebc3fd87d908060c72504d13d0c4e2c4a503c43b2281029624480a4940b282c5068a051412443c5034f31a526077a123c535271a091c18080f7221512167888e0b06e9005600a8d0c83f707ec05b84849e43516c5d14ea99436289c50b910f1431337e8108372890b12142a94c25a6862e7227acfa7220d030670880c0890b07ec0cf86e90e0e07ec3708f310352121439c94031f4e456a242c6d903f653ac0f18412884b01b403485548577502420941fb85761c1c2a986d90dc207ec0b192150aaa01b423b84250c7a12dc9c38489090a13d40828225005510962a98f03084a1b646028c2506564fcc2094c25857610947818c050aa6387c76b81fb02c6442c2aa847708b61ba429a92150dc21bb436782cf19be4c6c7888d77034e06741678f111c220a8c61294ef29cd309667c92231b9636846e78c25198d07ee0fd8f0324da154c37484a72805001e1c0800683f7154c21282bb1e06301470f8ed70dc21b6475481fb03663e2c1958f8f27e63c827c5c2bb0aa610947818c051c3e3b5c75481fb036618f437086d90e0e3e2c6a082950522043c25b84730aaa01a4a7941fb8c7a3014781937702ce07ec25b840b06563502754c5530dd2500c15d85530dd21b643a58ea9036615fc2b981870dc21c1c9a593889d53154c9bb940285e70bcc1954e1f8cb20cac45144259e0649ec2a9874b0dc21ccc15d87071d5213d490a81051eba18f42bc84b7084a387c9c34ea98aa61d2c37086e9180a3c0c39b87330e760aec9aa857f0c7a531c0d992ed096e18846a093871d520cac97d93bea5db15fc31e870725da043c23984a30aaa188c034829129e710e401554c78c7a301478193772282059c25b906b03f618846a09387038a0cac9dfcf1106194d562b7859b253a06ca9a5c11b1fe94c36945853499e70104679524f99f647aa7d3c47326a9337e01a802f19bd3c8632c87070c7a3c8498642bb83420aea6a9d06b0a6a4e34228802904950aee0d885530e0e354c15d4601840a3e9a15dc2bb0e72187c2a986e90dc2301430086171e06196419582d324f646bc39b924f03c2104a927c16703f60fbc0f3924f255918062a986590e6e1ce43a5937708e615540ae81e107de0fa45078a0313fa280451386011135488e24e8f9c8577154c37482bb2805465650789fd140243c4513513d960e2c145858d1f162542ce93d84b69ebb154c798c74b0afe166c2094ee5858a3cc2754d06b1dc90aee2a986e90db21b8423987071d52155403482bb259e00a420f80271eba0fbc7fa42bb8e0e128c15d4ea988e610f463f841d05753a560409194878f1c1c34883c3078e4d2c76b4d4f8c6e488a668ce4f1cb2353c6868cd11ca64df46be42b985720b1c3114d418c3242ca451c6172279225634c8895114534d669a8d409aeb35d46b742cb88da115a15dc2bb05953a26a638a68981b190c6064d9b9b363aa2725c3df14b1366e73e837f1b350b367258d7c857b0b3415e4d598c324efa66ccd591d123a546c48e931a2e3364230937ca9b72a741898a5a90170c4c5298a6510162952759c14b1f39354e0ae945e99f711942308eb2965b052c0a88d52818334146a18deb165a374c6f18cfb29e652dc6e58031029a11842e580c09c03204463142df854e0b7c4c44d5ba212356c04c4dffa9b637fc6ac83511c01383673e8e0d06a2358aa79cde919f612ec6f154db9bfe0d3c1a68d48a6f71ddc9694a738c4e18ac53942198432350a98dc15d26351db60a5876ca66f372c6638ddb29b633ea7ccc1511f3137fe6ff8d5306a639a2682c045008600fc6824e05857e0c926e1c633266d32de0188035005e32da67cccf91c0935b675e845d1d6d33ce0228cf2923f350c6ed8dd31b8635bc6d08265123d35066b68d33028e35026cac0450082365270ec25504a2384267cc0e119f1381667c80df198d32d60188033005e32d26fec02326f536461e4869099bb27f418989f8863b37f418e8cdd055638126c1cccf1b060c4c52c8a6908aa297a6c1caa1153611545554d799af239c46c883811c5135e670e8d8306fa35e270ec37f070a3872a78c37f189d53be0a281511b0553b604794669ad344243d5878b22f602646b4431b86360c5c52654eb81c60254a4991508433372c6e98da10432370a6bbc0411aed53a625d8e74a9cf35bc0a38dd2a26b038489a54b7a96e44d2a45cfe1203146aea438bfe9a6b052c69a43c38e0e1cd41e18690923f0dfc8d54107810e041ca4587ab0626247aa72c78b0f56) (ReplayFast.packedGroup 6 0x2802083c1eb02ee13c2050c0a1020e15e42d040a18aa61b0c04e92e5014245d460281070e0e06a418e81690dce0b3439f8409035a081a107ccd11ccd081e05b80b303621294150820f040e3c5a166c6c30e0e0b3218ec09d020e154c05086c325ca45d40d4859b063a1cfc20480b70166154c3838403094a0a840148025041e30e2201c5530d8602748f2431d8aa61b0c04e874303ba185c0ae8eeb0aa90286083855301424aac0b486e7063902860838d6303b607642a986c3013a4b947818c0506561d0467c84910142058c2aa910b08b641ac23d8cf304a236f47088ced1bda53bc47d40a1820e15f42018d630812076439f85530d8602749728f03180a0cac3a081b307ee1aac3798cfb014237946a940a18142178267dc09d1e0630141958cfa9ac7027460285530d864b94781832b0e823edc3a191af08e615540ae816919f709446a94403820e166c04e8c050aa61b0c9728f0306561d0467d873f03b2358c0d9840307de400a6b1c63d242a06bc6a084b6880718f47818c05065602746b1840305a645e46a94d638c7a02746028f0306561c1c251862325d6354e67c837499f74fdc3a085530d864b9478187070e8646bc451847307de15540ae81dd019e008c00f834309d2487a3a0c5530d864ddc8d78740994f03846534cd98c7a0b52668ce1b0b963952619d135296d28361c283811ce50b1e6c98d7b06fa3612083c553020e02746028f03141a0cb41638a098d4243d2163ca09180a3c0c506832b065a0a3c32c929d020e1c1c16381630aaa11ec383810714123c0c94e8a0d180a0cb41958659051e027485882c702c6155422d86c30e860bcc8d2926d141615fc2af8e071bda36f46ce8e371d9634ac96b814501fe526c04787a302e50b1e0d9857f058e15b43114a0d820e02747858f0324da282494e809d141a058c90a81390aaa116c23d8ded1cba367475c8ecb01c2099ca6b4a0d820e28242bf8f0324da4a7404e935522a228343778ded1d2e359473f92d7069e5302506ca091e064a74083857f26aa4544936809d1bda44d40018a0d0d561b9c74b8d651cfe0d3c5004a0d94123c0c94e809d24da37b436186cf0de642c40b4855508b641ac6ce8e5d1d9605141339222941711cc2aa86a31f912826083809d0b36281e785857e930f53046b2492580d601ca48fc27520f5041e2a981af020d21ce1328f9c8db303fc8a945f78d420fcc8ce40ed8d4203b44c38072820f3c0c60285f70b4215b40838707065a0cac16282b729bd041e2fb81ab0b42157c2638f030d8602740d8810701a219648588743060233e46b28dbd19da0dd407e915302d221cc6194107813a33e472e8ded1aca34ac676814b020d17de361809d25ca3014781832b1e0602742cd86c325ca17dc0ed80cf0e86008c01086170afe0fcc35083f5268917de2fb8c05013a131c2cd86c30db207642bf81b107e61a8467c90050dde34d43fd8ded19da041c69547fb898e397236ccc05013a1b0c0ee815d0aaa11ec2bf83f30d4240122fbc59b0a0f24642bf44b199ee041c661448988ba3e72209c0e700e50dd66f68d9d1b7a38dc31a8e7e859b46e40ee40a18bee02820fdca19144e27e42838a0e83cf129c9d7417988ee463a060c57909d102e656d8ae315aa0cdc57740a1a2f20dd204ec09d245e02740ce809d035a028460284251e0602740b1808320d6442c90a85530dc21d2c37686d90dd21b3c93d81fb059a02e4060832d0106116c9f981c304a238446bb93af19f206bc2bf855f02f233e46d08dd7198e373c6b781e581fe0ab48a94179a9de488a05cc09d242a154c37086e9059a02e4060d3af082502e60d381de800f051c00340a19e06027490a85530db249ec16687490cb202840d691ae8143028406881a703c902860f38412813b02743fd84b1033e3c0c04e87fb0e7212242a986e10db21ba40fd8c05065a1c1c05c902b0af203046fe930d0142382c348810f09d1028608780a0818307ec2a986d90dda1b8404e84890ff61c1c0d0857915ee0f240c086911fa613a205cc5530dda3c0c04e87fb017234d493d81fb180a0cb467c84890e961b6437486cf084a0b349f981cf081205e40bd8d5304a20b2c70881a10182336424e81eb0f5e533480c8ee71fc11fee244809d0aa61b64781927b180a109416687490c2e18743fd815d010611cca0f47fb9e060b342a986d90e92196493d84890dda466460282510e9615e46bc8a09161a2c7458444b1839649ba244c4130aa602743a582bb82fe15fa05cc1b9253902762a986e105764c6c16685530dd21b64370874b01720aec39c8a07013a1fea201c61b12490276781870703be100c244809d09624eba3fdcea9143d100ea4981de857702e47818c050aa61d2c36c86ed24f60b3476b91990cb20aec3fd94eb03c642c420147fb9e0649ec05c8553059a3b5c376874b180a0aec8cc8659235e11cc2aa815d03c2100e1288d7914090aee9bb81a9235d02e60fd8f030aa61d2c37086d90dda1ba416684030e721fec15d81b3228a02e400f8f3108250aee0fd82cd0aa61ba437686d90dc21d2c20187390ff615fc2af8f03180a0cb4367927b084a06c467c891f07ee0cf41ba8f7109ca4c6c9c4928b0576104c29a8d3527e63c440678e11010a282c6ca92231c9e33ec91a8d631d6e10b46b44a0b9b4237a46f194b31add))) (q (q (ReplayFast.packedGroup 6 0x34ea1e1ccc1197a091e07f8bfe83f7520438386e10aa21b1c7e694810e3e0f5c0fd8597132107ee38f86c707ae07ec29684df132107eea4083d70e3e1b840f381b1034237242858fed07860cbc1fc85510a9e0f5c5078a27143207ec24f86270e2a0fbc8ca88b71402091c51088ad14061afc3958a1c9b9347dc4c840c19c2237ac6e480c09bd72cb40f58f990f5a39f48c38e749bd30f5c4c841e78dc2079c2634de38112455a6e7c0d903d91cbe321872e85e709b41794d9b8e024fb23f6c14d0fd91276367849c9b0b054c81f497f8c5625fa6b6c627272d219e01f88669ad3095c8af4d63828646c26abc2651bf134de0a58d369aa711c49664cdf84ae4c02668ca3d1d9d04362fd810c8c0309ac3004afb8b362bea5b4c5c916d132ae32390bc994f0f9484c4c7d879231f263fc025214101c623b80708b9b192c2e648fb81ba23ea61cc69720ad2f9e3208be698371b348344b6d8d56429a417c70b105d2c9e36690de948f18f48494a318c423dda495c92b143d264650c8a17143e289c50e84d713212816288851703bd261e5e48b8b0b262ed2006cd651cfe383c00691088ff716747c147eb8d964ffa379c6c70d4617ec37947dfa10e4a9c29647d981e6133a3a3c6e925691c6e0ee851303c518e65e28b27183516de732919329a1156625d8e548a0f07ac75787a904ca3f6c66b949f1a2513d67268d8106fe3902258c0e924f50d8638d86e10ea909fe13f83612505109e5188426894b1ea488440ad815a0c4ca4f44278b6e2e52201c08f246d0c7e1328f98840f12c410381ea859b33f48aa8cc885673d6c7af838a845b0c8418f80828427036406e8caa821b08b463f40c19bc6374c6a18deb08c200c43f540a184260aca04ec55301820274050902702c60b34086847b0aa90b360d6921514090436060819d013a028481387070d8606bc30b841f0c3a0434964855927f1043666886f28183154c086855301820e0c04e80a101821b0ca75908505960b34201441f8d421c92201c375142d0e0e25684c686eb2db476442cd813a028453e80c122ea0b3405080c1033e077a166c1a90181045e06e80aa818303042a940d389ea013a068c7450e8e1a2c87b40c18142027438386c3204e187c06086ab01a2045c1c18a4706720f4c08780d3140a107c1ba40d38d86030435580a1013a409c38380d1059a045c1c1861f06720f4c08787df148e0e8437786170c72034c982802906eb061c27440d3859a1bbc050809d204e185c36180c10d56034408b83830c3e0ce481480d30806421416582d5230646441ba4117859a05a4050809d204e045c9528a04822f131c04e80c1014240a42138325068a045c6f68cf91aca4e646de90270c2e05fc25241178d86028404e80c12052109c35580d12196100c1a2927d037233b46b28dbd022e157c283411781fa022419281730f4a1e344ee811700b2454ca4e8d7c8c731bbc239908706d64952213c0a1013a409c06080d1059a0e847818e1e86eb534c6ce8ced1aca3afc764937d1a550b36050809d204e187484282cb018203441b9868f0d861aac379836f08f616ec21382311e562bdc8658403205210341929141036605ec66f94c30599034604e80a1205203041f783250d86409c355840301a2281423987fb210a3014781927b0aaa33e40d0816904a20dd2201c707057705748dc40d1818206ac1f7809d014240a419283450342131c67c898681830aec04e80a1204e281423980c12052100a060c0a1013a409c15d8a05094e028404e90270c3e185c06082d5057618e450284730d8603442aa81690fb205de2dd91e481a30aec050809d204e187c30b80c105aa432c502810d08e640a48428409180a1554128816919ba0b32060c09d0142409c15d8a0502ee3c0c865902901a21b0c38380cf0046007c1a180c1243d03462048f0301a1281630e861713fa12da333cca70ccd05de08681a102ed0436361870702ba04ec086810b243d05de04e80a1210a0aec81384730ff6432c1fc902903be15f4602855502d205dc1f48a0504a2337480d47fb8c3a185c781937721650aee04e80a1057640a48c18403a20a155215dc0a1013a30e481386171aa61b9420180a1013a30e4813861f0c2e40a40d082d5057633743fd42cd9c923544720834f0599354e04e80a1204e185c361900c99f7052c0a28d38863b33ec6f98b2d063933ee7068fd699e7052c0a88d56987302740508c390d42409c30e8cd18d0a15dc2bf4c39813a028481486c3084a3c0c61c9183220a01ca61ccc052006334404e80a1180a1b0c379847b0aaa05742638cf9205242141288c3899a302740b386c3180a450423d83a50de530e62638374814302842a94a0b81b2037465740a1814227f6781927a8e7f45a46a840a18142067c050856f0e7e168244dd31d09d11cfe361873f014202740e987430c3e185c972859b02d616044fe91af180a3c0c19585bb05a615f40d082a91136189c53549fd813a02842cd926891370aa452e8a6b279a298239fc0a10ade1cfc2d047418c4e1a74774473f8142067c39f80a1013a074c3618743141646ba39fc6c3013a02840e987430c2e166c252c57f0d42100e0d08724863b47ac9278d6c859b386c6c0910d1c810a86105824a840f1ea43d58fdb1fa244cc2788cae81433c0c93d80a082ef27f45078a271136) (ReplayFast.packedGroup 6 0x340d581a10afe1c6c50284df0b3216dc2028a711de618648408fa702ba0fdc15f822d08f6170a063c055001a0c941f482b7035606842bf871b0e1216642db861d081e1fec1b094a101a50156006805504324fc43a881b1034200340d58055093a0864073804709f2031c16685130a2201cc18e816907850c760d881a103561574040933b07de41441e140738aa201ca10cd10504310b3624e8055018e3da400681a10356039c0238579061e0f5c0f0851702ba145410c82fb05ea178460680730aba4d7c040933b07d2142c31c40738a9e01cc11686870d56484a10cc0e723060c94195810d0ab9031e00682f7234e44148c182790de6157202ac579093a003418783d7035606840d781b10e3632b406383610ea252443aa94a10e0e1ce439d940f27e2502495e8e05064a0124286851505460fbc7728fed0a6a3db4251805503fa08646828cb5063a290c166839b17250b3668288cd07362cb41cf8585059a30ec69485e719fd0e7e6828ebb1ac239ec71a845d149233a412d9176859b161425d839f15f1031e24e800d035606c465681a1035e124427c85d90a260b34063877329b20a8c19282db03f5176624e81ab034206c424881df0a2a0dd467691551a5516de26f943c8a0f38dc283825d1d950f0e24881af1a6a0f0a285ce7f1d563b241cd8e3706fa1bec59c43c39bda0f0c39081ea8a0f3afc6f68b2d008a1c847ce449f8d961d12177c2ef05f2188a24ec00d08ee17621cdc6270ce2257218fd44f0afd00360d5800c860f0d446fd4221826a176a103cc2f05c20b9468441fb9aca2cd45fa8d9c818339046c08d5107363932006c1a101820034a5c4107978a1d6c5f140c183620302063ccfb0f2a3674095889901fe34f2060c0c7001a0304083827d255d041e23d922b093a131c0fd40c7818200340ae92b4801b06c400640ad96b650d4a05400d8342003405680c10dd2131c6f6400d815a041c10381af0092030437786e90aa21b3c23d800d03aa05dc1838cf9044209dc04180c722f239fc7558e3706fa0c7a1cfce751abe0d447044307815a00340bb80c10dd239720bbc0e924d900360568207035e012406086ef0dd2154423d84c7001902b610385150a260304374849102ee02b46f78de719920c1c67e40ad82ee081c28a81af0a26030437786e90aa211ec05640f78832117422440ad8cce1244024800d094e33cc2db80ad06320c5428340ad996e000c0f58f9d0f563f44456845d1a4202b4670400d81ee020c13b8667001905de2488107040e04d40d7850d01821b9437786e90d8e1b3c0bb8da31ba2351c6ea8cc918be022407e814d04ca037c95186910eee1dcc3f487a1073e1fb40b883451b8e0ec494141778182041c1038515035e14342a886c709621ba43778cf309221b9423d8cf919661a4472e81eb0f561eb47e8849f0a1605dc65b88ad008a1dac22e8eb8915b36d49518ce48bb74e44941450b84ca4f0a24fcbf7041a031c99341778dd21bbc67c81770019081e0d08206815b1ea43d58fdb1fa202b224ec4911a6a13e424e8dd11992037c166449d893a36046698dab01ba079a24ec0e1093e12740f5449f81c234e46b58cbf0bb64a8a24ec7a90f2a2264095850b01fe32c2103c1b101821ba427c8207098e1272103c0c10dde06bc69a81b1020e1ba42f1852f09f212448f0857d093e16042ce849d0962199c0ee8207059a0fe445681ed130a2b643138c2304fe30f2456c7a90f561e547e888ad25a6142c67a48ad9976226465f449f8182041c0d886e909f2077c258849c820f068406086e5093e041c2a888ad0afe1c142b448ad8e1215a224fc107098e030437481b103f5127667c8d9d1bda079c6de4499901a1122166cd471992368c24f8d7284ff16148fe41078af215f46f440c1820e03048f742078cce534410382cc844333e400641078362088406093e5020e06bc0d5827f1bd908860d88107034206ac0fdccf903f5041ea5c80c1835603042a781070a2a12646f684c71bda463c24884a7093a37746648de71bc233f4110937a893b12c46f644998932131c24e84988e5713c42edcfd1286d127625584a727f1126606081070a2a06bc0d8827fa9a635940a5803119f23b2c72e826727be3afa083c1a1018206bc2a8854f09f2041c6b98ded231e12646628d9f1a7e22643cb8fd10e5609fc95144999b46332406f84991992351c6f888990286099c3cb879b27de4eac7e884651bce4a8c2ed8de0820f030424e81070e57035493d4107835e153c24e918f020d142e3d487ab0f2a3f448b2812a893b07ec0708e5c820f13e40838cbf03ce330a083c10709f2079c0a281eb0f521e5444c8d3c820f35ac67d810704ff124426341fb9bda13e46de8d9d03cf051407f91aa818306ac0f386e10dda1c7c2a8854f035e06c40d0948103f64fc428581350a1a14547f685351eaa387413f91f70afe124467c86cf093a03043958dd31bb60df46e5472b965a1caa13fc0490812075407b827f01051cae0f5849d0f561ebc7e8872b275636ec9518cea8e5736cc9518ce28a1752040fd81e7036206840d786ed0e3e153c27c852d0afe1244285452d8b3a1b1c26f872b0a59142e67c850b1a8636846b78cc7093f127c44c472b8b3a4fc4a3e88ac8a1734d467c83c303d5127e7e392a287871ea43d587951fa20f0c2788d671132)) (q (ReplayFast.packedGroup 6 0x2b9c58583931775332632285e50cb9331e34a93e884131a8c1044cc58c5e3cda11ac58f0e02192c11a4cc3831e3dbc8384cc1972e51945d74cbf96162e6419b8bba99770c4c5504cb7890612045a84cb387fa2c1218ec6c50be24d02179c5af06390a5e179827b2719092614b82488317062c45a4cb1a88a2dca610c15b2371304626a8c10846b110c2d784d91f5a37dc60f884f01760a04434823506192cae1fe8b0a878330841e08b2a98cb3c845ec4c118e060ccc34f8f04964b2c946084c5f870e1fca622c6a30de1310e9bf90a3004600a420e88b498833a3474584ff1b0d22561998894987b3c044434c2d846230b261dc69b0d3a2b8a051c421014530be27b884e870f0cc41c34c238d161bd260fc4831e8a453a246c48d091653140154c0f8b020fe40c7921921a9303674d8d8f09fe3a7227bc62909ed173622185cc846b08d47a44bf589aa45fa5f2c69d2171225e3608335112d2f8ea1f8bc296b70fac89048bd9e8622f44ae4b39911a077a106c20d264d001e06d80068a7b2fb429e8bf8966b34dc6b88d44965b096c1328e1a9603282c06b8cfc859b050c8b882cd27592be671f82ce95b32fcc29b8bec949309941338e6c942709d4119407f80fe4bca502cbb116820f6c57246198c322e8a4f8c9f9144e0f7c5004209a76a08224eacb011bd926462389086930b02240478cae853703cc78940a5853602924b1c47517ed249663480232589247670c82c100424c42465c5370a622f92456c6db0dc6056c94a47ff86fe3df23fbca01144e0f6c507454b89fa117c2a547ed869e4aa23f4c34f27311f3e0a281ea890f121c263474592c6131a391c6b90e511c8658883fd14250236046808b10fd0c2606c946684930924184471f84de0a8238dd44b1889199e3338b970a7a2eba37dc58b15d91bce29e89d48cef2b9c8128ade8ccf14dc2988ba08c731d8482f461994ba0f7459f42b787460ada2fbd2490bcf483420145dba20a41122ecc0d929d9170e7b98fa88b6f2b9c1ef8a608a5b14c47614511978e2d141ed8ae88a17101485b43c7878e2f4a283cb0d103a2d12251cbd316220e4c576448fa8fe2d0c58583c117751036133825f04b237d21e3d469173d0f162c384d727290f0e3aa87fe873f03a4267436182c65072110cb0507262b820bdcf431195027e006809f1785031e26b9460813f031c1f6809e81a71d2c800409f891e031c04f80d307d20d82069c0c707d2027c3a880c7044210142a886c70a9e05f4831868702f6034a110c325013d034e069871a818f08841cf86a10e961c1c04f86c707ea15f41928361018e40a21cfc48f013e08841b0800d07de10341eb839f173d0d869f88324844300345cf83610af60f0c1108361001a0fcc5dc8aed0d3e328c58843c3801a2d221b0c00d173e0f5c0068bd50d3608845a4938f162108860068bd6813f027c0068bc2813f08841f68221013e00341b083c3173d0d8636384df0b2e0f141b083c6893b10247b44221844200345cf4221844215ec04f800d14460f5c9f88b4917722e3c5548b1127ea1fdc7f942218442123e0068a22844300345cf809f07860884209c17f19a1088626f809f0b3a1c1c363854f07ee05fc2db81b10f9e35641b0852d04424e6a206d3f115522f545a48aed0af22df4316891d16210f0e00683d7073f2f545dc8cd506874fd45c7431f8e2a4d74389431d8dfe1adc82d8fa4859b1a7c81c42c59da63e1215bc3a10105086626b8fa127e907ee7b9871311623e2476988a681db17c4a01409f801a0f5c29781fb013e0ec41f680ed07960adc6208c43183e2fac34d9074813f07ec006852f058a15ec0068b9f001a0fcc1fa8bd7001a0f5c5a48bb923c6434c5338aed171e2df426b8631050a0ccc34f809f146a08640378bca858b2f5c15bcb9f17aa2f0c5c78b7d0d36163483a422d8d36135c87989f083f715e42be800d07ae03b65ea8b9f1772135c07681fb171d08665a483ff155107ee8ff90ee81db03b42c38593180d03b66208585181d027e3278631050a473433b8f430ce64042039cfbb05e101569228bc8801b015438f800d00aa0fd403986c70d42153c766809f01a7011c209409f801a01541fa80730d8e1a842be8705064a034c04f80c78a12031c793409f81a6003402a83f500e60c9424e90290af6027a069c00d00aa0fd4039854f0d8e3b342be80ed0e0a17dc19282db093a13e4069851303f5034e006805507ea01cc2a786c70d4205ec2be83250342034a0bdcecd01e2249497340c787e60fb438287230af6168c32c80c70e85034e2bd83f307da1c140f18ef30a1a1c8c34880c79fea0bbc1a1848e80ab015400680c709be034c1b087510eaa1b2c2cb8a3d078e153c2a885b7210218741fb8ed7045a1032069c0c701a6015424e855f001a05ec27c8ded0432144c6ce8145034206c46de8de319d90866006817b1bda137c2af81850b6e3e8c7d38eb91a563b2427c81a1035e36f46b2808f229203f46ce81730a2a1e9475f83751c0105ee0b38fb281a715e4063c0551bd1027e2d1892b1d9101ce7668c651f56157202ac055093a0034063804701ce027c17b82fb05ea4fc43a8800d035606840d781b10afe16647928ef31f4e145c0ae8515196e01cc7bd935f29a6141a04fc00d01ce0c9406782c5004605ec04f93891e4a0c7a063c055018e) (q (ReplayFast.packedGroup 6 0xaa27a2ccd324663cc60d782a88077037470d80431cce021c17592750f021f0c8de8241070a17241078d810076398c797c15323d13cae0d580c31b0209d46fd8079010201f47918e1b1c92069c6a88fc103520aa2777c0c31b0203fc07d8eef1b553c9e6a8845b08ee11c42358e631ca20a1c72a814f083212ec27e844522ce203a78ec34f1c91030e0ac80c3037e3c82061d42d1a1e069c6a881591c9a3c9c0da81c11b56399407e808f03f206ac72483b502e21e943d3878d0f0631bc72080c30976397478e8e548187023c89980c300b20bac9d68e1b068a4a62793c1591e43471c72e4f1b9bfa2efa78bc50d06d9111e23c8bf687331eb41cc84469e2706746d54f058352334a779c1ab1c913bbe0c98d509dd74424774d3e70f513b9e06c8ee59cba004c6874ed182d21bbc95a4ecf833e334a1cfc471073d3b3606a80cc9d7305140a58d8120b2354275bc19f1b553ac613e8f1a9a235374a6c4a319cf653a468848838b4a39e23fcc34f222d1d168f38af087c30f843fc92d8896f0fa425b8293044e220a25bc4b70e170d040c0904e896f02dc1f482931462220c7c682730c7a1c2c25b8edb05de3ac225bc0b707d20a4c51888831f1a09cc31e870b03063adc01582ef0872410425b86870e893ade0c08eb194624414195812501e248740d9843929c52b565798ad51f02230c3b0857915be30ec8114cab85060c4c65548cd919a35842768ec29d5f19643a14ea980ba07b2608c08f01f61ea43d58fdb0f2a1e843c59249113205c44ee917b0d82304274ccf11040a3cbc9e54e91876a44b2746c0ff070a04a26b1c2e5291933161c28eef24e913ce23d808304fa13ca63ecd09070233d219dc26d06752dae8c8847908d614d248fc6ed28391f7e6b1889887e31bf466243eb8092402a1e4d05327910d6e95387df0a9e1492027d21f0d46171402793c906d6247a104cb9b0792287c5cd875b178a1b0c3a586a10e0e15f41ad859d0b363c2c3198eeb07e60fd410490871fea10f21adcb9b0eb62f143a5857d0d42409c30b945d0e4a0fd42bd90270c2e1b0c383835b1dd640341048b6b27010f263ad8bc50e963ac2051c70b0526188c1e48ed122f2028c2f0422587d618ec14986ab0672438c99783f118fa08947684e8b8d8e4e6a3b7c7030edd3a2606c84c29cfb137c8408f2491972dcc5bf81070af62dd4465858316ed232e5ba810711961acc26a883310b6169a73acb7516e62de42c58b7c9ce70fb460c4e6d8e9643f26e4c6511b912fd62d786bd17ea22ba6fac6b11be939863138ee8867745e419d4e539f6e07648424e4fa96a527a721c6450ec938e60ef81e10816033a711c13903653886843921e9c3f30945e64e1d8052093a611cc2306e52cae5958b4297cf2d2c5a48b4717ce2cea70bccbf16851c762d7871c9c2751d45854e119f6a2c2a706c6a30be218dc9a04e0b8bc64e5a704c58f1a3d381e9f4869b173138165e89111162933ee3238cfa9a8f17c49e34ceb8e0a18cc1044cb199622cea543c6290c622a1a658ccb116fd31066208ceb1a8d173635e85cc899b164c2668ffc9b6736cc5824e019746509c5c94dff9ea250526c8c419089119a633493e88e6b1c1c39a8d909bfb2a8c2008b0a90e3046c11886eb06dd211643888448917008c014848b116937e69cf914e958b22bc5624df7a90a4132039c0e700e537d62d785e5112932ee65d8a5e856718a41594c238d0e308a6f9c46f1f7137c635c8f58852f01e414b417b8ca205ea260c47f0981375e1f58dd69603029c5804def81ae4572124c65704912dae3438b6a994f1aac653435b813e0d6a6f5c629270525060a989408c131824a1247d7869e1f5a304c60924c115063178540893312643af4de981ea11dc7df4de7968a298c1ee8bc69bc707648f94de183be237a6eece530a0235f26edca2520de28626d9d46d1721358e88a8d629a6b1a5469a42c7858e0dfc6d94ad98a3e48ba29ecad90a79375e890873b223d2cb659693c299bb33745114dd5940228941c98a029b9703cc78e4d9388d6463a506ce2d141a364a685c687009d0036006809c9a07340c6854dc98d5e422436b4dc784ba4eaa6ddc0db276536d666a8d5f0b0a08826d9c3851c410c1e25492a6840f081c7268e1b05d6343a060c0c1060e35426d1c5d725091a063cc82dc8a4f149c340868f2029359e1bf86d12535357e5e28d6715d1340e1708d029a2b388c72182e31a2934de7488d5f1d252cd669b8b34873b051c1ce4da19d122f4a6b8c525009a3fea340c6810d0a149a1cec37f073934ce0748f1c966b35c459a81491a653636155821a9b17362c73082591c71362e12e82671c2d19fe5868bc9176a19fc5c545518aa2153c04149878be24fe2213c427130d340e1728d029b0f1aec99f4d738dd640b26b7c26f1e5d35ae1488ff89acf0e4c586422184422e426afc5a51bad3566149863b114635043114d479d3214046c64d0b9c26342a6a2c0791fd1350e0ac91b89a7b05a42aa4d3b8b3629f499c875494673d3c3018a329a7316249ac4ad98a622b6269ac5e527d23d846b64cffa6a63ff2101c851040505ee1ff817b27a133ee189839a83e313642c181f097d32fa44624cf3999e2ee221dc6a30bf210ea675c4fd0a06362a183c3071c8133965718ba107262c1a670c313153d0e2e43b838a99ab) (ReplayFast.packedGroup 6 0x18c479f91cc848b354407e80c11ba2052c018816b02c2023c06c803f017631c409381dd07f209143d487ab0f5e3f6c3ca87a10f1602fc123819502e2194c3608c11066a083c1458c6f0fcd09166a8823b8182374406c9108841f13e411c823b1f361d7422d8441082e114472a41a585460b249198cd282c303046e88b3302c236040a28fdb0f5246ea0b0c161018237445998fdb0f5231d410781a503b239941268e41113a11b47318153048911b60818683194a4c3c348424d9fb61ea406093231ba109162d28dce834b083c0b080c11ba22ccc7ed87a902d6036405d81e3034a2b640818c75113a431c28c89ad0d21083e0608dd116663f6c3d480d9048906ee22f894083370e040ca4161818237445998fdb0f52083c0608dd101b22ccc0cd8e1b037637ec3c0824d0f7211b40b08345224e06b4154416182c200ec1d2446d80762fc2126cfdb0f5203041228dd0837703046e88b331fb61ea406c81bb048b44246a841bb818237445998fdb0f5203640dd8369041f4c8c72041bb837636041c08e4103ef05848e941bb818237440ab91d3034b39040a881ea8337386c0608dd116663f6c3d480d903d603046e88b330f021e640ca8d810f8631346fd814b02a2354472083691e5906560a291368183030c6c080c11cca06ec0e281c71b56343c726808f0336386c1c281950f021dfc3cc87a32482354474881a51c9106560618d81018239940e281bb1b56071c72681950336386c0fb8e631a1e0bac92480d524f639720fbc3851a1e0bac27c81490a023a3472a879d0f361f1c3c1924900b6091472e85c92615066e025803b03ee06540618d810372398c2808e5508d639720cace5d018636040608e65037636ac07f81951cc60b743cd88130f060714687808f008200ec0cd845b08f211c42358e511caa00d420c8d910eba172410781fd049a0b6ca4f8f048337030473280f3018636040dd8dab01fe065473182dd0f2e13242488f50832b030c6c080c11cca071c72681c51a1e00ec0b381b91cba03cc0ca40c180760304731816703363b92102c0131cb9066e0608e630186360401d819b0a063954026846d03ed066e0608e63033606e623b8e5c833700ec0fb80c31b02013472a84bb03361e6c44c8fc483371e0c409929718c6066c6694195a9aa020c70d830505d623f2060c195018636040608dab1cba03cc27f80ff05ba1e5c3d18f51035212446698f311926343c0d38f27099106560d38e410186360427f80c11b5603fc16e87970f1635446378ef28183030c6c081b71a1e030402d8063032a057c0b28d511c822cb447782691fde39547338205256103060618d8109fe03047208165032b064c0dc8e4d036e343c0618d8109fe14bc2c0803b1aa203ec72e80f31e4e020ca6a83eb1c360c141758906818306e472680c31b020dfc1ce906f03261cfa01dc03b0186065201dc7ff1c9a1fe46a884d11cc61f646d5803b071e09544b38e65039a360406080fb04ee359c73349678fb236ac2688dd10076398c0aa825500f216944b38ecf0392343c06c81f30f5e49347288e5d1e3b129c2654ecf89a2398c6e885a50ffe00ec1c784f516191ffe3fc8d510076134473181550fb236ac0dc81cb03a6073c6e88d811cca343c27f85a501b23f549b247f98fb23c4a3efc3450fbd13463ec8dab09a23b3a0cacd810fb236ac01d838f0372064c0ca84f51aa21fe472444d18fb236ac03e808109a236040cb819d1ba23544774918c8fb300ec3ec87ff1ba2030c6c081a71e391ffe7a284910076054479587ff19a53cae3ec803b1e5636040d68f1d80fa02046a8855d180a13e404f8f1d22b13cae3ec84d189a2145460247d99e8a124401d8e6302aa1f646c08f2b018637443ffd2f509e11f667a284910076398c3ec8dd10ffe3f442788f2b9e56334a3ffc03b1e8a12443ec8dd101fe01040aa82550f2e36143ff8f7d1cca39341c081db1c36343c138826b01b2399c6fd846700661d9a3ecc0ff02aa3d443cb812b0ffe13fc3ec4f519fa21e8c0d48cd325a6343c0e18f308fb31f647264f319c9a030c6c080891e613d1603c808109923972798ce911de51f660e38e6489a33974040807909a239747988dd101021f62798cf2b19a600bc2488e55008a00ec12a815101ba39742538e5108ba23ec6d5819d1d663542795c4ad1cb900ee72e803b0102463a1acc1991b5507fe73384650337397448d8e508077390413e8e67007611942308e5d1ca24ba472a403b84aa390413e8079010201f47918e1b008609d46fd80331e56374466980dd00763e746e88061028a054c0a58d811cc635440ec835903aa040c7328dab245e001468784f91caa083c7a284bb0ef6112a01dcf2b1ba2334c06e82751bf600cc03c808100fa3c8c70d81ff008609f473382551c9a00ec687819b1b02075c0e48e651b563d247318f5b1ea2052c6a88f450eee1ee479893029eb711942308e511caa106c28a928a9ea3037470d80431f393d260a984670b4a47aa0cdc25500f2020403e8f2304fa09d46fd8e1b03fe00cc7958dd119a6393401d8d0f01ba399c0a283850336398c92f879b025e3a343a6c4ff1b560744732419b828a393466980dd04fa399c03c808100fa3c8c70d827504aa066c6a88ee903d5066e6fd8033008631d43a68e5108ca3e6c3b3879b0f6e3a349818dab0336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ee07f80890f2e1e547e8878b0f461ea4951817303da160c16641af81fe0224095915722b21e5c26b869f1fa21e8c277923302e250c441641a581fe004c75c84f9034a04aa0cac0c11cc6065406e8e5d02f2334a0cac195035a004c0ca90591b0203fc75c8cd3034a0304731819502c62ffc72e84f9295506963ca8fe6832b356c6a840c1818206ec0d781e91cba065448d81b2832b03046d581bb1aa203f40e5852f0026394414384630a9213e40d28085011e31a468740c1818206ec6a881cb035e392429780131c820d3c5128c231401030672e80c10ade06ec6a8852f032a07746c0916b050e129c93441dd802641520cac013032906ee7898013143e14bc00981ad03ba1aac0dd8a191bb614c437a86c7143506ee66981af002606ec1b48d81059e0aa407f923313f61ddc298868083bb06b46698095035e39240098eb903d61eac7e8923305463c2c4f841d1935a24c20e5d06f002628620ddc10320a5025606e809519a506be0d7852f1aa206ec14381611cb906ee0d08dab013206c466980dd00263ae494740958026036468780951d990696060801301fa02643c487a102e6157c2d0419589f216820b0c4a7098d04be3c39132818339942d28013143d00ee3cf8795108e1ea47548546802703046e881611a1e072c6c080131cc604bc66980dd1cba00ec6d581d11cca169427f819522c2129c7288463128106560098e63039636040b08d0f007636ac0e88e6509fe03046e885a5025e334c06e81bb1ca900ee0b08d0f1cba03046e8812f19a6037401d8fd10026398c0e58d81028a03fc278849122c23954a439264825f0e0c72e403b839636040608dd10f2e00ec0978899048e0d646a8412f8f2e069472681cb1b0204bc1c28e1b0076004c73181611a1e31d42808e5522ea0bf41818e5d23024582097c0131cc603046e881cb1b0205140b08d0f032a1d3409741a58026398c0e58d8102c2343c0608dd1039e076c6d58d851cc900ee0608dd119a603743d581cb0f9e3602009ce5d018237440e58d8102c2343c01d801302c605a46a88e4101f6069472680370f2e1e543c587a9248646340ee8e48834b35440b08d0f018237440e781db1b5639940d29161092212b43958cd2834b058468780e9039636040608dd100763954281889922b21e743cb8345069e0d443e38fd11c9237ec0d292290466386c01081fd047e0b6c06741dd8362334a0e5c1611a1e00ec0e58d5102ae08147318e5d03ba058468781d71cca03046e885a5039635440ab8047007603a4041845b08d639540f7c4fd128107760608dd10396354406e81ad19a5072e0b08d0f03ae39940608dd1039607741078e630b4a07ba107c0c11ba200ec0ae8ee683bb072c06091091ba1072e0608dd1029604540b08d0f03ae39940e48dab0f561eb43c588430132072c73182870b4a41bc2a58e55254e12442598d2f19a5072e0b08d0f00760574102416182c236ac0d080c11ba205846d5820f039636040ee80d9033a354407d8e5d08ee08ec0b48eea847739240608dd101b21fb4720420f82c236ac0ce81611b56083c6c081cd1cca39340bf80c11ba203646a8823b0f521eac7ed8fd10342067c6698087293e02a493a82db0552386c2138e5323ad083e0608dd1028a03640f587a90f2a049c0ee81611b5600ec0ce8d5101f64aa49208345200613d20eec1611b5603046e880d91cc6054c0ee8e65039a360410784f9033a3544a438898841f05846d580c11ba2067c669808703ba39940e98e4d039a36042b78e6302a603640ce81a11aa2392407d8cc5291a4aa470d82db06a6167c6fd8fb723ad07760608dd11cc6054c2d28dcf0f5a210c3d58fd10f523f6c0b08dab01b231cc6388e5d033e334c04380ab01523f7494b86310506194c25d818d1caa118c235854709f213fc22b8d8102fe394c4684161849a36040608dd1028a036416480c1049a36046e8814501b207ac0b0824d1b0203fc047817105160a841a280c11ba205140ee83f9048a036401f87a90f561ebc7ed87950f6e02fc1238195066a0ac436086531c821f9c1b4820f006637ea158c0c11ba20b6c01d86351c36092c8bc81fd1bf63fbc10e42a1818237441268d81028a0364164803b048a03046e881dd049a36048338e4102c211b432980ff07f2023c06c840302e2120c14582db0182374401d8c7318e2313c31a8e1b1e9a0a848bc87d11bf61fc41d48ff30c4a0ac41eb834d05a22942236c0c11ba209346c081450bb10b263d1928c849b09140608dd118ea040c126815302a2398c720930f1e2e431a126c1dd03b23994122810318ea3cb435581af035a334c126919f06be431c15480530ab237ba126c245035a334c0d78f2d03ba0764732810302ae03046e88c751c824c8c2ec87ab09763f4472a813b2466146c2908e3f05510776060824502d602ec0f181dd02c239341758e1b05b600ec917859d04960a7405642458182374406c8d5129ca35440608dd1029617640608dd11aa2036488481610ca635440608dd10132052c0b593ad048a360407e808f017631c43d487ab0f423f440b8817309ae09341fc81e30b02397493b828712363eb4669884f09e23254919424d8182023c6a880fd0f521e840b9848302c205c414587ab1fa2194c1228d811ba231cc6388e4d03b2399425d8e5d1caa364c66984f12466) (ReplayFast.packedGroup 6 0x3aac0ec81db038e36746958ded08064b5c20787a705b61e0c92441dd969a072e0e583db169207740e583db167a189c0ff934703961a741ed914707ae124481188b9103e21dc77b89ef272e4f1405384290bc60c3c451820f0d9213dc31b93f90b024d42107c5e328062f9a102c6451a3907fe0e583db228e0a8c34e8b3d0af2452c28881fd8c5a193c37e858d204622e4458881f10523b4c77b8d1d1f0a1ca44c482e90ce651620eec5792295072e2888ae115c62bc461d8aed15b6072c84a86430c4e06ec5738913122e451c151858d20ca1d1456a8579117222ec29d853f2296207c43b8763272e4e2c97882670d521f6a0e5c51115da2bc431381bb15ce451c1eb8ae320ca22e440f887715c215e4322910f1ada452c3318ae50bc627bc77b830f0852029c31b93f911461d54a0841bb95c22bc4288858515da189c68f8ae283730b2c54086f0835f161c42788c70cea158a0d2c84f118e229a0cad0d70a2e42c2094c6591f26101ca3d40b3a146046c23a86e92011029605980a481830424852409b820604ec9878f16802f005c68c81ab013632bc00b8d190252344c0248cf500d201ac67e8b01028a07ac3d583a517e21e2c1a289dd19e1026e00b81b11a31005e00b8cfd0352026a057d0190025026e00b8cfd034e32bc0948d13009634240248cf500d233c40578d010136474c678804919ea0d144ee878f009634240578d010252344c1ae8143002e33f41eb804d1a4a01ac00190e50b7634c412e846125964b9c009409b995e005c67e806700d6026c1a280c105460ab41968012818301346928d21009233d465789dd0f121e3c4068779100e34440608d2d09da2302060c04d1a4a012467a814301f6030496891a881830134692845d0252344c0258d090182109469884f90b963642057c2af1f81026e690804919ea050c07d801719fa04a4689804d1a4a006c035806d0136340411980ab09da34b495b86ef280502ae95c8118802f0134692804b1a12012467a801b00d6051400b80af1a0208cc1518195195e282c8e28cf1034a348420c81af04ba09648cb8d310026124405541af809a3494690845d009233d40948d1300d201b48d184ed1a5a0304a01855c834b0134692804b1a12000c2dd8d3104ba118477e84910349065600b80af1a0201ac00d82330096342405b82c1002609640708195009233d40a2804d1a4a000c01881a5091234820d2c01d00da10f2057c04919ea012c684806900d602bc69081a5035a33c47e082a3195234aa0d2c04b1a12005c0248cf5195e0abc7e091c519e102be0258d0904ae00cc0248cf5028a0134692800308ba02bc6578a0b055e1d9c7e08fd119e248cc0ce8cf6815f02bc0cac1ad19e102be0258d09009233d4034806700d601b47e082a3250212b46954017809634240248cf500d2019c035806d015e33c40ca8a0b01c24b5c00980171a023f0415184ad2501005e00b84ad1c3106561a2804919ea02bc67889dd0f1e201c01881450252344c0268d25009634246e38d31032a34042dd8d21018223020cac345009233d40578cf113ba1e3c3dd804b24ae3422057c345009233d40a281291a260134692804b1a12007403683691a0206540d68caf055e52546d687b908ba1ddc69092bb015d06560d68a0a8253012c0248c7d1245030e0e3896c818313b47688d2c81574684695409b855e0d4c10f40778086410a009c0771ba206a466981971b5602240618d810136398c09485011caa13e40608e650156354477781490026168483b855f050e05cc96d8118825302ac6a880771ba23bbc0618d81113245643cb81971fa21e2c3d181ab035236ac7248cd3011231bc74892ef1c8239341ec8c93245a343a060c0ab1aa2026c73180771ba2030c6c0801309fe22643cb878b032e06ac6d58e4918de390414d8e5c815701dc0d38dd0813701dc6e8801302ce3c8203bce5d002602546d580c11cc601dc92d8d8080ef026c0608e63012a36ac0ce8d5108ee04a466980dd0026049c88487a90f563ba43ca8fd100ee05a492092d30156390427a8d0f010a0e0406583011c35026e04a8dab00260654687809b18d106560948cd3012a36ac0608e6300263ae404381951b0249e408491b31cca395425d8308832b04a466984910182398c04a8dab033a354406e80131d7203ec0ca84f92355065623b90a90aa904a675b80958182398c0d2816903ba06540d281af1b0203fc02080c11cc605a4094809500263ae43778e6703fe081469e84f9254204ac3cd83551bf609d49ab8d0f072e09fc92341af8182398c0098c75039607f20d2c129035a35440d88e41012a1fa472441298182398c0098cd30252058c82c8d81040a06942aa412999a6030473181bb1b0204a40dc80c11cc6069469e41299c82354466980131d72025401781bb1b0206540d78e51295a4a8c2169273008203f43c687990ed6525c1c88128837705ac0608e6303d205740fe81bb040b03040dc8e6283fb0304731815d03bb06e42ae41cb82ba1b9c2b441af99a605ac0608e6303d2004c23981af1b02057482c941d0377155404f81b2835f03047318473085202540ca80131d7206ec91585530aba354427c8169035e53c472041bb8182398c2398429012a06540098eb9034a301469e92151c823544a7881af0376066c70d94ad2546124421e92051c39)) (q (ReplayFast.packedGroup 6 0xc144a583f90b1a327475f8f850e5e12e446382a510fd01a600e898b054615e44a281fd129501267ba894a803b252c00c80691d5625d4023804d06ea030c6f68049003a23740268ebf008e005c033806b03a616742058dbd013a0cac04a8fdf1d8901a64ba82c502920fe40348a2f11c6235411e801c80d30a047cb80692986004a162c3f902920a0416282cd11a50b161fc81490502243c51782fd12190a06a628a991f210526517806b00da052416286cf0bfa0b9c487828112190b9e023801705d60072162c97502920b1448142cd92221b0c48290cb0b0228bc4868f6925ba241c1748908858b237416289350516191c313897d07f23da436192dd12b2258416685af12961bf460f42c5858a260c1fc897d0d861d0c30b801a858b0b144ba8a2f05ce0bf6035806d0d9e17f414042e793da18ec00d42c580d628bc03686cf0bfa0524033832712ea0a0448688f50626004a140c5e51d9505261fc870700ce012c023806b060a531454c86592992188a034c06700d63e5c19140498092367200ec04b1c6d006ea2e801b003a3c2c35383f50afa4d1200cc2810e1a1d440a480190b36237200cc8dd058a0524399873b0e0e01a4035859d05ce1b8c37686eb074a006400e806d09d20dac967804e85d3110c3258483229e475442742e79246012c0248d7883e30cc40f842c585021c343aa42818502260c2be8db10d9e01a4033806b00da52c400e843d20590a0617e897512d205241818753129615f40a482e900ce01ac322898b05ce0a0419689450c5211fc4788285058a530c481938b18da30f2162c04b008e0d3c182896f07f221ea140c5810af6167c4a2857b07ea18ec322862908fe0b1418482d5114643a4140899d069a0d4e3f181ae869b273c549887a86131914033806b061e0cac9c5834f110e21dc76981a51f4a273a173c6450b02019c03589450c520b9c1fa857b058a0c24187832b271642ac43b81a512710b1623f80a7033e06a424d937310320fe416243098e0a356449a42e780ce01ac19686450096011c18488ed07da15ec85588f3298623ac6f58d0d05ce3852184c645126a0fb42bd90ab12c2530c48182831bd50c0e3a58bc5145e27ac473859b0b3a274c4e18997113e15f44c742fd829227943a88a2f13da0bf44eb88e90b3a26644e388270a6226c217ec59b11d10ba62bd85a2859b28bc4b7414992960bf4166804d00920c0c1a983550292162418485af05d214944db89c70af205fc57d899f16ea486449b869b0c5a408c20588b11e02241a174c3530b120d641a6414985fa0c0c166835306aa0ba40a48359813a28f44b04149809a3aec0238d27009236642928ec3029214044db839702fe36e2174c06900da274451e855505d23b0a1aaca2f009a23844718a3d11be16242218eba86a7273450f8a2f13b616bc4f2857902fe2bec5cd898d243224ec34d862d2046102c4588f0112150c0e181858512d10c0e17e8a2f00d201344b483031d863aec13f8747134a0d4c763430385fa0c0c02680490a5e14944ac4303809a01246cc84f9060602744bc8eba860725a426c84f9145e453c426883b13d2110c35e82e90a090bf6166894b05fa0c0c1aa83590b8625a21acc58f13ce13e4034806d0aaa14b44d94355859a0bf4181894b06aa279c4e4858507d614bc4d9869b23ce27ca1aac2cd05fa0c0c4a58355205e26fa1aac2fd059a252c181859300d20134025806d07d63dcc2ae87470d8e4c2453884d31dba1aec35b89288607252c4d889f513ca4cfc35d892c85fb0b3417e89d7129626c41aa89e485fb01a403682fd06060fac1ac89a086070bf45cd894b00d20134024806d1366267c2aa858d1d8636642808eba85fb252c034806d0d360c0c1aa89d905fa16341ae89b70aaa14b21aec069009a012c1f586c70e8e1bb453893091d8e134c4e782f306a6249c718837b1ced0d56034801d00da15e421e835507d60d664b9855c86ab0d542c6858913910d5603680690aaa013402380491d86233429881a7033a3782181c94b1f7a279c4e6897313723d8c461876120be15e44c642cd859a0c0a1a9c04b0b9638d21a7c6c527810d364df8a3d13a10c2651789bb147a273a181c047009a01a4033804b00d601b44a5898b145e1d2ca58896f12fa25d42f28b691d7a12ec69442cd859a252a17ec04d009201a4036855d0a4a163476182fd135e14dc4cf42fda0de14c44e142cd809a0124166852f0a4a25a44a9853112b10ba64df853113510b36393875312d2254c2c6827f1d8625844b98424859718b47d742c98b0a3eb2158c6c30e9643aa157c6c30e9643fa150c3252416004a0e7d1450386073c0d9429ba70a428a14bc8ab0e250a1e14b832a84bb1aac810869084af18f41488622849b18f431182951ad5091614283dd117a0eea11fc6c103e108ee6d08233864a004a10fc3cb0b062d8a107c17d03c107fe5728b0907262eba0eece95255d072e026848b08b1071e34f93d8831b14442bc87f70396077426381c717aa2e4c3228b810c52260c0bf859b1a76122c556828b031a31948a3863703962e4c0ee8bd5170218a438181ff1c16500a0c6c1cb03ba2e043818429254e4e240c68863192e326464d84fd140907fe23f86291112221c40d92e318162f3c2148986838f072ca1481dd0abe2e4c3fb858d02fe1d446de8ec9076a) (ReplayFast.packedGroup 6 0x11cc149870b0af601d41fa863b0e0a356416b830f230644141398125009203c40d9816b02fa060c27786a11412089c2b491df0bb6133c34583171cea18a417743178d4209cc1878643062e1ba4956835b0b020c8446388c310ee212c1c5938b16ed0e2e873856709022dca190c6430e523e9435d8b0e862f168c6b842ef8c86164478187232792231c2f1838a8567024c38583f507fe46b403a83170ea6085c84b82b3016200ac0d681a9014e2d6c1fc868f0d161b3c16d831508e615ec15184c71256168c9439415118e207c1778c330642264c4178d731d26358472c87d71cf50c8673a86291dee4ee451542ef8126085c31d870505de11f42108bef07190ace0498b5b07f21a2c1fa91ad042e0c5423982930e1615ec03a863b0e0a356416b830f04e60c8473582ef0b8e11f449585a3282a231c1598023071a0e5c4c9839108a611bc1e4438d80ea190c049847307ea18ec1c68e74856715ec015936f084240b45f785e31cea1ae415943ff8126085c1fa87050306067c6ac8fa3012615ec2398217033e168c49582db0546131c67489891a4d0c5e049821705b60fd415187051412447c76c819f1ab20bdc1d38dd519ae26246894315812611cc5c182890e02024c03a8e7308e60c548ef832f0d1638345798ba5162a2f4426b869f0b5e190435f84b70f950c5604982171451024e049831505120c540498ba5062a024c2be83f5179201d45c1863b062e2abc1a98b94862f2f2403a8b830c8e12dc42793f517290c561fa84e907fe2e841ff857b0afa01d41fa84e9297a2dcc5cc8455172e2cfc18a93f114310c565b9894d12a22a7c323828b096e217418a858517090c563238deb0b4e16ac18b83150a8a150c7ce43ff87ea13a41ff94bd0af6137465f91fb1b6513765a191fb16790ffe2be83f509d22dfc03a857b07ea13a4a5e8bbb07fe2aac32384b7109e4fd45c843ff87ea13a4a5e80750c762e441a9c4810c8a4fd41c6884e820b041408781b2835f4fd491c936c812706bc2bd84dd09e613fc2be80750546434c0498b7315362de426b83ff0a05024e04983528a0b21ec5e043538c860d4c58641af8af6137427984ff07ea18ec2be80750c86434c2828b03071a06bc58645058c8651d41fe88c7071a2dcc5bc873115bd0e3643b881f0c52126c33180a7061e43a2049c3350d760ff4a3a88c50fca0e34461884b0e4e109c2b1867909ae25345b98b9b170a18a404945038b0e3c3439644ff8afa2ddc27f83f50c7601d43218e13118e207c43b91cf2716178c18790e9014e125c214940289ff15f45bb8a9300ea190c39384271712505423f87e3118d13ce2bd8b43167e13cc2be807509ae190c65b856310a2212c27f884f1122209426684c30ce62cec3148ee1278a0b7c4b844ff996e190c5a8835316a513ce2c38b4489bb13742bd80750c8652f45dd84f309eb12041a944f38afa2dfa277c3f5183113761fa917c89b715f459d407580ea2f0a1a3cb9920de2eea023c0471ba50a262bd8bbe844b15f45b941c7960e2cfc40e8ba0834b39d45c14075844a01d41fa84e927ee0f1a03ac075173d024e89c84dd09b612042b387010c9e069443f881f1052024c77b80ed93123472049c09305160a248f64075a22613cc2be80ed09f201d452084ee81db15f488983f5183213cc5eb8b7d175a3b54363885111923e947068bca80eb444c26b84f30afa0fd427c84ef1daa213403a8bd30d6620ca03aca090a6218ec03a8aed1daa213429887010d3e40e488e8429022a03b49fc8bcb0dd21bac1a381c680eb21c4851811500e913ce2bd91e317ad13be73a8bea844b444c5cf84ef17a60894a3444ef844a2e7c1fa84e90afa2df45eb8721242d08965cf822517a639b42be84ef02d62df49b1885111922f5c2be85871f4a133c5e544ef844a2f4c2be8e6d173e4cbc5ad83f9162213bc5f5873115e913be90b8a4a844b2e7c837822502d64cbc2398b7d27fa2e3a112cb9f09de1b3c3a9822508e62c4435a84a316fa3054825936289df0fd478544e98e962822269c159238d134630f87391aa9133e3628e0c89731aac19c806b209112de24087e2845f17ec117925489670a3c162448b95ba4e2a244c74b238511e60ae834c882b10545ad425d866a0eea00bc01704b9093600b824c88eb005c2794473802e12da112c017044911b600b8e7c884b005c2454403802e37a21f5c01718850ed600b9392872f005c2a84391802e149a0c5c01703150dee00b8cc286bb005c2854359802e4eda15bc017056d0d5600b90ec869f005c7cf429f802e0a7a1a6c0171efd0cf600b89e280e3005c038432d802e2452193c0171e3d0c8e00b90808227005c0894309802e4312182c0170be50c0e00b90b685fb005c5b642e9802e329a173c0170d490b3600b8a46858b005c83f42a5802e0cf2140c0172065074e00b90208293005c78440c3802e3ad204ac017202d020e00b901480db005c7fc406b802e3fc2034c0171f9d019e00b8892809b005c7b6404b802e22d2015c0170055012600b8082808f220c73d401d8aca159c2408b748037212481240198c5632aa00bc067002e01b426740178032005c4c186330035005e00e898b12ea189c0238049002e2582023c69b12a5005e00c801d12ea189c4b4898b0c861bfc023801700ce0134025806b00d20cb447880132986))) (q (q (ReplayFast.packedGroup 6 0x39413791b51b8a442c88d92311ade4762039c4c7202612ac039401d898e011c16b801d0ea2022c5be804717aa2e3c05d88b91052207c31682db054611fc77b898917ae193c2c684c2817718b48328b9e8117011c187808b017622e443b8b810c4e4db45b840bb8116011c5c0937916e5022e10b82b91112221c41182c503422cf440d8c9d1942327c31482db054611fc1d4808b017634ac4c48ef68177085c02380bb05f608142c68b6f09664d1a045c2db05463a5c15f82c31c1e0b44676820105ea022c71b828d0f6a337a0d0c2b911120b1464e8c9f0c520a3c75582df08fe0ea41d983b91d2e06846de42df99662e52162c6430c8a2e5215cc30f05890a3e65082db05460c3c17b82f91a560b444c482b908fa0a3c44482c5a78a4e2c3218b94851f18a440d849a81db190c3228c12803b0b5c02382a3061e4fc469d801d17022e4c16d830f17aa18a4322936d1112221c40d8823051e161407693b8851f1914314847f1852300c9d3401d808e34ec9f8821705b60a8c1478627058a0b7c9b68889110e2244425881b10461d8c77b8989040a00742c48ba685bf2e1c5c48583213a2e12162d3f116ea2dc48878b72851f2df432c870701262e3c316828f05460b7c8df82c485bf18b416d88b9116222ec40f88291f121d8c77b8989177200763168c0b1dee11fc565888f0b0a007486784c30b5612fc919864b0ef63642162c2c515d90b5e18782d7008e2f1a16bcbc316f22e2c9e28b9b0c722222168cced131234aa159c28b0fa90a6e45c88c70cd23e5214ac6292422417a149c6450bd6150c9cb888b111220c41d486730da50a4623f86450c52207c414887710fe126c68e82df26d90a1e7ac8c0f0e5109ee32091dc8497139c0154235808e29b2118c701117d08ae38084831c8508963a882a0843f087c5cf422180da0daa10fc047043e08849fd8a188443087c11080d30e9602b2110c22101460c942be83a719ca131c71e4221843e2e64203829907da4da41e68f8f244a05ac34385810afa2dcc31484810ace213c40f84950852370a10fcb99174a2e6c11281238c8613d2056c3250026028e6708a5c812b161c50f409381262d14056874b012a048c0518b610b0615ec5b240a3812a2d1409180a31682160c2bd8a10814702545a28123043e18a4051840b23322d1c32085e50cba222c7a78664843f087c5af4123812a02b43a580a3168a12442638b4b02463b0c29b8b408247025404e8b48821b47ec59f40a3814602b4049874b1695028e0518b450b022d0c77c8b3e814715ec049cb4d0126028a05ac4df030a005a049c09316961b0c0568b490c5a196405a85810e76283c99c8b43167a08d48a78c2f168d02d60498b4b0d864fcc5074093968a024c59e40ad8146283c53e840b1f6e2d1c2cd8b451686227c59e40938d2a14dc04940a3968202569f88a0e8127162483a407589aa16bc35e8838808f18ec1fa8047014606b403a828f012901d60238231008e15f414d80470146048438283f50c76517409181ad059e02d41b681a70afa02c4263802d203e32b416b82950126092c0ce932f00ea15ec1518753015a4cc4367810d1836428c9538d0502361ba475293371ce238a4750815304b6117c911410d898e28e205ac68b0d12472c90d935e81630a449b8409584620b5a011c023003e02c404a40a38c76011ca2e83f510e2011c03a8610812701d431d804728ba0fd4115809306de0e843a94093808e08ac1fa81ad059e09ec08d40758c760fd402384e900ea024c355811b04623b7c13d82ce8127011c1188047035a01d41fa84e906de37dc08d406780ce06ca03ac655008e1c1425986550d920fd4274863b008e15f438280750126178495390a28127024c1b8836f06761a3c0d68af881274be438f82d080eb08c4023c63b0126043402386551b9a0fd427483a7297a4fdc239870b0af601d438280b50b02375c0b58183033e35641878b6b014648942d0936f205a306c2f18221044e213c42e838b1fd60d1c73c422790ee17fa110ccd519ca08848fd835316fd028e32a86c9080e028a05ac63b0126043402386551b9a1b24385857b07ea1c147c78749016a35647b380b1033e45e48d68b2718f102d632a86c908e61c2c1439105016a03c409280a30365011e049810d07ea13a41d394bd27ee11cc149863b044e4cb416b81a9033e375c9b59183220a131c2ae8046844f024c08683f509d20e9ca5e93f708e60a4c38583b105461c141139405280e0f4c0cb819f033a35648c19105232204dc2ae8047138235946ce8e7f07c23a5a113c093021a3c44149870b07ea18ec38286870d1e0cfc39282270e6a060c0cf802b1ab20acc7c7865925f60c32159c09307ea1c140cf8d59032e18ec392810d09d211cc1d394bd27ee460c88291911a9e157420e8dcd0e6e011a113c63b07ea04342748075012611cc9a48725297a4fdc6eb936b16b644bc39c855311963d4c23e84c714861f8c42e822703d224f42d64227874e011e6ea8046821b089c1598093033e447c3a982ef021a3d1a177c093044e067c5ad83f900ea447c3a9870b01620fd48d6904f0d161a1c1598415016a029c18a864308e63d9c1778e750c5204347068df1118e207c24b8429255a178c99942efa35a00ac347868b021a38341cb865b1ea6108429181d90a51089e15983150126) (ReplayFast.packedGroup 6 0x14642804508ba3644407880d100610c4248923d0e8e31ac64682670011026603c8c5100be000464180510a26073428e8c8918ae321427680fd015501e602f8c5d0002320c62385af020648bc27c80791916144c0eb81d9039a2b6428c851d1912312c6408c57190a118c06c808f1b2220443c09249225249d416d8c6b18ce3cb41b6833a80f348bc27c81570206010c62e8001190600d40288c470b5e16946438c89191e11dc002930f0a1a32141b68f2d0e8e06b4022845d1b2231dc71f8c49101a06846ab80dd0ebd010e0218c5700f2314491780cd09f202ec642407980be010c62b81c91896000464180791912118c62e805101d6200c3d58dce8087000464180791912118c62e804318a213b407591890131010e0008c8300f2322423180510b5e48bc27c80cd190a010c6c840cda45e317406680e118d6321c2358200819b48bc28d852118ba014462385b31e5a0d143558e3f00a631841af8c7704c21ec40f9407982ba01e4065d4ab190d01e662e8001190616c42d784f90a2a321422e8d91101e203440187a900f210c205dc001190611742d78d911022017c62e805103920c2c6254079892201440f680d524da321a02fcc5d143e41646288001190616bc02f8c8908c6169427680eb191620043fe880d0f2602649908c5701f23d94a1784f91b22321202fcc87188e057423b8775191e4af42ae40018002321a021c80d107e151a000c20518d611c40008c89008631747e5805904aa315c03c81bf037a320462582e501b6023c05e878110221ee43e180cb18ce09bc135827118ee3184646812f00be48bc628407988e21dd4013916c80870004644815d08e2311c021813b042e156a021c043040a31ac0708001191205742d78517191e247ca0e87470dc23234524887912d602ea021c0011912057423885150aa90006238820518d6014410e8c5d00f2010c000905918a203340ad8c7703f204f41838c84827b0994070804508be04f47cd933d09f21e3c298813f01f24c820fcc1f91896087423880790086000482c94cb18d107e6624820518d611c410e807900860004066815b18ee099462e905901c2014401f81f9027e13e409e8c85083645bc645820b8b4a287a09ec5b10b5e117c24c40cda0b201247a080ef0365010e018802f18a231240ab80ef009100060008c8d08ce0814635826700f2087462e80e108e2082c642841b22de322c9628133009203a4625803f1e91000610e8c5d040a31ac62380430002319c0668c85027a082c12f810a8417011407080510b6216bc7cd875f0f5e203422484f9245e4424628413d8066042e2dd8c60819b106c2e985b50199000612c800080870814635821d18ba03840288c4700c6117c642841b22de174c2da8c8b0b4a033463380430195033695885d70416403c31140cb8b6616bc0854079840a31ac10e8c5d01c201442d985af00f201f412a80cb019a32342238c670002117c642841b22de322c2d281f30f521efc085c24105c20b8c64081d51895033612a80e100a2119c0008c6704de31dc08e886124e5000607080510b6616bc0008c4b03ae07546458c810b4a0b8412080438f8a07ca000c0430b6616bc17182410f7e1f0c3af8781000202f2065c25500fa01e410e8c5d08e2081463585b30b623d0409b813d20b2315c00f80f902163144065803118ee0d3c7918c8d18ce119c02180cd0012312c0478756843b11c41028c6b00a216cc2d881591f960164079825518ae087488d90a520b2007c07c810b18a200c40658c77069e3c8c6468c6708ce010c0668c4b01b6023c78340cb98a2007c12a85af0486323413b844718c2319c1a88c3105b60b8c0658c4a8487314400f84f9188e16c42d78467023a21b4437880d0f6e11240978c8518c216f463f421d80b2315c12a8159040a31ac2d985af037e06f46408c4b01b60b9492487810f8621841208c6704de258c63b811d1919085e95e8c8e840b321c2539374834303d40ae84790292064412a8273191a319c0d08c60828f09e40a3420189f203d4028815706b20524024819118ee323412a827318ce31840d08c890da2119c422811c83f3029c95f41a1806616bc02f80bb048620520cac15b1e8206ca0a3c47101ea00f20a0c46301d504be2d98351043904762d786d104d2119c2f740eb8b6213b421940c18eb202240d48c4881771454642804500a2017c23092c0811703846438c6b00c309b41a6405f8b6216bc27c8515190a1184224405180a231740a28c55029631440a88c7702a632240a08c4701350146028805918aa050c0c98c5080b306d4060405180b201842d88c5700a231dc0aa814d028e32246288c55240e41649178c8b037a13e428a8c4b190a015e25d812e80a3315c0d38c51028631540a78c8901fa016402b805100c2017c0a08c470b6616c42d7808b068a1aac0ca81c1037a07e46458c4b08ea023c64687590eae1d743bf886f0f121e9c89985ef023a05cc2c2875a8117315c0d38c51028631540a78c8901fa015c028805f028216cc2d88201189203ac0d0886d0f7e1d5c0478c4b037a022c05d8c66834345cc646806100be16bc0d0420198ae069c628814f191245cc64680fd00ae0144030805f0b6616c42d780890eb221bc0d0c2d90bdd03962d9834506d2087463040bb8b6616bc12082db0196007c3ba408b837a)) (q (ReplayFast.packedGroup 6 0x321c23885b3007e058c02f8007189212a4077808b1aa60124630802724e24d3c151811b0436458c03c4007800a320c01f8163190e11c40008c5500a203040038c6b080603d40a4834d032209cc0088c77191a319c63087c10f8e11841c087b70f3a321492b9325068a13e409280f90259001e06080051906321c0038c8d08c24ba4642400780be00fc0b180051906321c23885b300ba1e14003804900f209dc3e08c610f6e363202ec0c100ba017c0028c83007e321c238800118aa1f1c03c80f318ba032c3d487ce800f00fc02f8c87000e32140748c4b000a320c0b18471188e4a5ca4f84bb05b60b8c6458c67242a0d8402d87470a121b74372820c8197321c0028c8308e2017c01f87c700f203a462580870f7a00240008c55008216cc2d88fdb0eae527c07c82db05c64d3c63380e51df5030602f803f001200146418c870002315402080510b6216bc065880d0f7e004463580df0ed221540608c8d000e321422484f92429030602f803f02c6321c2d780c0802300fc0b180051906321c238800118aa16bc20180f5069a064413980108197017c01f8009000a320c0008c55008201442d7886d0ebe037406f8c5d18d60cf41b08c8d0d9e17ba02fc005190600fc0b18c8704aa0d34635826704be042c646403f990e0014641800118aa322404c92e9190a117c01f81a7102e31743cf824700bd026627c80051906000462a850120ee3212045c0ef08e2058c7878048801300c4017800918a1010e2d985b111f100fe2d885af0a021122002cc87007e3224002814118a2000462a85af033a315c07f808b00863212045d26523360262021c005007e32240a08c510b62118c2188491034e31740008c55033a315c07f8035008201442d9916108d6364c62584c91892084c04780f50eb21d5c635877f0ece1dcca538311293d00fe00285b1190e11dc0458c5d007e10c424889e0807f321c23b808b18ba059c079804904aa00fc628846508ba010c6468c850f820ed44de87b718ee04bc630408b990e11dc0458c7702d215743768c8e811716c400280cb1892022c248843108ba3214643803f18a2000462a80fb231a1eac9598d331895022e06e8c870002315401f8c5101f600d4045845d190a458462592b3286d032e0bc8c868117000462a804100a221cc91e8c6a807f00d40b1803f191a11940d38c5d011631dc643800118aa010402885af080631ac13380e100ca21d4060c5ef0d9e48ea045c1a718ba16c4002803f191a11942188491006a022c635923d190d016e2aa86c70ab900fe0b18005006a16c423d803f08621244643814918d6016c63b808b13c23172045c26500023154070927e80b7321c37794a8807f018c22e8c87190a001e0038c4b01d24d9a003c163029231ac23d800118aa00fc1938bf718ee001c633403f8b6616bc0778c49007e319c1718e4f048100fe2eb85dd0dd2323a002c8091002200c3e38fdb0f56001462e803f08b6018c02e846308ca11746448c87191a321402d8c6b2212314403c80e901de312c624949f05b60b8c63392ff0052368a03cc00118aa16cc2d78163064e2fdc63b947718cd016e01f8465191a233c643403f800a317440087950002315401f8c8900b631440b180c101c2022c03c8c6b190e319c62b8403033631da060c05b18a200d43fe803f1912000462a804100a2019412a80c118d60994133825f18ee323463086ef06d23cd2060c00118aa010402887fd006a019412a803f1912016c6288163069a321a02dc0350ffa00fc64488010f2a000462a804100a2226427c805b00ca02ec63580c118ee100c64340c180023154130825b006e318463393bd1901016e0028c5d0ffa1e4c40487bd0002315402d80e101ba31ac6248c870806277463b8345025e12b448e8c60817709941338c772556323201fc00518ba1ff43c9800118aa00fc62880fb09da4c8204cc50101ed01e606e8199189100fe01a88010ffa001462e803f00bf067462b403f8f2a000462a804100a216cc2d8824701fe361427c85010eae322c6428085011e02246258c4901c6454406781db19023a3463382f51bca31ac64680e104ce0192004c1ad189100164008035001200fc64484ed000a314201fcc8702ce20243e380431002203442a800118aa16bc0798477009215748a082550d9e13e42f780f7191a32141da8bf7007d010e0008c550b5e118c232845d1912321c6468c8502ce03cc22383b5007f26f4008cc6718ee35a463040098ffa1e4c0008c55001245ec6284009900200d4002c00118aa01042d985b10346064c6248c57011203fc3ab4001800231440d380048003001402c8c5702b2000464180350b6616c407e8009037a312c01f808f0eae20040a08c890196000464185b1006a001402c8c5701fa00240de8c4b007e16cc0478757100205046448011102e16bc27c851501ee3212004c00500b2315c07e8001190601442d7911b09f2002440780f7190a145464484ed23160502004c00500b2315c07e8001190600d42d985b1100605046448515190a011406040058002320c01a85b30b62317402f807918a2001464581d7039a312c62b803f01b2023c07e875709490016002804318ba311c2d28c871912323c23b815d28be156a002c07918a2010c02f8c5d0002320c2d885af09f204d40998099191616946438c89191e) (q (ReplayFast.packedGroup 6 0x11dc028c15d0aa900fe0018dd900223a7401f805704163a6a01fc007000637640088e9d00a2169474b8e9b08ee463c01f8acf1a310146003801117361d6c5e2805100af00fc68c84b11d2d0146363942100a20de4351908a80a3148c2708043a4963a5a01ecc9101c2037406c8e4919b634642639175094212bc1784007800e055c08180031bb2004474e8c911e5a1aac01e8e9b245e52f436386f50de20db428d8e8f00d23a5c06a832c807b001c6488e97035a3cb4355815708ee52a4a55805b00e2143457c8e3f0552298a003d05902ae000c6ec80111d3a32442d285851d2e3a6c0ce89ad035a11dca54805b29563cb4038850d08da38fc57c82a914c1000e74b80031d3603cc01e8daf09a6069c6ae800f029e03f45cd81190f1a00d40088e9d037a001c68c403d836a134a007cf1d2841001e04787810f4a4a5c2c281728007000c74b8007026a4722003ce9708ee3f2c02c8daf0006145c28a84f902b2004474e8137037a06fc68c8e85007e014468c808f01e611dc7478115000e004c17280db017a003c3c084610f1a3a7c1da82771cde498c70140079d1e09e419e94cf0322001c9138e6f1d3e389c7ff837d15ad003e0188d19011e095402280bf00ae1e04007876b029a39bc13e827904de3a7c68187c91c4d000e0ac813b216243ec6d781a919b6040c6ae8159192206f40018d1901ae00fc8998781007a39bc0ee86e70dbe350a01fc0111d3a12ec067403d80620e3c0a6803d0ed6116c2aa403d9cde096c132826904c2017c7138e491d3e380c01f8e86802300440e084d31d2d00d60d48cda8023376405d801100c23a6c74b808b0086499c6f18daf1d0a029c0ad8153000634640478d631c9209e40a380f5029200f47438e9f08d600d405492490f0201dc7978e2704c6380c74c83ac81530b6c17593071c4d010e6ec80611d36054c74b80bb1cde02a46d7804303b2075c74280031a32023c0f58d630f5a39244678e9f28321be44bb92f6808702a46d78e6f1bb2010c0308e971d36022c0a98011017604e46ae81b300624b1c256800310e6392406691a10a623a7c134876c815300440e68f6480c301840eb894680c349e46d780111bb2346404780ab1aba052c0308de31d0a358c72484031d2d018693c8daf1a3205740308e8503b2251a021c0a91d1e26546ec80110086499c6d78de31d0a02ec74d815303da1ea47ed80a71a32023c47b912924ea0b6c7248e2704f247e486340a783ae4544711404381523a3c008804303ae249474b404381523a3c0658e9b0086376400880bb000648bc05340cf932a3a3a054c0a9019749dc74b40ab802248ba030c08f1bb239bc0a8948d1ac60bac7248e9700c2389a054c011245e3a6c22f8dd9008a004405d8d5d014e499c6d780fd1bc6494ca108dd901763a6c0a9801124ce36bc0f687a91fb63a1405481d71a3244a474b81471c9102a600891f2814f35740188dd91d36054c053942123d6017e737826100bd029e6ec803102a647ac7378dd902a607d41cc811e8023376405d84f90a26147474780a90156029c065801119b5017e02f8e028133129c74b40119d36117c0228dd902a6324474b809900e6033468c8491094e4b4c74394210eee201400840999bb23a6c74b8e6f1aba054c009809904ca4b2c1cf92fd0f1e50848b88dae819b39bc6ae80311d36468407a8e9f283209a488084cb2841032e0558e6f0152357401885131d361474747845f008a37640a984f901763a5c256819f1b5e03f44398e49234250642a4891b2841029e05580a91aba00c46ec80bb0266029a055c0ab0a3e3a5c830918e815702a46ae85131d3614747478dd902a6032c0e681d903ae36bc7428d19130a03f46b18e971c92051c74394210155032e0ca80a98a3e14646ec80bb1922032c05481d1035a146428f8c911bb202ec2898e9b019602a40ab8153039a07640eb8daf1d0a346474b89851ac626b47248691029203d41ac835f0de20eba065cc91006603067018e3f1e5902ee06e80d919b64b1c68c40a982ae029e73785131d361474747845f008a37640a988731d2e39240a48f9d04d23a7a021c04322de3a5a04ccd191bb239bc04380a70026054407081eb291a1eac16d82e31fa2389c05491790551022e231807982c23a1a034c5a508be07ba00ec0e101b2392468c8069228a454400e917480d312b474b405f9cde09a42dd8e9e80bb070c0db8e851b5e0e1474693bb11c901460d38d5c8087117c2318e8f08363a1a01fc5b9085209cc64880f1067a3a6c0218d5d284200fc73781651d623a3c2ea91b71b1e14043ef83a48087057c0a48e96807f0cf474d815508c603e42148d5d28423a5c01f8491234100fe8c584348023106422e842e80130554233826912f60472003c27300d1001623b91408003000462a800718a203ec0088c8901320b743cb85b10b66000462a800718a203ec00480410eb200146418c8708e2246c62480871896129c8464011990e004462580051906129c0bb40118b6216cc0008c55000e314407d80090082004462480870eb21e5c3bf8757008632146438051007e2264920949f09f2110416d88670472319c8bc8c6101760984635840318ed00fe0008c55000e314407d80090082004401f8c488087001464192e9190d00fe06b80870085004664380051236320a003c0051906) (ReplayFast.packedGroup 6 0x28640348a2726f222e443b8a210c824e2c2f685e3103e01c431686fd059611fc77b939d08520a9ca0189f880e3019450a8a1f00d2289c51290b51172207c50c862d142e3bdc45d87631bb616b406e8071085a22dc418869b11b6235c0398f3d0dae2604a2b4073944a1ad4501407180ca28540348a2714320b2c50b4069943e01cc0388a2500d22862038c0711452019450a804713f218c450c874b1e16288c2bd83ed001a28745078051050a17c451085af0c8208c450b4071944601c403940778d5e135c454913880e715ec50e407180ca048c50a4069a3f6285a032ca23143e28642be8579143a289c9bc88b11f12135c1648a1680c7160c778406184ca0e7202fcc410a4a27fa02ec1a912c9016e0b291d280b3023c0a9948c80af221c33040518d863112021c325015d00fe2b5804a807b32f4673850119c500ee7128e4505c6345a01bc703112d00d638480b480671c0c99a402f99762eb2013c57d1195008e1f78022803b1a341264011859a11ca007c7031129002e38083c4800f013414f4005858e2832001c00b003a00140018007181a004468c81c52586003a008c00b01ae00d2007c00b1922336c06f8e9700e63922003c0050006363c0038d5d22d6508474b84710021002e74b800b000a3a6c0018d8f000e357400780031b1e001c6ae80fb028600cc01392911bb1009e0138dcb1d1d009e0178d19000a3a6c0018d8f000e357422f850111de3a740138033800a001ca1084711236129c26480f31e1612d40d9400f9d3a30342d28dd901e6003a017c02f1d1e3a5c0028e9b0006363c28080e9000a001c6ae80031b1e003e007916a805f002c00280071aba000c6c7802f1d2e03a423584c9094e50848b5402f800a3a6c0018d8f000e357407d814309f214c483b8e8702321e3c4038e9701d211ac96284c9082e12441d5400b800a3a6c0178e8f08be001c6ae800b004e000c6c780fb1fc500be00280070016009ca108099254d009e0018d8f000e45ac6ae400b800a3a6c0018d8f000e357407d8143008213e42808e8f004e04643c7802f249a002a017c0031b1e001c6ae80fb0286009c08c8793108e001474d80630a9a00bc6ec91690d9e09541ca90ad1cdd00be01380031b1e001c9448d5c804f001474d80031b1e140474784f9000e41dca1040059d2e001c23b8027000a07a401f400588ee000c6c780071aba03ec0a18dd902ce06a466d855d000a13e409587971fa200cc0178e850386346496892d2806747246ec402f8d9e11dc07981670092000c6c780071aba050c01784031e460adc8e980131c4e380c6dd805d1a3100be12a80031b1e001c6ae81431cde00dc1bf923e804f065c4fe84f90006363c0038d5d01f6050c09587950f5237640cf918d19b5004625389e0800f069c003400ba0ee3a1a003cdd9033a36bc0018d8f035a336c06e81e7006637640038581001606746d781ad19b6004474d8e970116000c6c78145008213e42808e8f08d61144013802f01ea0d6446784c91cde3a7c248826911f500be66d80dd005e000c6c781450082004c4398e6f233e0aa41678a7a80673764005819d1b5e06b466d8e9b1d2e022c06e802f0006363c0a28041192200cc27c85011d1e4c2c23586c508a2009c211836d1cde1be443988cf1c9100ce06e800303ce363a008c08901ba00bc0018d8f01fe3a6c0a28041173634bc78a94af24ba07b427d853300221ea48f58e870f42124c215817302e21d5c2b18285066a08dc10a820280233a6c0018d8f09f2140483b8e8e8017058c01e8dd90006363c0ce8daf028a13e41238797035a3f4466d808909e2455c248855f140d001e6ec80031b1e3a7400385a51d2e3a6c23b819d02c615546d784f92292091c0d68d190f2e336c7e884f1092205da003cdd91d3a001c0018d8f033a36bc0d68cdb01ba52bc48084f91d1e058c9928e96800f000c6068e9b1bb2000c6c781450076091c0ce8dae8007002c91780511aba000c6ec80431d36054c0088033000e015c68c8dcf0efa494a02bc0031bb200cc0088d5d00a252fc6d7800b0212072409f40518006007600e8dd88023000c6ec80111d3a169474d80439d2e11dc00580508067002c0018dd900223a7402c800b0066015a01ec55508ee3a5a019c0031bb2054c297800b000e004474e875b245e508483b8e8f08be13f42a5883f101a111420b80428017000c6ec80111d3a32440198e9b0b4a002c74785210a3600f402d875b28423cb45e281030d560db437a405b80223a740018dd900663a6c2d28b9a807b026400592a71d1d002e0018dd900663a6c0a980111d3a169427c800708be151c41f8841101a3f4463184451d0e105c0058e9708e210f46ec84910952045c66d40338a2a3a3c286851702ba13e40018dd9006600f474b84770aba007402d845d00f1016e022815d0006376402d8e9f0dde052473788730025016e23b804502ba000c6ec8c9100b639bc04d84031aba004c1338eb2803b037400e8cda80b709a40228007000637640328873102e392422580f50322172c713403fa31e06ca019cc91006200cc0608d5c807b05740018dd9192205440a58e6f01363572003c0071aba000c6ec805b007e36bc0d980fd1d2e357401e891b231e494c23b9420807f00fc0848e9700fe04ea02dc03f000637640088e9d00b3169402bce971d36))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc5c4408b8c620a141998703206e0ea43b887e1111220841ab86610556126a037c2090015012e31980fb254e261a005c03500160a240058047018e0264048800b80960264023800b14c6297434f810a8017157c213804b01320ccc1d8800f008e0d1414283d901161a7c26b800b17162f0c241862b146a03ac5e0806f1529002e023855f084e022c26b828501c60bcc0bd800b0ce6040c32782310c562c42081ca9d00de2e32045c285173e2e14315808b02f62e740378a9e809702640258b948133003c3508047068a02645368b4f0af60fb40be8103279e15f45df8b15043e2abc5c18bd70e020cc434f84d70506191c54384811b861c74953907917a1026600786a1008e0d1404c811514c62d141f6817d02064f3c2be8bc3161a370c5528b7914de4a9c1418401090241e42824115868a003c04c855f0d42011c2c3811507da05f408193cf0afa087c6e1869f09ae4a9c83c8ad11e962c0c0918b10822b02645a4812309b5026604c810d808e15ec1f6817d279e15f45dc8b0b1bfa33cc5bb86430d76122a085cca314a5042632486b71ed6087a07dc5f10bbe48a47ab40a1808e031a048c3d9222615ec62c8b0a8097011c53683d9174a135c380869f1792003c1a293f5109e21343e68e0514da17c40378bd71eae0284557400f801e15f42bd8bbb0122012c5ed4091806a003c5d0857d16fe15ec5dd80910b023b547c48857178a16745c892e1175d038e1fe931f1dc6217a048c00f008e2f1401a857b177652ec0718a69174215f45bf86311daa213c4298f4300962f6c07d8b911696366c8e693a51799012e0078b7f178a048c5e9400f868a00d4048800f0d9e006402580998af62d0a025cb3d021a2d1200cc04715f60fb47f290ab074e52f433385530afa0c942638e571cf2360c251400f8d9e52f401a809101320064025862b001e042404e83330e061a6429b81150216045c5c685af0bca44ec5c241178b3614dc82e8ef50af22dea08ac0990032012c315800f021214dc38184d908aa37d42be8b7a82172e2482e8bb682132ea45d58a37172d003e04c804b0c560064048803505460f6414283330e061a641a285c90caa1b24084800f175225544ab8b87174e19142c284830526427c2f193971112221c3f883a910460efc2d885b3097a05bc0b692df0891003e01a80910132012c08486cf001e52f2084c6c90caa18ac1ec82850666166ca11919907f20eec3fa87f319560e1c548400f801e02443648655013218ac1518699068a2e2484f85e323b5003e29b86b301221b2432a80990c560a8c34c8345001e181c084913f087e14d42f191f51e75042641b88a10da6178c84f404b8032024401a809905460ccc38183450d322e3c5d68bc30d6614dc025859b177201d45e586550d92427c2f1914317862e3c29b913f087e17849149401085208645cf400f89b214dc35983330e061a6443e883d227e10fc29a85e3001d01d626c86b30b5e41b436a404b9786024404c8b8f00322eb42c4853707b20a1419987030d32012c5e58075173d012e199919907f22c4462f83ba8033024401a809905460f641a286cf297a00641c984a30d9e52f42bd8b0727e20c94367906f0096536c8fd8cf2809716740258db51cbd012e2ce800d1b6a391a00cc0350122026400c93f100962aa4553862b146e2a7a025c0350122026400c83d907621a6408482a316222c3c315880b0095042619b87dd173900669f886cb07b20a141998655262a0fe41dd87f50fe60e1c54880191621026604c804714b9026619b804714a5024608480910af61b3c283848f0b0e02640e34109812215ec01a86990d9e0d141f6821f297a42ac83781090b0e0262084c6cf15463c6c66a8dc8820705f49a640ff94aa0c4c54b404b8d62012a063c57b14c102663578699182e41bc00583490132182c06340fb88120fb40be8e2b079e187c345832881d7193c07540f599ba004a079c04714bd02961928cf30025012e2f2827a804b03240524015802a396200fc025003e043c02540ef8c4e1c3c45d8763117221dc2c4936d272e479c2d5826708ce14e462d40eb850a120c37f91cd27ae3d0c461861481cb0b048e040e3808e29a4141828515563ab45a540dd8cb2437401640d79b662e1206ac02f0025033e363846c8127024c54b40cd99923092065cb97170e347c5d340c19a06345205fc61f0c02494416940b587ca064c05a40bb86ca42bc10840b5867251ba057c0a3173d02ae0e98370806301241d2845b068a00c2054c1210365026e837809a814f4db4a52939681371a5c35785870016135c60b832f21060e3c1b9882d2741026634c86af0dfe161c26b929f17d219e433d86088117366c4638fa480ff1334339823080f3155c0fe4073955e2a4435d8f590c9e2a72038c17d006901a606d948880cb102401a404f86721aac1b891310422060c0364041815a2e7a018c0410062407201ac07300e2286450f80350a62286c363852f00d2289c511937911623e2403286a30be21bc43a88a170e0e14d49fa92a7089a28747dc804e806b28640348a27143e288c9bc88bb0ec6169c4d18a1900d2289c50f8a2326f222ec3b18065142a169c2c088b11f1222e443b80710d8601cc32a8a1705964fd49708d6d0852287450d85e30d464d6ca01903b0b8a48a4227803480e7288c50b8065142a) (ReplayFast.packedGroup 6 0x26c90d800b07ee520c02f8d0a8137002c01083f70af21baca419087280502660058a9d15422ab4554910f153d019e06f8c2a80bf017c2bc843c80b70d0401540218dc6016c37580210b89017e38484e51fe9016e2bc802101321c2436d86e30dd6520c96793611c41008636d87090dc6008408780990ae64a0c90d402180161d44050805f006a284c0108275111a351402d8e3880bf002c050875104ea02640c686db0dda017c446873901361c2415e8487035253ac69b9409143d017e00580a10ea209d404c818d0e121b6c37186ed23ee466476b81cb0c2e187c30e86590c02007c8cf806729d6039406080a7115a017a053c1a91671019e16a918300cd0286005875104ea1c242b6856b0e6e486c83d82bd0137016c0fb81b28133002c04c875101360c248d6873b2242284a04dc00b0ea2026413a87090ae615bc90d812920f6176c0cf89648133002c37186eb0ea2061c184873b07a2186c2e0409780161d4204ac00b178d020e0058bbc80ef002c5ec406b8b3600d202ac483199a22e445893db07e1013e9f488b910ee20a4313858524023bb433c8a2c8097002c30c404780162ec2021c00b0ea2010a00dc32501e9003e0818c010b062fe2005c0470016003c533400b8016006c00780ea8037013c01a804b00361b2c25c93f1008e04543a594bd0afa003c02a8b7314ea293c0518a570b0a19141458dea80ab012c00d93f1008e04543a594bd0afa003c02a862900d629dc6d081ae80d7012c08a874b297a003c02391fb14b50156007804714b1006e007801b01e5013e00780a08097012c00780470af6298c530857d14b2048c533404b846a003e025800f00362e5c5d2857d16e62e145cd8b9f0af62e6410f8b3f050a011c2c286451bd602bc9f880348097003c5cf800f009615ec2be8b9902462dca025cb9b001f15f4025800f009e15ec70b404f8036003c0258fbd009e15ec5d38b77177618c403586cd176e28dc5dc404f8af6002c573404b801e15ec5dc800f009615ec5bb8b4300aa2e2423f804f177e1f8c4638e1280ab15ec3228b88809f15ec3a5800b022a2b9a025c00f0096011c069857b0e960292025c00f0af62efc0868a1c80330c9406a400f809e18c402a8077001e012c00c80950106387c51b83c6812b0064007801b1981006600c804b001e01dc02a804f00360254365806a812b18c45d78bab146e2eb2025c00f009e015400c804b28fd003e03b804f0c62015400c804b012a025c3638bd100d62d3c142800f1729025604a8018812f006c5d9407780ee013c02a80190096006c04a8bb3003201dc35586331a8d02563a5811480ef013c02a80190096006c03b947f1982020c83793fd1b65020e023803527e21674a5d83251b42131c72c4077a8fe18cc35583391e320f9ca0286c90caa011c2bd870500ee46b4041947111364e3451f81210bea42b4895809680ef0f9c19c94050d563c6498e818103060c12025c4d72272214446485870d5618cc09180771f4a2f4c18e8bca8033002c02a80190b0e013c90b857b00ee2bbc09180a70212291200cc055009e18c404c800b009602e400c80348097002c319804b0e962bac20f8ae107da003c1428ada80ab038c027801b1752082458694bd07e62f0c26b857b1792190c35d809500aa19fa04ac6c705ce030c0be83f9012a1e42035c63305d1013e5bc806b1706013c59d828516fa18ac321807f16e101ae035800b0e96045456f406b9962013e0058adf00362dd407e804f170603f408383ed01362dfa027c3390d560fb408380470d9650347f680c3010601ac1929235016a060c0ce804f00da2bdc11192af075a42a4009873b29c103f600d8b7500162b7c038c07105cd029e0258bca8127130c25e80a70221018e07e8ff70231012e023804a803715ec00d8bb50afa2de42408bc300c61fbc5e440638412006e2be857b0016006c57184f90cee213c426881f0c661a9c03185d115dd018e005804714a22b7c318857b15ce120404986c3092a10a4675401b821615f427c811500361d2c0d2902510a223240138b9f24d62e92013d0251f12215c031401b8216160c27c8667003613e4013411587e63c2a085c3f30d5615ec5cc8bb91e1615ec2c58bbf0e962eec31985d110b634e45c441038b12161461340fb8812426a075c04714a1038e0058ae880971b1402540c78ae20c8a04cc00b15e5024e5748af315ca1bec5714091967a022e54e83fb160901be3a786cb2875015e7538d1b09763a82020cb2b177d003e2d7864b0461002e007800b0e9615f43618047068a012c785857b07da01045a48b4314aa2cec5a3862b001a1c0424080930c820abc14183130bc64b8c02b4041801e002c1a280470d8615f4025806f008229745328047001e299c2d7800b0e963c2c006857d14b215ec53083331232296c2638585113e33fc4ea8a5f0d7e16744fb4041801e002c2bd8345008e1b0c2be804b00de0a140208b7316ee2df45bd862b0b5e19041188b708083003c005874b1e160d1402386c30afa012c0378091006a1224020800f001615f41428035098e122424086310d3e022c5e58aa9171e16bc326823081170f5c007800b0e96003452182b1055e0e3c2f18c9d01150246007800b0e963c2c1eb857b068a011c361857d00962edc5cc8bb90b5e190434f800d05620abc1c785e30116)) (q (ReplayFast.packedGroup 6 0x3a8c02885e3115e21ac7a7882b111625fc05380bf0cbe180c26282eb147638ca05fc61705c20b947198d2522ea02fa078c1730d861d0c30b8fb708b203c422b40e581e603945cd40f382e6178c07981730216178c86580510a5e209c61b859b143d042e2f18c0701e7027402840e58d86432c3838b8b0d361bf44578df910ca1d845fa93e9065e30dc2b5921e803f05cc3618eaf1f6e05dc04e801f01e62b2455a8627023a22bc432876120ca2e6a00fc17302ee027436190cb0b023abc7db801f01ca019e08e806681cb04648878abe80cf173451988ae803f1b0c757801f152e05cc0bb809d1f6e1c1c55b8067151e1aac0dc86f50122308481a8ea280cf1af42d780e50c4e2f9426a8ab0803f05e40b98177013a1b0c3a1863f0c3e432c2c08eaf1f6e007c313810b1566047432e88890ec2019c49083d71aaa2a3a08ec5e300a1042e887810b0bc61bc43498e611731042e3138d6d111622247a780dd1589007e072811d003e042a0bcc06b219505de3618eaf155105ce865859d006905c68cc86cb283505be0e4903c82db011422f8f291f3a16aa0b4cf631641041e5e28baf020e2cc44e28b2282cf2df4090894f1705059605080470b1602520b1c12b002504f631094468253157c0604127812e3b2207dc12b003214dc11d408f832e47da008c339212200448ef4063811e018a02ed3e300b903c62fc843727f101366ff9378803b138c026801c81bb212c3b08fc3059103460ab8ae6819318a49ee40c79f12120c16485850ace19e41db822a81770a8c03a408587f6236412e407b999a1a7436081f080cf212c3b0831e80630374451402f814a006401c94db0c4e3824057400580ce1b2436186ad000a2f140178695143e4fec6af8bc1171600c45e1402f812a001600280850d16280c57d807b02fa440c017811e810b00149fb8a0280f7019c57d8b1c800b00d400286c3081205f409580d080eb04ac11d40058e661cf42c0807500ce1b2436186cb0d5a1a2c2a990f921b201ec00d817d27f60f3c1ea83a70b2a0f5c1298713000a22dc458812710763e247bc8ce517323a048a7853c80f71cf436186cb0aa61ccc57d90e1074e24f46ea8e8080eb00d40be807b0e7a1a2c1e786c300ea01da03dc0350d8610247cb812b025200e203ac6c90212047c03383e501861a64198803515f6020c075870100e9019e36486c30d961a2c0338bab175e1a5403d8a5f010a2a84a0283d7206222dc41883e503fe4ea45d640858d9601ec36182db003101ee34583e900df03ec01a40678d96011a00cc12b003100fe37b80170de1004600882f91f1900f68a58120807304bc11940318c8a47c2017ca91160a2c2c8648a528043025400fc53104fd005e01080170dd6046a00bc01700d6025a00bc035004201bc1b381b106ca32d401c86e30db61c2407882a5273630843768b350192007c21280c70aee15e41d083a30dd607840ef9125002e103c2638cf929c200bc2e087b308d2171430d82510176365401e8e21081a00fc03d845b010a1dac0338777055635d40188d4880df008407880c9003e1b8c36d8709054a4e6c61084250af200e41d0855f0dda1bac09e81e103be451489281cf06d2005c2638d3729c2012c017846900dd04f601080f100721bb436d80c70af21b8c064801f02c606cc1b485770dd604f469b89910b89058e09e83831a6d03261f28308803f1b8c36d80210e1203c4152939b184215e401c801f228a077c50f401f8042053c37186db0e1203c4152939b184210942bc80390742287c0f081df224a007c0d98369002e2f8c2638e44803f007c50f401785fe0c040648211002d007e010836706ca32d401c86e30db61c2407882a52736308437681e10742077c8928579018e007c1d183450dd6025c0a684c717c633e459a87b308d217141288d771c42116c0b18d8b1b8207b44a087ab1afe1e2c6d394971a99058e7cd91eb0f1e34fc9d68d9e81e305fc01a40178e12092c00b4039806a00e42cd80968073058436d80210742031c0788039265103c60788097029a0caa0b0c579098d00e637586e30db600840d5868f0e12031c0d3837709be30842b984e506f6157c3768097029a45e49c68fb10af206a41f582290316021401c8be31cae35f46d48ddd28f100e601c816118822eb20b0c04b175a01be2988e57007a36dc6cb82ad01be1b6201cc06f009600e42988e57007a36dc6cb831b03c900e665d8bab0072396a037cc4119763912010c021006a2bec04b400b801601ba0afc00b289903b600580ec82bb002c1124159801606320abc00b037504a6005812882ab002c5924151801638020a7c00b1bcd05360058d3a8297002c1e04149801631920a3c00b0e35050e00583c28283002c539413f8016524209ec00b134d04e600589de826f002ca35412f80164062096c00b17f504ae00587548247002c535412180162e0208fc00b162504760058ac68233002c569411780162ab208ac00b16b104460058a88821f002c61f410d80162d9a085c00b158104260058bce820f002c59b410380162d3207ec00b181103ce0058acc81d7002c5c940e580162aea071c00b17b903560058bd481a7002c54540c380162bc2060c00b0afd02e60058a82816b002c53c40a780162a12050c00b1745026e0058a7e80bf002c5ae402180421c2436d86e30dd6) (q (ReplayFast.packedGroup 6 0x545b88b8520be089c45c4015898e189c00a93a322322224a7087611736417c5bc402fa9b6028c14a93ea80330c9400280750256004c01c94db015a1a54017944121b641bc9048018805f01d409580390c4e001401a83250026536c0178137198e22e443b80cc80771a6c9bc8835223900a632c84b2803f007c9f0801f00762a8c1818028807700145578031022e2a340be801f1db629341ef864315221aec5fe8aa4803f001401883f900e6230c3b081170c4e419454f4007867e016a002c03515f603040028659006a05f48818189080e1a1c14e940d000d00162bc80048037189c2c288b2800b001408b801b0256014436780050062189c47f8aa51546293454e86450906161406e8d1f104a216444484bd0986169c2d5936d01b2054c18c816c803700ec00f8409003601468668472807700ec02b8472807700c419280a5007208ec0b1869517c64fa445d876328a6006424e80f4805302645524005800a0b6c01d93f7005100ee00281e90062014418982db17c604bc31380550076298202acafb006900ee52d802d8b0a03747c3400580ca01541aa800500aa1d240188051062600ec16d802d17c604bc5308a5b0c4e013c336869d23a2314c1eb84d0805b015402e93f707d200b485d405580ba014401a803106260b6c57d859d039a01541eb93f700622f8c0978a6114be26d452d405580624484860805480bb0174107803480bb00c4028831305b600d457d859d27f64fdc02acbe3025e298452f8a5b0e822942028c051006a102457d803100764fec9fb817d053a04ac02a8fe50b3a503c98a800d0c2e187c1ea834b06f24f4a02ac05d17522ba45c58a63176a163c02a405d80ba2e1c5828a5b171201ec570405d8c4e4db4444876101ba29846668ae680a300c401a8afb27ee02540758083024618ac0d780a0807700ec032801e807700ec9fb8034807701740188051013a0b6c03a803b00260c4c5f18c5301f60e9c9018a5280bb014416d80570062006401d803900262f8ca6d910f015d015e19c83e300dd014624e803480230044239404982b2034201dc005028500c65cf8035007600c41d880d517861a6c37e8bb9171e2c441e384d727ea0cd44268851218622ec5e58cb914ce01241ed8c2d02ad012687780d4807700ec5eb80311786035434d8579171e01e45be403b807600c406a814d155205fc2bc841323ee2df457683f9285500ee06a8bc30d362eb42988b8f0b1241d42bc8b7c806303545e1869b00760f5c01a8b4900922f5c0288bb906f616645c78bad244200c2028c0d500922f5c1168bc2809303545e18b49006a2bec5c78bb90b0a347c31793f714cd00ee01a803b00a2012406a869b029a2bec54b8713117220a440f8afb16aa194c2cd83cb0abe035437e81750af21e9c59d84c70ef218b468e847f0936326c79b922c80a3035434d8713116201447c48bc306862ee2028c04902d60f2c5a4870901aa2f0c34d871311761d8c4588ed3012e000c0288299006a418c202818906ba0cfc24680571de230d202bc0d517861a6c38988b11da63e945e586570c46189402b86bb13962e3a02bc169165d014601a80570b3214ac24381268093035434d803b0796012401a8051012e1c4c00188b11da62d240c78dbf0ada3c9402bcbc300ae017432884eb175901765618f631571015e1f4815c80a300d401d859b079605fc2bc84c71b71012601a803b01aa1a6c38988b11da62d240a6835d17ae2eb47b18b8e80772ee426b80d517861a6c38988b11f120b245c740318af2059a014c3e900b9002e018802d0d961d2432c849f005246640248e930b0a3a0c69b84f900160c9409f86cf0dc239147348cf300c23a2c6c4816f0a2a3d5401d8050809300b436587490cb20c945f18e4480631b2c3a48659005a0c945c794db1c8900b636587490062187c32c849f001600b42a780630dd204fc8cc8617006a143c6ef804900ae28c2031d185098e463c66c40578d961d2401880572332196430b861f1bbe018c028ca9106fa0142031c05105d60df469492d51a4501467178e350976341a024c6cb0e9219648cc8b05171a2a747cb823d012238a2016c6cb0e924664014849f001619640ce819f114600b48829183230a05c402483790a461a142dd8871208a1bda024c19f235e03040bf8f40806353ac0184029805247dc01a81e327e245d40f08051018204d40998125093e1fac024800a806300c407388a28093185c117843b009203a406291af022610e42dd86eb0155014601a802903c64fc48ba81b2805300d40f181e100a21b0ca75802880a304ac53e9175005348bc0d9401f803e05cc5d6801f02e6432c2c0806b008e189c065401f81ca02fc028801f02e61b0c75790cb1f6e3f640148067047a38ec71685390a6214041fd8d7b006a48bc0e681d71a9636940318d0880cf02fc0148443160900a607286c31d5e3edc7ec8081017e014400f90cb00ce00a47198ec1047a14c458c40298d863abc00f81730051019e2c08066810303943618eaf1f6e3f6405f8051003e05cc0148b8f08863b047198531047a2ca2014cfb724b2116422b80290102460c127820681cb1b0c01a92dd02e6027429780bf171e209c5dc40bf80a23edc0848bcb171a443c5ce40519f6e2f0400f81730d861d0c31f90cb0b023abc7db80e5021e03f404e844301e2) (ReplayFast.packedGroup 6 0x202436793d4804f11fc32286270dfa40dc2b0808d0565008601e80150dfa1c9c04b8021098e32740138b9b0b1a0a4414d402788fe005432186270d36417c14a88b90bc6207c43b856113de126c9e282a7085207f4a5e940314c500865c2803d002a417c4588ed300422c14a3a8b3c8043009c5824015802a038c0b28095005e00540718587004100be01780218106008401a402f802a038c321802f0e521aec08f402f9186212c00a815101c5008600a80e30af2166404a80eb0b1a013200ac021008e030c0508053010600140818727002a00bc04a803527e2045c075811f0272191c241858527ea213c3e98829097a10fc1409079024622140844047805e025400281030666028434f80530106135c38180eb0c8a120c2c293f5109e213441484bd087e047c86190790211008607580470142014c010808280a71c9c0028579002900be01780a100ee025407186f301d5013626381268093157c2138049170a2e5482386bb160901263138f751a3e2e92022c88f170d010e4ae88b11f1222e443b88290c4e191400d84830b0a4db49fa80391d12054c133894d12a2510a00ac0e3012a030400a809d006a166c0218047007a3bd40754043808e14c40504015806a047c00a87eb0c3a51440224015898e4fc401e8629020603ac04a811708fe19140218015008a104c0ac876f0b5e51f408440458252020a021c0eb0b3a187439c94511e72020a01ec121006a010c022893f12862de456f869d00622dc401e93f101de2dd201ec0430062189c0228005007a2b7c34e871111623bfc59d8a9b1fe62c0a022c035008601145ba8413018101160188b7316f2443c5b84043970600c401a8121009a0fe402293e11f2e010c5b9869b265622c47698049004e2c0a026cb73009a00d42c081210d3601140298b7706f60f5c98c8b0280a7048434d85871f6a2c5a026c04d024101260908b7703f62dc2022cb0316760ff40908b730d363ed4018404395be392c09040278c861aec1438034801f003c0028e16801f003c0138043297a14f402483371636331c45d87630089012666388bb0ec62fb4022c5830b4d010e00786950c4e009c241864500860b6ca5e8e610072161402891fb01ba266c663802d2402151441288891162038433e8f891dfe031c04990be808752f434a8e61009e47ec55e4027804e003c01a813727e252f401780430d2a47ec69a804f157d010e66388b910d2173c19b8c39163d00be0028148804f003c5cc83371615003e01a8bbb001e01dc0138b910c4e00bc68f8585178900e631380dd0b0a2bf2017d3f114862f1460e848309f2189c06e8585104a2164444802d097a3a242d39397008a117c0a985e913564402013c07717222ebc3138e091741005609587fa801f01dc3648655026e00540178bc5175e003c01c8be1004e2fca01cc4d90c4e3824164884f09ee2dca017c137175e01dc600802f1789005609b8baf00ee2f1400a8c01005f443c5cc4015826e2f140078015175e1b2403b862709b200e42ca920114ee00bc05d40398026057a00ac28100ee04dc5e28bbb175e13640078627000a1654577801524022d5c1ed8333047e041a017c12b25c900661ed8048802b16543874013806a005400c802f0072004c04b80428027025c00f83250c4e0fe415080130626294c90788c30ec241940564043864a03fc0094039805e006400a83f9006a10145a78aff0cde2cfa017c019006a00bc2028102805f00540214019802a0fe401a8019005e025c00980430d56038c321803914a6207435d920f066a044446388770cc617fc3028625028245342f188a50b8216fc11783d702d64c4c114843925ce02a4012802a8073190c3158663110e3b4c907811e805f005404b803500320fe401780390abe05fc2638dbd00a645140ea81c303b633b46ce8ded024e02240a2915709f204b40714053802a025c01780350032010c1fc803902fe131c6de855f05b6014c0df8d2b1b3a036c2fb4053805e00d400a80190086025c1fc803902fe131c2af82db00a607646f68d2b1b3a36f42f38b3280a700bc01a801500320ec404b83f9007205fc26387090d560a940ef8055019e014c0a3837502a9015601a8015012e0fe400c802f007205fc0ef842528c6010c2638709061e1aac1a2922f00aa1a249948185027a015c09d80f91bda4aa46b2405780fa04c40ad8485049200aa02ac3b123720aec80389d5028e3ef40a54039812a038c0508083242e0482017c015003215e401780d3014e026c52980b51b0e02e2017c0ed0c560a1404a80e3014203ac03f80828033005400c8a6d002a00641fc8245066a2c5200cc64307f2150431383f914a6483c461876120ca297200ac0350816006400a8039025e1cec39c8095005e016c02a805680b7104c04e405788160c940b08e5680ab102c09786c3000a14bc17e8055009614c4023405588160c942bc84c71c8a06aca70402f800a1b0c04a8123025e18ac0178115021a06bc02f402f825e015408b802f023d0156315804b010606bc075402f850a18ac1768085021100561fc8035081600640028015005e2e6c5c58645287e189c3389064805f00bc0288b3d160a296ca198b8480a3189c9b688890ec20374703402f8c4e536c0518ccb199d00562cd86c308160c94355817f082615e4152809d1ee200fc6f985e3005e)))) (q (q (ReplayFast.packedGroup 5 0x222400284bd1d1235b49b6892f1266117ca4c4009802a189c00b80090e2a22e445888291f12002c32284830592161400d8039098619b42b3804f00b1002e00b80150c4e002438a80350042002c57083330052022c01340298d3a4fc45c3823f1609009e0108ae10666005c00a862700121c544588eff1f1200d4005947307762a7430993f1008900265c58035001600542af800f0d86008461d80170c4e2e6c3888cef1162160477f93f300110086013802114c600540058017004e00845c58627050a004c5cd895d19de22e42c08d9b23322f02010c029004e005c00a895d117221dc0108a5b050a2e1445d87630f9a00d4005855f001e1b0c1a2862727e64fc42c08b871e660ad401d93990b5100a60138017002a257445c88770042296c67d8a9c804f0a040004021802a010c6b64017802a0ec400c8001002e0a0402540178762005400c83dd0002189c26b906511623e2400b82c90502298a00bc015076200641ee80010502296a005c01500922e2c00a902f000500265528ff31619000e00a8049179100060608021004e00040028b948003009c0108b95004e2e1401380d7004e00040ac8015167a0f7452d84c70c4e41940018c9d288200ba001c0271716131c00a862720ca000c5c3809d005e14c464c40038d86165c0594001800204ac001800d0256009c2638b9120de3b12000c027167a131c013803d002a189c38c88b9103e4ec443b800b0c1e181c64e800109360e6c32e8017001a037c63d8c9912920022005c027007a005438c802907f200bc26f859723ee023c0058575287900a6013803d002a1c644588eff005e00a40b583bd160900be45b80150d362e1c26a8037160900a600a871911623bfc45c8877103e189c668943915c211f4839871721e2473424d860d07361974133948e804f008401e84c70e1200a423f8645002a189c83282951172178c40f887713de126c9e28429004e001404b8c9d0ac251fc153940314d9009e3848029002a0a543139065117221dc9e28267103e27bc214847f0936178c01794bd17922d1436186a32806009c01f814f001a0002017c015052a189c83288b910ee4f14133881f13de10a423f849b019220a42f18645221e00bc2b08027054e2d0452a940302562d3ca248034805f037c13386450b5e327409586cf0bde21b4437880d1fb63f4407b84c1010e528c0348cfb017900a623f8645002a189c37e8ba5000a2cfc0178bdf1ada19ac61d88870eca00cc1428a9f00522972017cb3f002a189c2f18047117221dc01793c4808f408c38a8c3b0236012a017c26708fe0054313881f13de126c23280270b5e16c464e84330256) (ReplayFast.packedGroup 3 0x2dc35583ef00460e240588221262d0036361800b000600245da8001016e1c1c297800d0b5a228c6a082cf19b207a43fd8257003a1b845858fed020a220489183630821002e2bc800080130004a2a8003801600245a2800b297a002c5cd8017006a05f400d801518761b1c001800b00021bf426b9379205e22dc4588ed3004216045868fb51f020fe400f829d020242ac0c4802500da00ac197809f0a46430c2278b8c8043423c35d8b0c8037005c038800b2979005e00a800300162ea4a0b8b9a80070014001400b802a002c00280488017002c0048b3c8017005400486270c8a120c2c28039005a03740248153104a)) (q (ReplayFast.packedGroup 2 0x2efc00a8b990d363842004c00b0012000c5cc8b89006a000c00a93f1176a443c5d34009802a000c0058009199e2ed40288b888013000c0058aa3002a2e6434d895b12be1c1c0048001006a2ed45c4800f26f203bc02886c3117222c445d8ba7061e21dc77f87631ada178c006801700320a5c58540178c7a) (q (ReplayFast.packedGroup 1 0x543138bbf0c862c2c35d85b715ce1a7483e8f1b004a04043438fd3000d003600993e08017002400280110001002600085790012000c02080030012) (ReplayFast.packedGroup 0 0x1880010af200240058035001a05f400280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31328 : (runProg 6 (evenMask 217) (s31328,get4 s31328 0) p31328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 39] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h91 h96 h103 h106 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1571,(R Z5729 u103 103),Z1571,Z1571⟩,⟨(R u53 Z2722 53),(R Z7525 u40 40),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3808,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1023,Z5162,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6533,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),(R Z7726 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4202 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1172,(R (R Z5424 u91 91) u112 112),Z1172,Z1172⟩,⟨Z2198,(R Z6958 u64 64),Z2198,Z2198⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z4462 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,(R (R Z5596 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2401,(R Z7237 u64 64),Z2401,Z2401⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z890 u50 50),(R (R (R Z4986 u15 15) u32 32) u96 96),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u65 Z1698 65),(R Z5786 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2751 117),(R Z7587 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1070,(R (R Z5238 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1954,(R (R Z6672 u40 40) u64 64),Z1954,Z1954⟩,⟨(R u121 Z2973 121),(R Z7776 u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1211,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1211,Z1211⟩,⟨Z2235,(R Z7015 u64 64),Z2235,Z2235⟩,(R u110 Z3203 110)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4560 u106 106),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1435,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7301 u40 40),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R Z5028 u15 15),Z940,Z940⟩,⟨Z1770,(R (R Z5849 u112 112) u120 120),Z1770,Z1770⟩,⟨(R u53 Z2807 53),(R Z7642 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,Z3881,Z304,Z304⟩,⟨Z1114,(R Z5275 u106 106),Z1114,Z1114⟩,⟨(R Z2000 u40 40),(R Z6773 u40 40),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z3015 57),(R Z7826 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,(R (R Z4422 u32 32) u96 96),Z546,Z546⟩,⟨(R u121 Z1280 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z7071,Z2256,Z2256⟩,Z3258⟩,⟨⟨Z738,Z4611,Z738,Z738⟩,⟨Z1473,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1473,Z1473⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7398,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R (R Z5119 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6361,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2882 u40 40),Z7680,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4092 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1134,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R Z6862 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3090⟩,⟨⟨(R u68 Z586 68),(R (R Z4440 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1319,Z5556,Z1319,Z1319⟩,⟨Z2308,(R Z7160 u40 40),Z2308,Z2308⟩,Z3331⟩,⟨⟨Z754,(R Z4663 u112 112),Z754,Z754⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5660 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2665 u113 113),(R Z7467 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4957 u15 15) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,(R (R Z5736 u103 103) u112 112),Z1595,Z1595⟩,⟨(R u53 Z2727 53),(R Z7546 u40 40),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1036 53),Z5190,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),Z6549,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),(R Z7748 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1178,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1178,Z1178⟩,⟨Z2216,(R Z6970 u64 64),Z2216,Z2216⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z637,(R (R Z4467 u32 32) u96 96),Z637,Z637⟩,⟨Z1364,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1364,Z1364⟩,⟨Z2406,(R Z7251 u40 40),Z2406,Z2406⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z899 114),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1712,Z5794,Z1712,Z1712⟩,⟨(R u53 Z2756 53),(R Z7599 u40 40),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3862,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1087,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1087,Z1087⟩,⟨Z1963,Z6719,Z1963,Z1963⟩,⟨(R u121 Z2979 121),(R Z7785 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4352 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5469 u91 91) u106 106) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2239,(R Z7025 u40 40),Z2239,Z2239⟩,(R Z3232 u64 64)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4576 u106 106) u120 120),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7337 u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,(R (R Z5041 u15 15) u112 112),Z956,Z956⟩,⟨Z1789,Z5989,Z1789,Z1789⟩,⟨(R u53 Z2817 53),(R Z7651 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,Z3885,Z321,Z321⟩,⟨Z1119,(R Z5293 u112 112),Z1119,Z1119⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6792 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3036 121),(R (R Z7841 u40 40) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1291,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1291,Z1291⟩,⟨Z2266,(R Z7089 u40 40),Z2266,Z2266⟩,Z3263⟩,⟨⟨Z742,Z4620,Z742,Z742⟩,⟨Z1485,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1485,Z1485⟩,⟨Z2613,Z7416,Z2613,Z2613⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z990 4),(R (R Z5124 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z6425 u40 40),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7691 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4116 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1143,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1143,Z1143⟩,⟨(R Z2131 u106 106),(R Z6871 u40 40),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3095⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1328,(R (R Z5568 u112 112) u120 120),Z1328,Z1328⟩,⟨(R Z2320 u46 46),Z7186,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3352⟩,⟨⟨Z758,(R Z4696 u120 120),Z758,Z758⟩,⟨(R u78 Z1534 78),Z5701,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2673,(R Z7476 u40 40),Z2673,Z2673⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z859 u113 113),(R Z4971 u15 15),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5750 u103 103),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),Z7567,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3831,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z6568 u64 64),Z1924,Z1924⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7754 u40 40),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1183,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1183,Z1183⟩,⟨Z2221,(R Z6986 u40 40),Z2221,Z2221⟩,(R Z3180 u64 64)⟩,⟨⟨Z651,(R (R Z4526 u103 103) u112 112),Z651,Z651⟩,⟨Z1396,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1396,Z1396⟩,⟨Z2413,(R Z7259 u40 40),Z2413,Z2413⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u114 Z908 114),(R (R Z5011 u15 15) u103 103),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1735 u50 50),(R Z5801 u112 112),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u53 Z2763 53),Z7615,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3873,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1094,(R (R Z5258 u103 103) u106 106),Z1094,Z1094⟩,⟨(R u110 Z1967 110),Z6732,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z3001 57),Z7794,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z520,(R (R Z4370 u32 32) u96 96),Z520,Z520⟩,⟨(R u57 Z1239 57),(R Z5485 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z7036 u64 64),Z2243,Z2243⟩,Z3237⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4584 u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1447,(R (R Z5623 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3473⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3739,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z968 u91 91),(R (R Z5075 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1813 u103 103),Z6129,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2821 53),(R Z7666 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u103 103),Z3963,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1124,(R Z5303 u120 120),Z1124,Z1124⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6823 u40 40),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3072⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1302,(R Z5521 u103 103),Z1302,Z1302⟩,⟨Z2278,(R Z7117 u64 64),Z2278,Z2278⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z746,(R Z4636 u120 120),Z746,Z746⟩,⟨Z1497,(R (R Z5646 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2639,(R Z7433 u64 64),Z2639,Z2639⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3795,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),(R Z5134 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R Z6489 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2919 57),(R Z7699 u40 40),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4140 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1158,(R (R Z5350 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2158 u46 46),(R Z6900 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3099⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4453 u32 32) u96 96) u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1336,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1336,Z1336⟩,⟨(R u110 Z2326 110),Z7197,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3359⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4718 u120 120),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1544,(R (R (R Z5713 u103 103) u106 106) u120 120),Z1544,Z1544⟩,⟨(R u114 Z2694 114),(R Z7488 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z5772 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),Z7576,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z5228 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1947 u40 40),(R Z6653 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2950 57),Z7760,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4274 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1195,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1195,Z1195⟩,⟨Z2228,(R Z7000 u64 64),Z2228,Z2228⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u78 Z683 78),(R Z4548 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1409,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1409,Z1409⟩,⟨Z2440,(R Z7280 u40 40),Z2440,Z2440⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,(R Z5021 u15 15),Z922,Z922⟩,⟨(R u114 Z1744 114),(R Z5822 u112 112),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u117 Z2787 117),Z7625,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1105,(R (R Z5264 u103 103) u120 120),Z1105,Z1105⟩,⟨Z1990,(R Z6742 u40 40),Z1990,Z1990⟩,⟨(R u57 Z3011 57),(R (R Z7807 u40 40) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z541,Z4392,Z541,Z541⟩,⟨(R u121 Z1268 121),(R Z5508 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,(R Z7052 u64 64),Z2249,Z2249⟩,Z3246⟩,⟨⟨Z734,(R Z4596 u112 112),Z734,Z734⟩,⟨Z1461,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1461,Z1461⟩,⟨(R u114 Z2601 114),(R Z7385 u40 40),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R (R Z5115 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),Z6301,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2847 117),(R Z7675 u40 40),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1128,(R (R Z5323 u91 91) u120 120),Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R Z6842 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3084⟩,⟨⟨(R u68 Z577 68),(R (R Z4436 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1311,(R Z5540 u103 103),Z1311,Z1311⟩,⟨(R Z2292 u106 106),(R Z7131 u40 40),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3319⟩,⟨⟨Z750,Z4648,Z750,Z750⟩,⟨Z1505,(R (R Z5650 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2659,(R Z7452 u64 64),Z2659,Z2659⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R Z5146 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z6501,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2926 57),(R Z7718 u40 40),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R Z4176 u120 120),Z387,Z387⟩,⟨Z1164,Z5395,Z1164,Z1164⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,Z3103⟩,⟨⟨(R u78 Z626 78),(R (R Z4458 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1340,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1340,Z1340⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z7221 u40 40),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3376⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1553,(R Z5722 u103 103),Z1553,Z1553⟩,⟨(R u114 Z2706 114),Z7510,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z833,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z833,Z833⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5730 u103 103),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u53 Z2724 53),(R Z7530 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3809,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),Z5170,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6537,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2931 121),(R Z7735 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4204 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1174,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨Z2207,Z6961,Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z633 78),(R (R Z4464 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1353,(R (R Z5597 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2402,(R Z7242 u40 40),Z2402,Z2402⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z892,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z892,Z892⟩,⟨(R u65 Z1700 65),(R Z5788 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7588,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,(R (R Z5239 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u110 Z1955 110),Z6677,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7781 u64 64),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1229 u96 96),(R (R Z5461 u91 91) u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2236,(R Z7016 u40 40),Z2236,Z2236⟩,(R u110 Z3204 110)⟩,⟨⟨(R u78 Z689 78),(R Z4570 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1436,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1436,Z1436⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7306 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,(R (R Z5029 u15 15) u112 112),Z941,Z941⟩,⟨Z1782,(R Z5871 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2808 53),Z7643,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3882,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1116,(R Z5281 u120 120),Z1116,Z1116⟩,⟨(R Z2001 u40 40),(R Z6778 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z3026 121),(R Z7834 u40 40),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4423 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),(R (R Z5513 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2259,(R Z7076 u40 40),Z2259,Z2259⟩,Z3259⟩,⟨⟨Z739,Z4612,Z739,Z739⟩,⟨Z1474,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1474,Z1474⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7405 u40 40),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z6377 u40 40),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7681 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4104 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R Z6863 u40 40),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3091⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1322,(R Z5562 u120 120),Z1322,Z1322⟩,⟨(R Z2316 u46 46),(R Z7161 u40 40),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3337⟩,⟨⟨Z755,(R Z4666 u112 112),Z755,Z755⟩,⟨Z1531,(R (R Z5665 u106 106) u112 112),Z1531,Z1531⟩,⟨Z2666,(R Z7468 u40 40),Z2666,Z2666⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4959 u15 15) u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1599,(R (R Z5737 u103 103) u112 112),Z1599,Z1599⟩,⟨(R u53 Z2728 53),(R Z7554 u40 40),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3828,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1038 53),Z5192,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6557,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2938 121),Z7749,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4228 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1180,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1180,Z1180⟩,⟨Z2217,Z6972,Z2217,Z2217⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z638,(R (R Z4468 u32 32) u96 96),Z638,Z638⟩,⟨Z1365,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1365,Z1365⟩,⟨Z2407,Z7252,Z2407,Z2407⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z901,(R (R Z5004 u15 15) u103 103),Z901,Z901⟩,⟨Z1717,Z5795,Z1717,Z1717⟩,⟨(R u53 Z2757 53),Z7602,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3863,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1088,(R (R Z5244 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u110 Z1964 110),Z6721,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R Z7786 u40 40) u64 64),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4354 u91 91) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5471 u91 91) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2240,(R (R Z7026 u40 40) u64 64),Z2240,Z2240⟩,(R Z3233 u64 64)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4577 u106 106),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1444 u91 91),(R (R Z5620 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7342 u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z5053 u15 15) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,Z6061,Z1790,Z1790⟩,⟨(R u53 Z2818 53),(R Z7654 u40 40),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,⟨Z1120,(R (R Z5294 u112 112) u120 120),Z1120,Z1120⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6800 u40 40),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z3037 121),(R (R Z7842 u40 40) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1294,(R (R Z5518 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2267,(R Z7106 u64 64),Z2267,Z2267⟩,Z3291⟩,⟨⟨Z743,(R Z4622 u112 112),Z743,Z743⟩,⟨Z1487,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1487,Z1487⟩,⟨Z2623,(R Z7417 u40 40),Z2623,Z2623⟩,Z3517⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3791,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R (R Z5125 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z6453,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2916 57),Z7692,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4124,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1146,(R (R Z5347 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2140,(R Z6872 u40 40),Z2140,Z2140⟩,Z3096⟩,⟨⟨Z599,(R (R Z4449 u32 32) u96 96),Z599,Z599⟩,⟨Z1329,(R Z5571 u112 112),Z1329,Z1329⟩,⟨(R u110 Z2322 110),(R Z7187 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3353⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4700,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1535,(R Z5704 u120 120),Z1535,Z1535⟩,⟨Z2683,(R Z7477 u40 40),Z2683,Z2683⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4975 u15 15) u120 120),Z864,Z864⟩,⟨(R Z1603 u96 96),(R Z5752 u103 103),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2735 53),Z7568,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3833,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1058 117),(R Z5214 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R Z6577 u40 40),Z1931,Z1931⟩,⟨Z2946,(R Z7756 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z436,(R (R Z4261 u32 32) u96 96),Z436,Z436⟩,⟨Z1186,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1186,Z1186⟩,⟨Z2222,(R Z6991 u64 64),Z2222,Z2222⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z679 78),(R (R Z4538 u103 103) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1398,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1398,Z1398⟩,⟨Z2415,(R Z7264 u64 64),Z2415,Z2415⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R (R Z5012 u15 15) u106 106),Z911,Z911⟩,⟨(R Z1736 u50 50),(R Z5812 u120 120),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7617 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3874,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1098,(R Z5260 u103 103),Z1098,Z1098⟩,⟨(R u110 Z1968 110),Z6733,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z3002 57),(R Z7797 u40 40),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z526,(R (R Z4371 u32 32) u96 96),Z526,Z526⟩,⟨(R u57 Z1242 57),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z7038,Z2244,Z2244⟩,Z3243⟩,⟨⟨(R u78 Z699 78),(R Z4588 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1449,(R (R Z5624 u32 32) u96 96),Z1449,Z1449⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7377 u40 40),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3485⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3741,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z969 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1814 u103 103),Z6185,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2822 53),(R Z7667 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4056 u15 15),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1125,Z5305,Z1125,Z1125⟩,⟨Z2083,(R Z6828 u64 64),Z2083,Z2083⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1305,(R (R Z5535 u103 103) u112 112),Z1305,Z1305⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7122 u40 40),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z747,Z4640,Z747,Z747⟩,⟨Z1498,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1498,Z1498⟩,⟨Z2645,(R Z7438 u40 40),Z2645,Z2645⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3797,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z5136,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z6491 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2920 57),(R Z7704 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4160,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1160,(R (R Z5351 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2159 u46 46),Z6910,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3100⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4454 u32 32) u96 96) u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1337,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1337,Z1337⟩,⟨(R u110 Z2328 110),(R Z7201 u64 64),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3372⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4720 u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u78 Z1545 78),(R (R Z5714 u103 103) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u114 Z2695 114),(R Z7495 u40 40),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u50 50),(R (R (R Z4982 u15 15) u32 32) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1689 65),(R (R Z5773 u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),(R Z7577 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6661 u40 40),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2952 57),(R Z7762 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z464,(R Z4275 u106 106),Z464,Z464⟩,⟨Z1198,(R (R Z5455 u91 91) u103 103),Z1198,Z1198⟩,⟨Z2230,(R Z7003 u40 40),Z2230,Z2230⟩,Z3197⟩,⟨⟨(R u78 Z684 78),(R Z4553 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1415 u32 32),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2443,(R Z7281 u40 40),Z2443,Z2443⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z928,(R (R Z5022 u15 15) u112 112),Z928,Z928⟩,⟨(R u114 Z1750 114),Z5830,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u117 Z2788 117),(R Z7626 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1107,(R Z5266 u103 103),Z1107,Z1107⟩,⟨Z1995,(R Z6747 u64 64),Z1995,Z1995⟩,⟨(R u57 Z3012 57),(R Z7820 u40 40),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4396 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R (R Z5509 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z7062 u40 40),Z2253,Z2253⟩,Z3247⟩,⟨⟨Z735,Z4604,Z735,Z735⟩,⟨Z1469,(R (R Z5629 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u114 Z2602 114),(R Z7386 u40 40),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z6305,Z1818,Z1818⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7676 u40 40),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1129,(R (R Z5327 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R Z6847 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3085⟩,⟨⟨(R u68 Z580 68),(R (R Z4437 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1315,(R (R Z5544 u106 106) u112 112),Z1315,Z1315⟩,⟨(R Z2293 u112 112),Z7132,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3321⟩,⟨⟨Z751,(R Z4656 u112 112),Z751,Z751⟩,⟨Z1507,(R (R Z5651 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2660 u113 113),(R Z7455 u40 40),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R Z5148 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R Z6509 u40 40),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2927 57),(R Z7720 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4182,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1165,(R Z5414 u120 120),Z1165,Z1165⟩,⟨Z2193,(R Z6940 u40 40),Z2193,Z2193⟩,Z3104⟩,⟨⟨(R u78 Z627 78),(R (R Z4459 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1343,(R (R Z5593 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7226 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3380⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4911 u15 15) u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1564,(R Z5723 u103 103),Z1564,Z1564⟩,⟨(R u114 Z2707 114),(R Z7511 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4955 u15 15) u91 91) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1593,(R Z5731 u103 103),Z1593,Z1593⟩,⟨(R u53 Z2725 53),(R Z7533 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R u53 Z1032 53),(R Z5176 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z6541,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2933 121),(R Z7740 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4212 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1176,(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),Z1176,Z1176⟩,⟨Z2210,Z6964,Z2210,Z2210⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z4465 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1358,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1358,Z1358⟩,⟨Z2403,(R Z7247 u64 64),Z2403,Z2403⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R (R (R Z4988 u15 15) u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5789 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2753,(R Z7591 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨Z1078,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1078,Z1078⟩,⟨(R u110 Z1959 110),(R Z6685 u64 64),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2976 121),(R Z7782 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4330 u91 91) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5462 u91 91) u103 103),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2237,(R Z7021 u64 64),Z2237,Z2237⟩,Z3206⟩,⟨⟨(R u78 Z690 78),(R Z4572 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2461,(R Z7331 u64 64),Z2461,Z2461⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,(R Z5035 u15 15),Z942,Z942⟩,⟨Z1787,Z5872,Z1787,Z1787⟩,⟨(R u53 Z2809 53),(R Z7646 u40 40),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z309,Z3883,Z309,Z309⟩,⟨Z1117,Z5287,Z1117,Z1117⟩,⟨Z2003,Z6781,Z2003,Z2003⟩,⟨(R u121 Z3027 121),(R (R Z7836 u40 40) u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4424 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1288,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨Z2261,Z7077,Z2261,Z2261⟩,Z3260⟩,⟨⟨Z740,Z4614,Z740,Z740⟩,⟨Z1476,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1476,Z1476⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7409,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),(R (R Z5122 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z6405,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7686 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4106 u15 15) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1137,(R (R Z5343 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u121 Z2126 121),(R Z6868 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3092⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1325,Z5563,Z1325,Z1325⟩,⟨(R Z2318 u46 46),(R (R Z7162 u40 40) u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3341⟩,⟨⟨Z756,(R Z4668 u112 112),Z756,Z756⟩,⟨(R u78 Z1532 78),(R Z5669 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2671,Z7472,Z2671,Z2671⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4964 u15 15) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5746 u103 103),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7555 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3829,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1044,(R (R Z5195 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u117 Z1917 117),Z6561,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2940 121),Z7751,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1181,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1181,Z1181⟩,⟨Z2219,(R Z6976 u40 40),Z2219,Z2219⟩,Z3158⟩,⟨⟨Z640,(R Z4488 u112 112),Z640,Z640⟩,⟨Z1367,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1367,Z1367⟩,⟨Z2409,Z7254,Z2409,Z2409⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨(R u114 Z903 114),(R (R (R Z5005 u15 15) u103 103) u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1723,(R (R Z5798 u112 112) u120 120),Z1723,Z1723⟩,⟨(R u53 Z2761 53),(R Z7604 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨Z1090,(R (R Z5245 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u110 Z1965 110),(R Z6725 u40 40),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2999,Z7788,Z2999,Z2999⟩⟩,⟨⟨Z517,(R Z4364 u91 91),Z517,Z517⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5476 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2241,(R Z7030 u64 64),Z2241,Z2241⟩,(R Z3234 u64 64)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4579 u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7352 u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R (R Z5060 u32 32) u96 96),Z966,Z966⟩,⟨Z1799,(R Z6077 u40 40),Z1799,Z1799⟩,⟨(R u53 Z2819 53),(R Z7659 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z3915 u91 91),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1121,(R Z5296 u112 112),Z1121,Z1121⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6805 u64 64),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1299,(R (R Z5519 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2268,Z7111,Z2268,Z2268⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z744,(R Z4624 u112 112),Z744,Z744⟩,⟨Z1495,(R (R Z5644 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2634,Z7421,Z2634,Z2634⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3793,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z6469 u40 40),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),Z7695,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4136,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1151,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1151,Z1151⟩,⟨Z2151,(R (R Z6873 u40 40) u64 64),Z2151,Z2151⟩,Z3097⟩,⟨⟨Z618,(R (R Z4450 u32 32) u96 96),Z618,Z618⟩,⟨Z1330,(R Z5583 u120 120),Z1330,Z1330⟩,⟨(R u110 Z2323 110),Z7191,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3355⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4704,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),(R (R Z5708 u103 103) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2684,(R (R Z7478 u40 40) u64 64),Z2684,Z2684⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z865,(R (R (R Z4979 u15 15) u32 32) u96 96),Z865,Z865⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5757 u106 106) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7572 u40 40),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),(R (R Z5215 u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6597 u64 64),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2947 57),(R Z7757 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R (R Z4262 u32 32) u96 96),Z440,Z440⟩,⟨Z1189,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1189,Z1189⟩,⟨Z2224,Z6992,Z2224,Z2224⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z681 78),(R (R Z4540 u103 103) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1403,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1403,Z1403⟩,⟨Z2418,(R Z7272 u40 40),Z2418,Z2418⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R (R (R Z5014 u15 15) u106 106) u112 112),Z917,Z917⟩,⟨(R Z1738 u50 50),(R Z5813 u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7620 u40 40),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3875,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1100,(R (R Z5261 u103 103) u112 112),Z1100,Z1100⟩,⟨(R u110 Z1970 110),Z6734,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z3003 57),(R Z7805 u40 40),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z532,(R (R Z4372 u32 32) u96 96),Z532,Z532⟩,⟨(R u57 Z1248 57),(R (R Z5493 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z7042,Z2245,Z2245⟩,Z3244⟩,⟨⟨Z732,Z4590,Z732,Z732⟩,⟨Z1450,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1450,Z1450⟩,⟨(R u114 Z2598 114),(R Z7382 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3756,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z970,(R (R Z5102 u32 32) u96 96),Z970,Z970⟩,⟨Z1815,Z6193,Z1815,Z1815⟩,⟨(R u117 Z2843 117),(R Z7672 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,(R (R Z4064 u15 15) u91 91),Z334,Z334⟩,⟨Z1126,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R Z6833 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z4433 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1308,(R (R Z5538 u103 103) u120 120),Z1308,Z1308⟩,⟨(R (R Z2290 u106 106) u112 112),Z7123,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z748,Z4642,Z748,Z748⟩,⟨Z1499,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1499,Z1499⟩,⟨Z2648,(R Z7443 u64 64),Z2648,Z2648⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R (R Z5138 u103 103) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z6492 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2921 57),(R Z7712 u40 40),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4172,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1161,(R Z5359 u120 120),Z1161,Z1161⟩,⟨(R Z2161 u46 46),(R Z6916 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3101⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4456 u32 32) u96 96) u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1338,(R (R Z5589 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u110 Z2330 110),(R Z7209 u40 40),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3373⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4732,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1546 78),(R Z5717 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u114 Z2696 114),Z7499,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u50 50),(R (R (R Z4983 u15 15) u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1692 65),(R Z5780 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2744 117),(R Z7582 u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R (R Z6669 u40 40) u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7767 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4298 u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1203 u32 32),(R (R Z5456 u91 91) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,(R Z7008 u64 64),Z2233,Z2233⟩,(R u110 Z3198 110)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4554 u106 106),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1419 u32 32),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2446,(R (R Z7282 u40 40) u64 64),Z2446,Z2446⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R (R Z5025 u15 15) u120 120),Z935,Z935⟩,⟨(R Z1760 u106 106),Z5837,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2789 117),(R Z7637 u40 40),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1108,(R Z5268 u106 106),Z1108,Z1108⟩,⟨(R Z1998 u40 40),(R Z6758 u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z3013 57),(R Z7821 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4406 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z7067 u64 64),Z2254,Z2254⟩,Z3256⟩,⟨⟨Z736,(R Z4606 u120 120),Z736,Z736⟩,⟨Z1470,(R (R Z5630 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u114 Z2606 114),(R (R Z7387 u40 40) u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3761,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z6309,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7677 u40 40) u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1130,(R Z5336 u120 120),Z1130,Z1130⟩,⟨(R u57 Z2102 57),(R Z6850 u40 40),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3086⟩,⟨⟨(R u68 Z581 68),(R (R Z4438 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1316,(R Z5549 u106 106),Z1316,Z1316⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7136 u64 64),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3323⟩,⟨⟨Z752,(R (R Z4658 u112 112) u120 120),Z752,Z752⟩,⟨Z1509,(R (R Z5652 u32 32) u96 96),Z1509,Z1509⟩,⟨(R Z2661 u113 113),Z7461,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3805,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R Z5154 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6513,Z1871,Z1871⟩,⟨(R u57 Z2928 57),(R Z7721 u40 40),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1167,Z5417,Z1167,Z1167⟩,⟨Z2194,(R Z6945 u64 64),Z2194,Z2194⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z4460 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1346,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1346,Z1346⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z7232 u40 40),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3382⟩,⟨⟨Z811,(R (R (R Z4924 u15 15) u32 32) u96 96),Z811,Z811⟩,⟨Z1566,(R Z5724 u103 103),Z1566,Z1566⟩,⟨(R Z2717 u120 120),Z7513,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1594,Z1594⟩,⟨(R u53 Z2726 53),(R Z7545 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1033 53),(R Z5189 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),(R Z6545 u40 40),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2934 121),(R Z7747 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1177,Z1177⟩,⟨Z2212,(R Z6965 u40 40),Z2212,Z2212⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z635 78),(R (R Z4466 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1363,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1363,Z1363⟩,⟨Z2404,Z7250,Z2404,Z2404⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1706 u113 113),Z5793,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2755 53),(R Z7596 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨Z1079,(R (R Z5242 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u110 Z1961 110),Z6716,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7784 u40 40),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z493,(R Z4340 u91 91),Z493,Z493⟩,⟨(R Z1231 u120 120),(R (R (R Z5466 u91 91) u106 106) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2238,(R Z7024 u40 40),Z2238,Z2238⟩,Z3211⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4574 u106 106) u120 120),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7336,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,(R (R (R Z5038 u15 15) u112 112) u120 120),Z950,Z950⟩,⟨Z1788,Z5914,Z1788,Z1788⟩,⟨(R u53 Z2810 53),Z7649,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,Z3884,Z315,Z315⟩,⟨Z1118,Z5290,Z1118,Z1118⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6787 u40 40),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3028 121),(R Z7840 u40 40),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1289,(R (R Z5516 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2264,(R Z7081 u64 64),Z2264,Z2264⟩,Z3261⟩,⟨⟨Z741,Z4616,Z741,Z741⟩,⟨Z1479,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1479,Z1479⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7410 u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z6409,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7687 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4112 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1141,(R (R Z5344 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u121 Z2128 121),(R Z6869 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3094⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1326,Z5564,Z1326,Z1326⟩,⟨(R Z2319 u46 46),(R Z7182 u40 40),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3351⟩,⟨⟨Z757,(R Z4672 u112 112),Z757,Z757⟩,⟨Z1533,(R Z5676 u120 120),Z1533,Z1533⟩,⟨Z2672,(R Z7473 u64 64),Z2672,Z2672⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5749 u103 103) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R (R Z7556 u40 40) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),(R Z5197 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u103 103),(R Z6565 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2944 121),(R Z7753 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4240 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨Z2220,(R Z6981 u64 64),Z2220,Z2220⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z641,Z4504,Z641,Z641⟩,⟨Z1394,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1394,Z1394⟩,⟨Z2412,(R Z7256 u64 64),Z2412,Z2412⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u114 Z905 114),(R (R (R Z5008 u15 15) u103 103) u120 120),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1734,(R Z5800 u112 112),Z1734,Z1734⟩,⟨(R u53 Z2762 53),(R Z7612 u40 40),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1093,(R (R Z5246 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1966,(R Z6730 u64 64),Z1966,Z1966⟩,⟨(R u57 Z3000 57),(R Z7790 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4369 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1235,(R (R Z5477 u91 91) u120 120),Z1235,Z1235⟩,⟨Z2242,(R Z7035 u64 64),Z2242,Z2242⟩,(R Z3235 u64 64)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4580 u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1446 u96 96),(R (R Z5622 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3738,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R Z5063 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,(R Z6100 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2820 53),(R Z7661 u40 40),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z3935 u106 106),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1123,(R Z5297 u112 112),Z1123,Z1123⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6812 u40 40),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3052⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1300,(R (R Z5520 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2276,(R Z7112 u40 40),Z2276,Z2276⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z745,Z4632,Z745,Z745⟩,⟨Z1496,(R (R Z5645 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2635,(R Z7428 u40 40),Z2635,Z2635⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3794,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R Z5131 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z6471 u40 40),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),(R Z7696 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4138 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1157,(R (R Z5349 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2157 u46 46),(R Z6895 u40 40),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3098⟩,⟨⟨Z619,(R (R Z4452 u32 32) u96 96),Z619,Z619⟩,⟨Z1335,Z5586,Z1335,Z1335⟩,⟨(R u110 Z2325 110),(R Z7196 u40 40),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3357⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4714 u120 120),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R (R Z5712 u103 103) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2690 u50 50),(R Z7487 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z869,(R (R (R (R Z4980 u15 15) u32 32) u96 96) u103 103),Z869,Z869⟩,⟨Z1659,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1659,Z1659⟩,⟨(R u117 Z2737 117),Z7573,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6629 u40 40),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u57 Z2949 57),(R (R Z7758 u40 40) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4263 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1192,(R (R Z5447 u91 91) u112 112),Z1192,Z1192⟩,⟨Z2225,(R Z6995 u40 40),Z2225,Z2225⟩,(R Z3183 u46 46)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4544 u103 103),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1404,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1404,Z1404⟩,⟨Z2439,(R Z7278 u40 40),Z2439,Z2439⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z919,(R (R Z5018 u15 15) u106 106),Z919,Z919⟩,⟨(R u114 Z1741 114),(R (R Z5819 u112 112) u120 120),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7622 u40 40) u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3876,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1104,(R Z5263 u103 103),Z1104,Z1104⟩,⟨Z1973,Z6740,Z1973,Z1973⟩,⟨(R u57 Z3010 57),(R Z7806 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4388,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1250 57),(R Z5506 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2248,Z7048,Z2248,Z2248⟩,Z3245⟩,⟨⟨Z733,Z4592,Z733,Z733⟩,⟨Z1455,(R (R Z5627 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u114 Z2600 114),(R Z7383 u40 40),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3758,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z973 4),(R Z5105 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u103 103),Z6253,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2845 117),(R Z7673 u40 40),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1127,(R Z5322 u91 91),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z6838 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z574 68),(R (R Z4435 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1310,(R Z5539 u103 103),Z1310,Z1310⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7127 u64 64),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3317⟩,⟨⟨Z749,Z4644,Z749,Z749⟩,⟨Z1500,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1500,Z1500⟩,⟨Z2649,(R Z7447 u40 40),Z2649,Z2649⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3800,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z5145 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z6493,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2922 57),Z7715,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z384,(R Z4174 u120 120),Z384,Z384⟩,⟨Z1163,(R Z5379 u106 106),Z1163,Z1163⟩,⟨(R Z2162 u46 46),(R Z6931 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3102⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4457 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1339,(R (R Z5590 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2347,Z7220,Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u78 Z785 78),(R (R Z4906 u15 15) u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1548 u96 96),(R (R Z5718 u103 103) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2701,(R Z7506 u40 40),Z2701,Z2701⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z889 u50 50),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u65 Z1694 65),(R (R Z5785 u106 106) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2745 117),Z7586,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6671 u40 40) u64 64),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2956 57),(R Z7768 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4303,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1209,(R (R Z5459 u91 91) u103 103),Z1209,Z1209⟩,⟨Z2234,(R Z7010 u40 40),Z2234,Z2234⟩,(R u110 Z3200 110)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4556 u106 106),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2448 u103 103) u112 112),Z7295,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R Z5026 u15 15),Z938,Z938⟩,⟨Z1765,(R (R Z5848 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2806,Z7641,Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),Z3880,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1113,(R Z5272 u106 106),Z1113,Z1113⟩,⟨(R Z1999 u40 40),(R Z6763 u64 64),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u57 Z3014 57),(R (R Z7822 u40 40) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4421 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z7070,Z2255,Z2255⟩,Z3257⟩,⟨⟨Z737,(R Z4608 u120 120),Z737,Z737⟩,⟨Z1472,(R (R Z5631 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7396 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3762,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R (R Z5118 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z6348 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2881 u64 64),Z7679,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4088 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1132,(R (R Z5340 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u121 Z2121 121),(R Z6857 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3088⟩,⟨⟨(R u68 Z583 68),(R (R Z4439 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1317,(R Z5555 u120 120),Z1317,Z1317⟩,⟨Z2295,(R Z7152 u40 40),Z2295,Z2295⟩,Z3327⟩,⟨⟨Z753,(R (R Z4660 u112 112) u120 120),Z753,Z753⟩,⟨Z1518,(R (R Z5659 u103 103) u120 120),Z1518,Z1518⟩,⟨(R Z2663 u113 113),Z7466,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1018,(R Z5155 u106 106),Z1018,Z1018⟩,⟨(R u53 Z1874 53),(R Z6529 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2929 57),(R (R Z7722 u40 40) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4201 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1169,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1169,Z1169⟩,⟨Z2196,(R Z6953 u40 40),Z2196,Z2196⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z629 78),(R (R Z4461 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1347,(R (R Z5595 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z7235,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3384⟩,⟨⟨(R u1 Z814 1),(R Z4928 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R (R Z5725 u103 103) u112 112),Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R Z7516 u40 40),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31328 ok31328)
