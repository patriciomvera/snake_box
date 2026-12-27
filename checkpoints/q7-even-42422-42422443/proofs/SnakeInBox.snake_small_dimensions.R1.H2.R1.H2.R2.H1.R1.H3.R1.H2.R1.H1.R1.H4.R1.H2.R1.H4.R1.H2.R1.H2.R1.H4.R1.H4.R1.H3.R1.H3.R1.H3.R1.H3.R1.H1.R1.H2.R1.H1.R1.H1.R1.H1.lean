import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27958 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9060122652) (lf 7969840201240773361690) (lf 548869)) (node (lf 26941189316623) (lf 981897974504865820) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 9371864823832450269238) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1022420481854636088) (lf 2007219) (lf 2007219))) (node (node (lf 11476770955) (lf 119855693643820) (lf 990883183661285414) (lf 11476770955)) (node (lf 9076653868811560468630) (lf 12482723892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1144026463994871884) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521802424) (lf 5903597691702104670220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777027746147745798) (lf 102263507877946) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819341489) (lf 126458199326806) (lf 12819341489) (lf 12819341489)) (node (lf 53332690051153) (lf 1022408384273760268) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162407) (lf 999880490666934286) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 136347764326405) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 1008901980485484590) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 855775198598119462) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 139647037456412) (lf 828750297735561248) (lf 1335443)) (node (lf 8781505959783715651726) (lf 1117010363385823260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038389123694614) (lf 1035927976699265078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 1022424880169648188) (lf 8121131061) (lf 8121131061))) (node (node (lf 918813498284261508) (lf 1008901982968873006) (lf 8117414170323392626744) (lf 918813498284261508)) (node (lf 1531963) (lf 119858981978166) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 1144031961552699476) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457101795695841518534718) (lf 990873291277959180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972959257) (lf 1117005966212005966) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 16643981412) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 1022407284896333838) (lf 6510288929) (lf 6510288929)) (node (lf 3424565) (lf 7010609502809062080526) (lf 3424565) (lf 3424565))) (node (node (lf 88858040197222780681601030) (lf 819228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 918829989817319470) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 1022407286104293408) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424615) (lf 990895282047385660) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1171591) (lf 688133) (lf 8191345248612301635616) (lf 1171591)) (node (lf 12550856883) (lf 1144050653250650140) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 1144016568389894202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 1044959920737026108) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957263) (lf 8926298164) (lf 8191246184813662093372) (lf 5435957263)) (node (lf 9224218816401005428890) (lf 12483264570) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15034196186) (lf 1008923970986836054) (lf 15034196186) (lf 15034196186)) (node (lf 3416479) (lf 8117288045344570212364) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 8926494804) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687948871) (lf 102258474123308) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 124805308383264) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 720660612706992154) (lf 3522875) (lf 3522875))) (node (node (lf 7046832169) (lf 112155286732828) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097464460) (lf 981886979388424244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2089199) (lf 1022418281489170468) (lf 2089199) (lf 2089199)) (node (lf 3506547) (lf 7969687076654419230742) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253509) (lf 16644104312) (lf 8117360117232259432486) (lf 1253509)) (node (lf 30239992635415) (lf 17046683692) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 1008918473160163404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131113) (lf 1022438074980466758) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659219) (lf 1035927978779656246) (lf 8117459212916736180292) (lf 10134659219)) (node (lf 69823216705591) (lf 13825245262) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 9371981940512506298464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 846753701128798220) (lf 3260687) (lf 3260687))) (node (node (lf 51131384569869) (lf 123154362826848) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286983) (lf 123151745450028) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 124809334915164) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178833) (lf 855771900063236128) (lf 3178833) (lf 3178833))) (node (node (lf 11745452195) (lf 1116992771199516700) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092016033906830) (lf 8322318388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15839592624) (lf 1022421580158320678) (lf 15839592624) (lf 15839592624)) (node (lf 3359103) (lf 8117414151631694954518) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637373957) (lf 8117450182627737239578) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 1144027563506122780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1008906378532257846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 1022424879901212728) (lf 2023603) (lf 2023603))) (node (node (lf 13624270987) (lf 126452763508780) (lf 846773492338098224) (lf 13624270987)) (node (lf 66524279136309) (lf 14362001460) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 963883578277150798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 693635715870965772) (lf 2056315) (lf 2056315))) (node (node (lf 118209782161559) (lf 927853682350473292) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243169) (lf 123159932829786) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 1022420478901846028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 8117261024846317568014) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 139647037456508) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 8264961095818015064110) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1022439171270885398) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 972874286468104240) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 11678048302) (lf 846764696245076000) (lf 1089541)) (node (lf 1369121227842846736) (lf 1117012562409111580) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 135804653084887) (lf 9371981917422762115126) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 103360737443900) (lf 7852564565) (lf 7852564565))) (node (node (lf 9961448974183116652550) (lf 95666572329006) (lf 8560145035292481929272) (lf 9961448974183116652550)) (node (lf 94905178124558541550600218) (lf 136351656640566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 1035951066443415636) (lf 68725987057749) (lf 68725987057749)) (node (lf 1148555360443678942) (lf 8117243009348296425484) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393367) (lf 117653516222469) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 15436054630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1130504671069667342) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 8117423154432903200782) (lf 3424567) (lf 3424567))) (node (node (lf 8486285992611741450374) (lf 17046683676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947140) (lf 9371927869829187059758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 1022420480244023328) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 972881983049498686) (lf 3359083) (lf 3359083)))) (node (node (node (lf 139269) (lf 14362386518) (lf 7010510435711887654948) (lf 139269)) (node (lf 12550824083) (lf 12214255660) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1008908577824047162) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 990896378270679102) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 8926494772) (lf 1044938474622943292) (lf 3288604689)) (node (lf 33539064504349) (lf 117661435084876) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1117010363654537302) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 6936723446222775697420) (lf 3383707) (lf 3383707))) (node (node (lf 119859250946194) (lf 117656670470230) (lf 119859250946194) (lf 119859250946194)) (node (lf 127007486189767) (lf 136347495333932) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280612) (lf 124806382125104) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 828747003764080666) (lf 3178821) (lf 3178821))) (node (node (lf 12416524455) (lf 123151745187868) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 1008918473160097844) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 1022424878559035428) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 6936723451720333836310) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 1106044) (lf 828753596270444582) (lf 1384593)) (node (lf 101717107957911) (lf 112161863598126) (lf 101717107957911) (lf 101717107957911)) (node (lf 9150593986187843141784) (lf 112158508220492) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8120901689) (lf 124809334456400) (lf 8120901689) (lf 8120901689))) (node (node (lf 10403111059) (lf 100064618840118) (lf 990900775847329862) (lf 10403111059)) (node (lf 12819325111) (lf 139651802185806) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862863) (lf 1144050653250650212) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 8117423153333391573004) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020239958028) (lf 126452763508836) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7047028805) (lf 1144034160575987756) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 1022405086409916438) (lf 15638257833) (lf 15638257833)) (node (lf 3342673) (lf 972865490375082016) (lf 3342673) (lf 3342673))) (node (node (lf 12550758539) (lf 102260219002908) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632502259728) (lf 136347764326452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 1130512369261789222) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 990874387568263190) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 123154362794012) (lf 8117540254620284813338) (lf 1597573)) (node (lf 105015240155279) (lf 126450682986524) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262711230532) (lf 9371909859828724056118) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1859795) (lf 1022435875017654328) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 139646903238700) (lf 8560136023695180660784) (lf 1155085)) (node (lf 12416639145) (lf 16643981364) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 981897976786665550) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 792714907673296908) (lf 1007675) (lf 1007675))) (node (node (lf 7896026202252887867526) (lf 981896877879017548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416589985) (lf 14630748250) (lf 12416589985) (lf 12416589985)) (node (lf 53332555800657) (lf 1022425976460066828) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440943) (lf 6936723447322287325198) (lf 3440943) (lf 3440943))) (node (node (lf 92370051022980) (lf 12214255644) (lf 92370051022980) (lf 92370051022980)) (node (lf 14698537163) (lf 8043618181331607306286) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 1022418280818081818) (lf 2056431) (lf 2056431)) (node (lf 3375461) (lf 882806691967041592) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155205) (lf 12214919222) (lf 855771895499833376) (lf 1155205)) (node (lf 1450159) (lf 123153624596508) (lf 1450159) (lf 1450159)) (node (lf 122609976631447) (lf 9150503897146556252218) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 1022435875286089788) (lf 2023543) (lf 2023543))) (node (node (lf 927820697673220230) (lf 102263507337268) (lf 7305766440476973973564) (lf 927820697673220230)) (node (lf 105016045559963) (lf 113262180548666) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057693) (lf 139646433263700) (lf 68725987057693) (lf 68725987057693)) (node (lf 9408965512754617893054) (lf 7969687071156861091852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877013) (lf 123154228576340) (lf 14563877013) (lf 14563877013)) (node (lf 97926090784102505085681668) (lf 17046683772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095008) (lf 1022424877082640398) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277113) (lf 8191345238716696985614) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 95661001654300) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 95665833934894) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 124805307826208) (lf 1941709) (lf 1941709)) (node (lf 3506539) (lf 990900779605524550) (lf 3506539) (lf 3506539)))) (node (node (node (lf 598033) (lf 15033475168) (lf 7969822192339821985828) (lf 598033)) (node (lf 11363716799950966136882) (lf 688172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103972048137830297449857048) (lf 102262903701562) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114783959) (lf 1022425980218163268) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715087) (lf 927841587856785462) (lf 8191345264005464424508) (lf 10805715087)) (node (lf 68723570860061) (lf 126457528238156) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001999) (lf 9371954915616207143002) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 792710505600253964) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477275) (lf 117656804884566) (lf 33537319477275) (lf 33537319477275)) (node (lf 7896134315035445444742) (lf 100063880069164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 138001326964796) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 972862191840198682) (lf 3162439) (lf 3162439))) (node (node (lf 15637749925) (lf 8321925148) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 139646433132596) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 1022435873675477028) (lf 16040714415) (lf 16040714415)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646761) (lf 8925904940) (lf 7231970444888118886438) (lf 1646761)) (node (lf 105015642841255) (lf 119858445107246) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 963882478765523020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 990910671921840216) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 927843786880041018) (lf 999920069864292432) (lf 14161240211)) (node (lf 17114325175) (lf 819284) (lf 17114325175) (lf 17114325175)) (node (lf 140202699579599) (lf 1144050653250683000) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277083) (lf 999876089399083020) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455658008) (lf 9060712548) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13490512069) (lf 139646433263660) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129196200) (lf 1022418280549646358) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408215) (lf 747687708029403172) (lf 3408215) (lf 3408215))) (node (node (lf 26941055082509) (lf 981896874993221660) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 837769592960401462) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 1022438072832983078) (lf 811091) (lf 811091)) (node (lf 1089543) (lf 7969714100451206758426) (lf 1089543) (lf 1089543))))) (node (node (node (node (lf 1597575) (lf 136348368306204) (lf 6936768493214165762080) (lf 1597575)) (node (lf 105015105872015) (lf 981902372551442460) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775720983) (lf 1008906378800791606) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 855787289937690684) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 837765197262700590) (lf 8117450194722365145136) (lf 81000833945388945089052676)) (node (lf 136901614297241) (lf 112162400469046) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555816989) (lf 9372062995410194464846) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389369917) (lf 882786900220870668) (lf 8389369917) (lf 8389369917))) (node (node (lf 2214797335) (lf 1035940073407561804) (lf 2214797335) (lf 2214797335)) (node (lf 104465954111648) (lf 136354475212896) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555735073) (lf 1022439170599796748) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244337) (lf 6936768483318561112078) (lf 3244337) (lf 3244337))) (node (node (lf 11275640964) (lf 688156) (lf 11275640964) (lf 11275640964)) (node (lf 1679437) (lf 837765196524503086) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 124804905173018) (lf 1859755) (lf 1859755)) (node (lf 3506533) (lf 855787293226025020) (lf 3506533) (lf 3506533)))) (node (node (node (lf 122887) (lf 13691297868) (lf 990879885126402080) (lf 122887)) (node (lf 1466419) (lf 139646433263644) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 927843784531230778) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 999902478013808700) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 8926167092) (lf 8560145037491505184828) (lf 1187857)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 139646433460308) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389599329) (lf 6789122472035066576908) (lf 8389599329) (lf 8389599329))) (node (node (lf 7969822190145161576596) (lf 9060515924) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 109964384813188) (lf 95663149137964) (lf 109964384813188) (lf 109964384813188)) (node (lf 843875) (lf 1022438071222370318) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 828744804740825110) (lf 3391803) (lf 3391803))) (node (node (lf 3288670245) (lf 963865983540641820) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 1008906378532012084) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 1130525562998865952) (lf 8523735119) (lf 8523735119)) (node (lf 3359091) (lf 122055723565136) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253511) (lf 1106020) (lf 8117423166527531106340) (lf 1253511)) (node (lf 1499191) (lf 819244) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 8265069198701746569292) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 1022439174357893188) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879587985) (lf 981884783385329718) (lf 990896377800818750) (lf 11879587985)) (node (lf 68723570745373) (lf 13825114190) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451415) (lf 1035951066443448416) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 8117396131735627300876) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569883) (lf 1117012563281772634) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486466157489704943750) (lf 1116994970222805036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 138001998053446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375437) (lf 747685509006147616) (lf 3375437) (lf 3375437))) (node (node (lf 1400875) (lf 100061195714588) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 123152013983796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 130857723297968) (lf 1022418281623388198) (lf 130857723297968) (lf 130857723297968)) (node (lf 3441021) (lf 8117396137233185439766) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1812045835) (lf 102263641554988) (lf 8191201136722760400934) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 136351119769646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350227) (lf 9371927886321861476428) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905641107641) (lf 1022439175968505948) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10000416900) (lf 102263507681338) (lf 10000416900) (lf 10000416900)) (node (lf 140200551866543) (lf 17046683732) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479630) (lf 1022399588180606988) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211553) (lf 738671712278970382) (lf 3211553) (lf 3211553))) (node (node (lf 15100813465) (lf 126452763689062) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 1144050653250650156) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 1130506870629826582) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 882795696850763812) (lf 3178841) (lf 3178841))) (node (node (lf 90673421238059478307651596) (lf 1117004865827602460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 8265060179407863906358) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 1130506872374657072) (lf 2023669) (lf 2023669)) (node (lf 1089564) (lf 7969741122048971030554) (lf 1089564) (lf 1089564)))))) (node (node (node (node (node (lf 155659) (lf 112159112134684) (lf 8117414153830718210074) (lf 155659)) (node (lf 34637904994319) (lf 113256409186332) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380672499858) (lf 8043708257722201391158) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 1130506872911527992) (lf 2056439) (lf 2056439))) (node (node (lf 13624254603) (lf 123154228576300) (lf 6936804530807277813808) (lf 13624254603)) (node (lf 1515577) (lf 13690830900) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 1144027563506171982) (lf 122610245066907) (lf 122610245066907)) (node (lf 9187586568371679461560) (lf 6493893502061884063756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84023517546404981246148614) (lf 102263642095674) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819341473) (lf 136353804124246) (lf 12819341473) (lf 12819341473)) (node (lf 6510338141) (lf 1022413881831981068) (lf 6510338141) (lf 6510338141)) (node (lf 3227943) (lf 6124994650483552600078) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 136348368339064) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 1144009971319865390) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 124804636737558) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391835) (lf 882796796362391590) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 1089580) (lf 7969822190140798730272) (lf 1597587)) (node (lf 8781505959783715618958) (lf 117656066375708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 1116992771199893558) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 891816086956720188) (lf 8389566565) (lf 8389566565))) (node (node (lf 112159649513604) (lf 95666437914670) (lf 8560136028093227171896) (lf 112159649513604)) (node (lf 33539064487963) (lf 123157516910646) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398229021) (lf 1008926169741606996) (lf 51133398229021) (lf 51133398229021)) (node (lf 140204310388959) (lf 999880490532716556) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5973155865) (lf 113258624155726) (lf 5973155865) (lf 5973155865)) (node (lf 14161584323) (lf 1015908) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 1022408384407977998) (lf 6510223393) (lf 6510223393)) (node (lf 3473717) (lf 846754800640425998) (lf 3473717) (lf 3473717))) (node (node (lf 127005875298467) (lf 15435874332) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 963865983540953134) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1022408385615937568) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 999902481302143036) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 1089620) (lf 8560280130087163756576) (lf 1237127)) (node (lf 12282388643) (lf 139646433460252) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 8265105217603160948794) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1022424880303865918) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 9060515892) (lf 972880879511273532) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 8486511197877514797142) (lf 123160135155916) (lf 123160135155916)) (node (lf 3449251) (lf 8191075021639542636556) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868939) (lf 9060712532) (lf 120409073868939) (lf 120409073868939)) (node (lf 98530627489893313900199942) (lf 112155286732844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 137999447916576) (lf 1859747) (lf 1859747)) (node (lf 3309887) (lf 738675011216506906) (lf 3309887) (lf 3309887))) (node (node (lf 7046897705) (lf 113254932578332) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 1008908577555300404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 846766896543399972) (lf 1958095) (lf 1958095)) (node (lf 3539315) (lf 7969714098252183502870) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384581) (lf 1015813) (lf 8191147093527231856678) (lf 1384581)) (node (lf 34638307581975) (lf 11677368366) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 112156897607756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131097) (lf 1022439174492110918) (lf 8121131097) (lf 8121131097))) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 999906875724660804) (lf 10403094675)) (node (lf 69823216705583) (lf 126457662455886) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 1144037459111149664) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 7969840193544191967244) (lf 3162391) (lf 3162391))) (node (node (lf 10478164998020239958042) (lf 1117015861816655968) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7047028807) (lf 1008923970718318636) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 124809469132894) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211601) (lf 882793497827508256) (lf 3211601) (lf 3211601))) (node (node (lf 12550791339) (lf 100063880069148) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 139646433263668) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 1130507971215212582) (lf 958563) (lf 958563)) (node (lf 3383707) (lf 8191201127926667378710) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 9060384796) (lf 8117459189826991996954) (lf 1138821)) (node (lf 97318524510351) (lf 119852807913500) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544200349672429731908) (lf 1144014369366638646) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056419) (lf 1130512370469748792) (lf 2056419) (lf 2056419))) (node (node (lf 11476885643) (lf 126452897726508) (lf 7969840213335401267248) (lf 11476885643)) (node (lf 66524279119913) (lf 14630469684) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 9371909873022863589454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 720657313635237900) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 112159112200268) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685090993) (lf 14630551642) (lf 12685090993) (lf 12685090993)) (node (lf 6510338129) (lf 1022421578413490188) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 6493974567954688507918) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 360476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 9150404811357684154414) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 1022405086678351898) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 990888684977618992) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106501) (lf 1089588) (lf 7969840204539308245024) (lf 106501)) (node (lf 1369121227708629008) (lf 119855089664028) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110881943) (lf 1116992771468492854) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 124807186874428) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593089371192508422) (lf 1144009971790233646) (lf 972878680488017976) (lf 9961593089371192508422)) (node (lf 94905178115550791936065562) (lf 12214829110) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767837) (lf 123153624596564) (lf 53332555767837) (lf 53332555767837)) (node (lf 1148555360443678910) (lf 5903651734897633214476) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14563877015) (lf 119852807913477) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 139653412798566) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 846754801915494414) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473719) (lf 8191210130727875624974) (lf 3473719) (lf 3473719))) (node (node (lf 8486322021408760414342) (lf 112155286667292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344237589254090412032012) (lf 1008901980754280494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 1022421579755667488) (lf 8389501005) (lf 8389501005)) (node (lf 3391851) (lf 990896381559013438) (lf 3391851) (lf 3391851)))) (node (node (node (lf 204805) (lf 14362402902) (lf 7969741127546529169444) (lf 204805)) (node (lf 837769598262853778) (lf 12482723884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769429) (lf 8486511182484352008250) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 1130524465500487742) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 139646903238708) (lf 8117540273311982485564) (lf 5436088337)) (node (lf 68723570860085) (lf 119860458373196) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 1144031961553010774) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 7969741114352389636108) (lf 3178761) (lf 3178761))) (node (node (lf 119859250946186) (lf 117656804687958) (lf 119859250946186) (lf 119859250946186)) (node (lf 127008023060679) (lf 139646432870444) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 124806918996024) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260741) (lf 846761402273595418) (lf 3260741) (lf 3260741))) (node (node (lf 15637749927) (lf 6711312412) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 123151745450036) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1130511269615927332) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 7231871356900223533078) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646737) (lf 17046741118) (lf 8117396146029278461990) (lf 1646737)) (node (lf 105015777091735) (lf 113261375242286) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454455960) (lf 1144026463994544204) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66527500640313) (lf 124809468690512) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 1144014369836744758) (lf 8191345269503022563398) (lf 12013723795)) (node (lf 12819325103) (lf 14362001492) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099727) (lf 139646433460324) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 8191237151226128269324) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 126452897726564) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 123153624596524) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 1022407285433204758) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 990879888884596768) (lf 3375445) (lf 3375445))) (node (node (lf 837765199679471754) (lf 963872580610506780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644407632368042000) (lf 1144050653250650164) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974931) (lf 124805710479398) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 6789122479731647971354) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 8926298140) (lf 8191345245313766752282) (lf 1138823)) (node (lf 131403519221903) (lf 136347495596060) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 8265123229802647207990) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1022438074040942648) (lf 1859763) (lf 1859763))) (node (node (lf 42333143932939) (lf 95666437521454) (lf 8117423173124600873008) (lf 42333143932939)) (node (lf 12416639129) (lf 1015860) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817045) (lf 9371927887421373104206) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 828743704692326412) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198214) (lf 1008918475643289676) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 104466222612656) (lf 139652607492186) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510321753) (lf 124803965648908) (lf 6510321753) (lf 6510321753)) (node (lf 3457327) (lf 7010510423617259749390) (lf 3457327) (lf 3457327))) (node (node (lf 92370051022980) (lf 12482723868) (lf 92370051022980) (lf 92370051022980)) (node (lf 13893197963) (lf 8264979110216524578862) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 846761398985261082) (lf 1958091) (lf 1958091)) (node (lf 3391845) (lf 972878684514615352) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1220741) (lf 12483338298) (lf 7969849211738563002400) (lf 1220741)) (node (lf 11879702673) (lf 1144037459110920220) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 918836586887086138) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 1130522266342981692) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842263877932630150) (lf 102263641554996) (lf 855787288662622268) (lf 7600842263877932630150)) (node (lf 103916399648923) (lf 12482936890) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 1144040757645852756) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523849849) (lf 8117261023746805940236) (lf 8523849849) (lf 8523849849))) (node (node (lf 12416458905) (lf 123151745449991) (lf 12416458905) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 819750793317302316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062240) (lf 1022425976594284558) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309881) (lf 720658413683736598) (lf 3309881) (lf 3309881))) (node (node (lf 2751782949) (lf 819750793317302300) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 1116988373421981742) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1022435873407041568) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 999907978860281926) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760605869320014184452) (lf 15033491552) (lf 7010609514903689986084) (lf 79791760605869320014184452)) (node (lf 11363716797751741530148) (lf 14362001452) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622509769) (lf 1144016568390025274) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783927) (lf 124807723745348) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456911) (lf 100064484294710) (lf 8117450202418946539582) (lf 11879456911)) (node (lf 33538661785629) (lf 136353133035596) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 9371981937213971415130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 8117360102938608271372) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521691) (lf 1144031962157006934) (lf 51129505521691) (lf 51129505521691)) (node (lf 8486430125394151096454) (lf 1144014369366392876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 124807321649214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 990876590349713434) (lf 3227975) (lf 3227975))) (node (node (lf 12416589993) (lf 139646432870428) (lf 12416589993) (lf 12416589993)) (node (lf 122609439694991) (lf 117656066375732) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040927409) (lf 1022438072698765348) (lf 16040927409) (lf 16040927409)) (node (lf 3375485) (lf 6936768487716607623190) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7379454317793767374980) (lf 9060122668) (lf 846767994779959334) (lf 7379454317793767374980)) (node (lf 105015642841239) (lf 123156980039726) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 8265123241897275113548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775325369) (lf 1022438076188426328) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 102263507550266) (lf 8191345279398627213400) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 15435874388) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 124807858315334) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3391773) (lf 8117540246923703418892) (lf 3391773) (lf 3391773))) (node (node (lf 1297089471455658000) (lf 139646903238756) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14564270279) (lf 126452159529004) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1130504671606538262) (lf 893027) (lf 893027)) (node (lf 3424599) (lf 828752501322219556) (lf 3424599) (lf 3424599))) (node (node (lf 33538393350157) (lf 1008918473160097820) (lf 33538393350157) (lf 33538393350157)) (node (lf 5704933443) (lf 9150422830154240180278) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 1022418282294476848) (lf 811059) (lf 811059)) (node (lf 8925839367) (lf 8117288053041151606810) (lf 8925839367) (lf 8925839367))))) (node (node (node (node (lf 1204363) (lf 8926494748) (lf 792721500716531744) (lf 1204363)) (node (lf 7010555477762724118670) (lf 1008923970718318620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 8486511180285328752694) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 1022421581634715708) (lf 8389599349) (lf 8389599349))) (node (node (lf 81000834017446539126980612) (lf 918829990421299246) (lf 990888681219424304) (lf 81000834017446539126980612)) (node (lf 16711622825) (lf 113261912113206) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294605) (lf 1144027563506499662) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852565098911132447113276) (lf 891794099475628044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410071) (lf 1117004866700378188) (lf 3825410071) (lf 3825410071)) (node (lf 103366442483872) (lf 15033401440) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510321697) (lf 1044959917515800588) (lf 6510321697) (lf 6510321697)) (node (lf 3260721) (lf 8117360104038119899150) (lf 3260721) (lf 3260721))) (node (node (lf 1368103) (lf 14362001436) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 9371783754641110941742) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056395) (lf 1022438072027676698) (lf 2056395) (lf 2056395)) (node (lf 3539301) (lf 882808890990297148) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 13691314252) (lf 999887084515360800) (lf 188423)) (node (lf 3691421747) (lf 126452159528988) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 927843786141843514) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 1022439173821022268) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140973581) (lf 119852807651333) (lf 882808886426894396) (lf 1140973581)) (node (lf 9224227824150620029098) (lf 12483067962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977997) (lf 8265123247394833252438) (lf 123709890977997) (lf 123709890977997)) (node (lf 1729451534465302624) (lf 6936696424625011425292) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 1269787) (lf 126452763508820) (lf 1269787) (lf 1269787)) (node (lf 112163408068740) (lf 1008901980485435436) (lf 112163408068740) (lf 112163408068740)) (node (lf 811075) (lf 1022439170734014478) (lf 811075) (lf 811075)) (node (lf 3440955) (lf 846759203250339862) (lf 3440955) (lf 3440955))) (node (node (lf 3825541157) (lf 1144009971319816220) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472097464516) (lf 100063880069172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735087) (lf 1044959918857977888) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 990910675210174552) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384583) (lf 15436128358) (lf 8117450188125295378468) (lf 1384583)) (node (lf 34638441930791) (lf 15435874348) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 927853680135880780) (lf 136903762043033) (lf 136903762043033)) (node (lf 9372063017957162926262) (lf 1044959921273897028) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 792721505079378060) (lf 1008906378532012037) (lf 8117540274411494113342) (lf 792721505079378060)) (node (lf 1548474) (lf 117661569302606) (lf 1548474) (lf 1548474)) (node (lf 69825364451407) (lf 123153624629344) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 7010609501709550452748) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477261) (lf 119855693922394) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 102262903357484) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 15234924624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440973) (lf 792721505279934496) (lf 3440973) (lf 3440973))) (node (node (lf 3154485291) (lf 963870381587218460) (lf 3154485291) (lf 3154485291)) (node (lf 1071970524325265550) (lf 123153624596532) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 130857723297968) (lf 846767996055027750) (lf 130857723297968) (lf 130857723297968)) (node (lf 3473789) (lf 7010609507207108591638) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1812062219) (lf 112159112134700) (lf 855775194034716710) (lf 1812062219)) (node (lf 9076653869361651925142) (lf 11677958190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 1008918475039309900) (lf 122610379350219) (lf 122610379350219)) (node (lf 136904835801273) (lf 1130525567025397852) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10201768068) (lf 102263641899066) (lf 10201768068) (lf 10201768068)) (node (lf 140200551833775) (lf 119861129461846) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621446862) (lf 1022401787203895308) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244321) (lf 846758103336058894) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 126452897906790) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 139646433460268) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 1022421579084578838) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 990882087907852324) (lf 3227993) (lf 3227993))) (node (node (lf 90673421238057828838834188) (lf 112158508154908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 8486421108292781178934) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 124806381568048) (lf 2056437) (lf 2056437)) (node (lf 1105948) (lf 6936768489915630878746) (lf 1105948) (lf 1105948)))))) (node (node (node (node (node (lf 286731) (lf 112159246352412) (lf 8191201130125690634266) (lf 286731)) (node (lf 34637770711055) (lf 1035941170838618140) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 927841587118587958) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 1022421581366280248) (lf 2023651) (lf 2023651))) (node (node (lf 10403045515) (lf 123151745122311) (lf 7231970450385677025328) (lf 10403045515)) (node (lf 31339772813353) (lf 13825065012) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 8043744299713359953998) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531562716496056) (lf 6936615359831718608908) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777044238889312262) (lf 1144016568860000314) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819308721) (lf 14362312790) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018385) (lf 1022418279878557708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 6936651389728249266190) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1144050653720461432) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 6863008546213539004462) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1022435872735952918) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 990883187419480102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 1105964) (lf 8117396142730743578656) (lf 1597603)) (node (lf 8781505959233624260750) (lf 1144031961552699420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 100063880446006) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 1022425979681292348) (lf 8389566549) (lf 8389566549))) (node (node (lf 112159850864772) (lf 95666572132398) (lf 855785089639366712) (lf 112159850864772)) (node (lf 94905178124558541550665770) (lf 12214632502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 119855089664084) (lf 68725718605853) (lf 68725718605853)) (node (lf 140204310257855) (lf 1044916486806503436) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10268893333) (lf 113258758373454) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 17046683748) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 1130494775464869902) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 8117414147233648443406) (lf 3522869) (lf 3522869))) (node (node (lf 127005875364007) (lf 16643981340) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 963865984480493614) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 1022418281220735008) (lf 8389501029) (lf 8389501029)) (node (lf 3539303) (lf 891817189756682302) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1368199) (lf 1106004) (lf 6789149506826970382372) (lf 1368199)) (node (lf 12282388627) (lf 11677319212) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 8265123232001670463546) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 124807321092158) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 126452897726516) (lf 990895278289190972) (lf 3288473613)) (node (lf 1548349) (lf 113263388508236) (lf 1548349) (lf 1548349)) (node (lf 14832845004) (lf 1008923972597448790) (lf 14832845004) (lf 14832845004)) (node (lf 3514795) (lf 6936714439023520940044) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 139646903238740) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217785703672605851654) (lf 117653515960364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 124805576818724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 747682210471264282) (lf 3350935) (lf 3350935))) (node (node (lf 11342766245) (lf 5637570588) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097415308) (lf 102262903357492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958063) (lf 1022420480512458788) (lf 1958063) (lf 1958063)) (node (lf 3252619) (lf 8117288050842128351254) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646725) (lf 1089660) (lf 6936804525309719674918) (lf 1646725)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 1035940071327039564) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121032793) (lf 1130525565549002822) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013707411) (lf 1116992772072472630) (lf 8117540277710028996676) (lf 12013707411)) (node (lf 69823216672815) (lf 136353267253326) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025162959) (lf 126452159529060) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 8117414146134136815628) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 123154228805728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436416069) (lf 117656066375724) (lf 5436416069) (lf 5436416069)) (node (lf 16712016103) (lf 127558583746664) (lf 16712016103) (lf 16712016103)) (node (lf 3244369) (lf 891800697082265632) (lf 3244369) (lf 3244369))) (node (node (lf 11745452171) (lf 1144014369366392860) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 126452159529012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 1022424878693253158) (lf 958547) (lf 958547)) (node (lf 3408255) (lf 855766397941694486) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 117656804573212) (lf 972862187813601306) (lf 1204357)) (node (lf 105015240155303) (lf 123151745450012) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308438262711230546) (lf 8486466144289054965814) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056403) (lf 124806918438968) (lf 2056403) (lf 2056403))) (node (node (lf 13624369291) (lf 136348368306220) (lf 8117414165925346115632) (lf 13624369291)) (node (lf 11511308765289750265880) (lf 15033172020) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 8265123242996786741326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 738671712144752652) (lf 1040507) (lf 1040507))) (node (node (lf 819738705199775878) (lf 112159246417996) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685090977) (lf 126458467762266) (lf 12685090977) (lf 12685090977)) (node (lf 53332689952801) (lf 1022424876948422668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 720654011073822734) (lf 3522861) (lf 3522861))) (node (node (lf 55528894275619) (lf 11677319196) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980235) (lf 819750798014988334) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1022407285701640218) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 846777894948012088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 1105972) (lf 8117414157129253093408) (lf 303109)) (node (lf 11879702697) (lf 1144034160575987740) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 9372062982216054931510) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 138001326407740) (lf 7852433461) (lf 7852433461))) (node (node (lf 113811198713999) (lf 1144009971924451374) (lf 990893079265935416) (lf 113811198713999)) (node (lf 94905178124557991190806554) (lf 139650191573046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 1144037459110920276) (lf 68725987057741) (lf 68725987057741)) (node (lf 1148555360443547838) (lf 6789095450437302304780) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10805780629) (lf 119855693643860) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021443) (lf 16644014200) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958095064) (lf 1022420479036063758) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522871) (lf 8117459183229922230286) (lf 3522871) (lf 3522871))) (node (node (lf 8486322024707362447494) (lf 123151745122332) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100344827939107644646129676) (lf 1008901982364893230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 1022424878290599968) (lf 8389500973) (lf 8389500973)) (node (lf 3441003) (lf 999903580813770814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 598021) (lf 14630821978) (lf 6936768495413189017636) (lf 598021)) (node (lf 33538930286629) (lf 13690830892) (lf 33538930286629) (lf 33538930286629)) (node (lf 103971162662587912732344344) (lf 1008908579434659898) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130743) (lf 1130525565012131902) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 837769595309211702) (lf 8191327249606954909756) (lf 5436219409)) (node (lf 33539064438813) (lf 123158993305676) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034767) (lf 1008926170010091610) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 6936768482219049484300) (lf 3211529) (lf 3211529))) (node (node (lf 981886983751221386) (lf 1035945571099918422) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 118211393151171) (lf 100061195714604) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 103364025933884) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 855768601528352794) (lf 3293509) (lf 3293509))) (node (node (lf 11879653541) (lf 126450682724380) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 6711574580) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 1130512369127571492) (lf 17114718415) (lf 17114718415)) (node (lf 3539321) (lf 747680006884605974) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1384601) (lf 17046757502) (lf 8560118003799113007142) (lf 1384601)) (node (lf 101717107859607) (lf 11677630510) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8486466156383682871372) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 138003608223824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 1144014369970962486) (lf 990910671452045392) (lf 14161207443)) (node (lf 17114325179) (lf 14630469716) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 9372063008604333998182) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 8117459182130410602508) (lf 3326231) (lf 3326231))) (node (node (lf 1297054836503805968) (lf 136348368306276) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047094345) (lf 1144037459110920236) (lf 7047094345) (lf 7047094345)) (node (lf 16712016073) (lf 1022408384944848918) (lf 16712016073) (lf 16712016073)) (node (lf 3424597) (lf 999887088139354144) (lf 3424597) (lf 3424597))) (node (node (lf 26941055131685) (lf 1116994970222805020) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 139646433460276) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 137999850012710) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 6936696432321592819738) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 9060515868) (lf 8117306070738196004896) (lf 1204359)) (node (lf 105015105904807) (lf 8322187292) (lf 105015105904807) (lf 105015105904807)) (node (lf 48934106587159) (lf 8486484158687564480566) (lf 48934106587159) (lf 48934106587159)) (node (lf 1728691) (lf 1130524465097834552) (lf 1728691) (lf 1728691))) (node (node (lf 42333143965709) (lf 819750798618968110) (lf 8191210149419573297200) (lf 42333143965709)) (node (lf 16711622839) (lf 17046683700) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817037) (lf 9371954909019137376334) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056411) (lf 846758103201841164) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 1008918475777507404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104466222612640) (lf 15033204832) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332555800609) (lf 1022435872064864268) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522863) (lf 8117315068041846112270) (lf 3522863) (lf 3522863))) (node (node (lf 92370051022980) (lf 13690830876) (lf 92370051022980) (lf 92370051022980)) (node (lf 14698504387) (lf 837765194913890350) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 1022420479841370138) (lf 1958059) (lf 1958059)) (node (lf 3424613) (lf 990893083024130104) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1351813) (lf 12483354682) (lf 8117450185926272122912) (lf 1351813)) (node (lf 1450153) (lf 136347495727132) (lf 1450153) (lf 1450153)) (node (lf 135804653068439) (lf 9371864826031473524794) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 990895278759051324) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837190414786694) (lf 112159112134708) (lf 8117423179721670639676) (lf 927837190414786694)) (node (lf 103916399583387) (lf 117660227125306) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 136347764326484) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523849825) (lf 8191048000041778364428) (lf 8523849825) (lf 8523849825))) (node (node (lf 14563942553) (lf 123154362794068) (lf 14563942553) (lf 14563942553)) (node (lf 97926681115941660810297348) (lf 837765192095219756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709823844512) (lf 124804099866638) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326265) (lf 738672812193251350) (lf 3326265) (lf 3326265))) (node (node (lf 3288670247) (lf 927837185984806940) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 9372062977818008420398) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 1022438072430329888) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 118757188632656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1106053) (lf 819205) (lf 846766895268331556) (lf 1106053)) (node (lf 11363716799950764785700) (lf 14630469676) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136904298930391) (lf 9372062984415078187066) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 1022435875822960708) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 963870384741597238) (lf 8117459209618201296958) (lf 10805715085)) (node (lf 68723570810925) (lf 13691224140) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 1117012562677792858) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 7010591487311040937996) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 119855693725786) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466154191170060422) (lf 1008908577555300396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 124807724302404) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 999883789604470810) (lf 3260743) (lf 3260743))) (node (node (lf 15637815465) (lf 837769590141796380) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 1144031961552699444) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906709681) (lf 1044959919126413348) (lf 15906709681) (lf 15906709681)) (node (lf 3391869) (lf 6936804516513626652694) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 100064484048940) (lf 7969840207837843128358) (lf 1138699)) (node (lf 105015642742935) (lf 11677761582) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 9150566957436944203852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 1022439175700070488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83572884127876) (lf 963872583764852794) (lf 8560289170271767347292) (lf 83572884127876)) (node (lf 105015911309487) (lf 16643981396) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708973774) (lf 1022395190134030348) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 8191345237617185357836) (lf 3490077) (lf 3490077))) (node (node (lf 1297089471455625232) (lf 139647037456484) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012103) (lf 1144040757645852716) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 846759199962005526) (lf 893003) (lf 893003)) (node (lf 3473751) (lf 846766899831734308) (lf 3473751) (lf 3473751))) (node (node (lf 33538124849165) (lf 112156897542172) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933395) (lf 9371783759039157452854) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 846773493613166640) (lf 679987) (lf 679987)) (node (lf 139647037456389) (lf 8191075029336124031002) (lf 139647037456389) (lf 139647037456389))))) (node (node (node (node (lf 1335435) (lf 9060712476) (lf 8117360113933724549152) (lf 1335435)) (node (lf 8781505959783715651750) (lf 117654455762972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1008906380411404342) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 1130507972691607612) (lf 8121131109) (lf 8121131109))) (node (node (lf 112709673787531) (lf 95666437783598) (lf 7010609525898806263864) (lf 112709673787531)) (node (lf 16711622809) (lf 12214501430) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 1008923970718318676) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089087) (lf 81373256351756) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 112159112527948) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1022399588314824718) (lf 6510288977) (lf 6510288977)) (node (lf 3309873) (lf 8191147080333092323342) (lf 3309873) (lf 3309873))) (node (node (lf 56628540153895) (lf 14630469660) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 7896125293534955274286) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 1130524463084568602) (lf 2056363) (lf 2056363)) (node (lf 3359079) (lf 103364025778236) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 13825515598) (lf 8117540257918819696672) (lf 319495)) (node (lf 3959857203) (lf 1144040757645852700) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 9371873833230728282170) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1130525564877914172) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731791) (lf 119855693643828) (lf 891816085681651772) (lf 2214731791)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160135155916) (lf 981902374833176662) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162371) (lf 720652911562194956) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 136347495596037) (lf 50031738724379) (lf 50031738724379)) (node (lf 112163609419908) (lf 95665833492524) (lf 112163609419908) (lf 112163609419908)) (node (lf 811043) (lf 1130525561790906382) (lf 811043) (lf 811043)) (node (lf 3473723) (lf 855766402505097238) (lf 3473723) (lf 3473723))) (node (node (lf 7046766629) (lf 100059182432284) (lf 7046766629) (lf 7046766629)) (node (lf 990904631520952460) (lf 1144014369366392884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 1022408385884373028) (lf 7449731119) (lf 7449731119)) (node (lf 3424627) (lf 999920073488187484) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646727) (lf 15436144742) (lf 8191345250811324891172) (lf 1646727)) (node (lf 34638441930775) (lf 16643981356) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 963882476215369804) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 124807857963078) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 8191327250706466537534) (lf 1204243)) (node (lf 1564735) (lf 119860592590926) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1144037459110953056) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 7231970430594467725324) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521677) (lf 119855828140122) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899528773) (lf 1144016568389681196) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 16845537360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 828750302298964000) (lf 3457357) (lf 3457357))) (node (node (lf 3959791659) (lf 1008906378532012060) (lf 3959791659) (lf 3959791659)) (node (lf 1071978770998050958) (lf 1144037459110920244) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15973843120) (lf 1022420480646676518) (lf 15973843120) (lf 15973843120)) (node (lf 3506557) (lf 7305757412386998288406) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597722763) (lf 8926167084) (lf 8117423167627042734118) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 139649654702126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1117004866096398412) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933528) (lf 1044959922884509788) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 1035930177802911802) (lf 1237015) (lf 1237015)) (node (lf 1144019321196298414) (lf 123159664394326) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144036915530088654) (lf 1022405085738827788) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277089) (lf 972858892902662158) (lf 3277089) (lf 3277089))) (node (node (lf 123156108083344) (lf 1144040758115811430) (lf 123156108083344) (lf 123156108083344)) (node (lf 1044953874296258756) (lf 918829986595897390) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811083) (lf 1130507970141470742) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 999889287162609700) (lf 3277145) (lf 3277145))) (node (node (lf 1433647) (lf 1144026463994478620) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150503894947532996662) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1022438073504071728) (lf 2007267) (lf 2007267)) (node (lf 8925839388) (lf 7010591495007622332442) (lf 8925839388) (lf 8925839388)))))) (node (node (node (node (node (lf 286739) (lf 113258757996572) (lf 7969849208440028119066) (lf 286739)) (node (lf 91277957943850287122169894) (lf 113258019799068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076869) (lf 9371873831031705026614) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023635) (lf 1130507972423172152) (lf 2023635) (lf 2023635))) (node (node (lf 11476787339) (lf 8926298156) (lf 7305757426680649449520) (lf 11476787339)) (node (lf 31339772813337) (lf 688180) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 8265105228598277226574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121530463204868280) (lf 639588118269378572) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 118207768879251) (lf 1144016568994218042) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308705) (lf 139652339056726) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 846753702403866636) (lf 6510338137) (lf 6510338137)) (node (lf 3375405) (lf 7010438366023221690382) (lf 3375405) (lf 3375405))) (node (node (lf 12013854883) (lf 139646903238780) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 7896026214343152943150) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 1022438071759241238) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 846773496901500976) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 11678031918) (lf 7010609512704666730528) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1008926169741606940) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1144014369366769718) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 1130512370738184252) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 95666438111278) (lf 8117423177522647384120) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 123152013983828) (lf 53332555767885) (lf 53332555767885)) (node (lf 140203773386943) (lf 7969669056758351577100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805780631) (lf 1144027564110495822) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 1022413881966198798) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 8191201123528620867598) (lf 3408183) (lf 3408183))) (node (node (lf 6715398561535624495238) (lf 1015836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458639373) (lf 963865986091106350) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 846764697520144416) (lf 7315693645) (lf 7315693645)) (node (lf 3309929) (lf 104463537406014) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1630343) (lf 14362001413) (lf 6936723459416915230756) (lf 1630343)) (node (lf 12550824099) (lf 426028) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 981886981670387770) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114800375) (lf 1022435875420307518) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957261) (lf 136348368306228) (lf 999902477678149692) (lf 5435957261)) (node (lf 33539064504365) (lf 13690896460) (lf 33539064504365) (lf 33539064504365)) (node (lf 15034196172) (lf 9371954913417183887446) (lf 15034196172) (lf 15034196172)) (node (lf 3547567) (lf 738667310071709708) (lf 3547567) (lf 3547567))) (node (node (lf 119857170497674) (lf 1008923973335646294) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217821732469624815622) (lf 123151745187884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 124805711036454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 792718206745051162) (lf 3547567) (lf 3547567))) (node (node (lf 11879653543) (lf 117653515960348) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1144016568389681204) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 1022421580024102948) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 6936714444521079078934) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253521) (lf 1015815) (lf 7231952430489609371686) (lf 1253521)) (node (lf 93696104730988573316399126) (lf 102266258800686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 1117004865827668044) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121032761) (lf 124809065988176) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 100064484622390) (lf 8191345268403510935620) (lf 14161191059)) (node (lf 1432213954964701238) (lf 13825441870) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 140202833862871) (lf 1144040757645852772) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227927) (lf 7969849200743446724620) (lf 3227927) (lf 3227927))) (node (node (lf 10478164998020038606860) (lf 123154363023456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5973286981) (lf 119855089664044) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 1022401787874983958) (lf 15638257865) (lf 15638257865)) (node (lf 3260753) (lf 87970862989344) (lf 3260753) (lf 3260753))) (node (node (lf 12550758563) (lf 927843783054671900) (lf 12550758563) (lf 12550758563)) (node (lf 12396576851988690042896) (lf 1144040757645852724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 1022425978204897318) (lf 958515) (lf 958515)) (node (lf 3441023) (lf 8117423158830949711894) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 119852807454725) (lf 990876586591518746) (lf 1335429)) (node (lf 97318524477583) (lf 6711574556) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879364) (lf 9150548930943806783542) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056371) (lf 138001057972280) (lf 2056371) (lf 2056371))) (node (node (lf 7453250302387237781643) (lf 8926494764) (lf 8191201142220318539824) (lf 7453250302387237781643)) (node (lf 11511308765289616048152) (lf 15435874356) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956382669815962) (lf 9150566958536455831630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 747678911399510028) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 963882479369502796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685025441) (lf 136354072559706) (lf 12685025441) (lf 12685025441)) (node (lf 6510338081) (lf 882782501033508876) (lf 6510338081) (lf 6510338081)) (node (lf 3408175) (lf 8117288046444081840142) (lf 3408175) (lf 3408175))) (node (node (lf 55528894341157) (lf 426012) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198019) (lf 837765193840148526) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 1022408385213284378) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 855785094202769464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 12214902838) (lf 8191201133424225517600) (lf 565253)) (node (lf 11879702673) (lf 123152013983772) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1144014369366966326) (lf 119311441649815) (lf 119311441649815)) (node (lf 2031861) (lf 972880880249536572) (lf 2031861) (lf 2031861))) (node (node (lf 783705509597364358) (lf 100064484048948) (lf 7231979464182001549372) (lf 783705509597364358)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332555702301) (lf 136347495727188) (lf 53332555702301) (lf 53332555702301)) (node (lf 1148555359906676926) (lf 6936669403027247153164) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393365) (lf 123151745449989) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 139654620758136) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 1130506870092955662) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227961) (lf 990869989521752078) (lf 3227961) (lf 3227961))) (node (node (lf 8486322024707295297670) (lf 139646432804892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 9371954891426951331886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1022425977802244128) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 990899680093896772) (lf 3457387) (lf 3457387)))) (node (node (node (lf 204817) (lf 14630838362) (lf 6936804524210208047140) (lf 204817)) (node (lf 93091568025198314593337380) (lf 13825065004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 9371954898024021098554) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 1044959920871243838) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 918834388467810358) (lf 8560262131081817030716) (lf 9731956877)) (node (lf 68723570860077) (lf 13691027532) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 1008926171620704346) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 7231916387398939181068) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1117010364258517078) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 1008906378532012076) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 124807187431484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 84672328106010) (lf 3342661) (lf 3342661))) (node (node (lf 12416524453) (lf 136347495333916) (lf 12416524453) (lf 12416524453)) (node (lf 52232104501263) (lf 136347495596084) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 124805576261668) (lf 17114718383) (lf 17114718383)) (node (lf 3187075) (lf 8117315072439892623382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646745) (lf 95666437472300) (lf 7010609516003201613862) (lf 1646745)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189211) (lf 9150548943038434689100) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456473) (lf 127558583386192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 918836587491065914) (lf 999917870841004112) (lf 12013756563)) (node (lf 12819292335) (lf 15033172052) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612367) (lf 1144040757646032998) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 972854491232206860) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164750401552) (lf 8926494820) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047159881) (lf 8322318380) (lf 7047159881) (lf 7047159881)) (node (lf 16712016041) (lf 1130494776001740822) (lf 16712016041) (lf 16712016041)) (node (lf 3490133) (lf 1044923084413141024) (lf 3490133) (lf 3490133))) (node (node (lf 33538393350181) (lf 112155823800348) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 8264979114614571089974) (lf 5839167571) (lf 5839167571)) (node (lf 1007667) (lf 1022435873809694758) (lf 1007667) (lf 1007667)) (node (lf 3244417) (lf 720660608143589402) (lf 3244417) (lf 3244417))))) (node (node (node (node (lf 1335431) (lf 126452897726492) (lf 8117315077937450762272) (lf 1335431)) (node (lf 96218744414351) (lf 139646433132572) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 9371927874227233570870) (lf 52232775721031) (lf 52232775721031)) (node (lf 9224480056518695862450) (lf 1044959920468590648) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217805837) (lf 837765197128482862) (lf 882802289357127728) (lf 42334217805837)) (node (lf 136901614297257) (lf 102266795671606) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 1117005965608026190) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056379) (lf 855765302456598540) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 112159112331340) (lf 1253401) (lf 1253401)) (node (lf 104466222547104) (lf 126458870415456) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510321745) (lf 1022438071088152588) (lf 6510321745) (lf 6510321745)) (node (lf 3178801) (lf 8191102044336818536462) (lf 3178801) (lf 3178801))) (node (node (lf 11074289796) (lf 13825064988) (lf 11074289796) (lf 11074289796)) (node (lf 14698504331) (lf 9150422825756193669166) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 1022424877887946778) (lf 1859787) (lf 1859787)) (node (lf 3457381) (lf 999900282278887480) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1613957) (lf 13690830853) (lf 972865486348484640) (lf 1613957)) (node (lf 1450129) (lf 8322318364) (lf 1450129) (lf 1450129)) (node (lf 9076798002144061571270) (lf 8265069188806141919290) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1130524465366270012) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190347636870) (lf 5637570565) (lf 8191210156016643063868) (lf 927837190347636870)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718556701) (lf 1144050653250650196) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523817057) (lf 6493974566855176880140) (lf 8523817057) (lf 8523817057))) (node (node (lf 14564139161) (lf 8926298196) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 918829986595848236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1022435872199081998) (lf 827491) (lf 827491)) (node (lf 3359035) (lf 747680011448008726) (lf 3359035) (lf 3359035))) (node (node (lf 3825541159) (lf 95663149137948) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 1144009971320455214) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1022439171941974048) (lf 7449927727) (lf 7449927727)) (node (lf 3482023) (lf 120956211920976) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 1089636) (lf 8117414159328276348964) (lf 1187975)) (node (lf 11363716799950966136868) (lf 15033172012) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 123709622509721) (lf 1144016568390221882) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781943) (lf 1022438074846249028) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 972881979022901310) (lf 11879456909)) (node (lf 68723570810909) (lf 139651667968076) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938767) (lf 1144034160576266330) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195149) (lf 7969822179145682452492) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069837) (lf 119855827943514) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093574) (lf 102261292744748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 138001863835716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 738678309751390240) (lf 3342663) (lf 3342663))) (node (node (lf 15637881001) (lf 927841584031383580) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491791) (lf 1008926169741606964) (lf 131406606491791) (lf 131406606491791)) (node (lf 15973843176) (lf 1022413883576811558) (lf 15973843176) (lf 15973843176)) (node (lf 3416479) (lf 828744800177422358) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006739467) (lf 102263507337260) (lf 8117414160427787976742) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 126455514972206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584816600607743361050) (lf 981896877275037772) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641238713) (lf 1044959922616074328) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83572884127876) (lf 963872583899070522) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866551) (lf 1015892) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621479638) (lf 124804503011340) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178785) (lf 720657313769455630) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164750401552) (lf 1117019160351539302) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 136347764326444) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1022420479572934678) (lf 892971) (lf 892971)) (node (lf 3490135) (lf 855774099086491684) (lf 3490135) (lf 3490135))) (node (node (lf 90673421238059478307651620) (lf 1035940071326973980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 8043699250522946633782) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1022420481317765168) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 229381) (lf 6936723453919357091866) (lf 229381) (lf 229381))))) (node (node (node (node (lf 1597579) (lf 139646903238684) (lf 7010591498306157215776) (lf 1597579)) (node (lf 8781442908838841073806) (lf 1035945568885194780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 9371954895824997842998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131093) (lf 882808887701962812) (lf 8121131093) (lf 8121131093))) (node (node (lf 79174300680324) (lf 963865986829303854) (lf 7969840217733447778360) (lf 79174300680324)) (node (lf 1116994424628641944) (lf 117659958689846) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 51133398294557) (lf 117656066375764) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523604031) (lf 972858892768444428) (lf 8523604031) (lf 8523604031))) (node (node (lf 3825475609) (lf 1144026464464650316) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 15435874404) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1022405085873045518) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 7010591488410552565774) (lf 3375413) (lf 3375413))) (node (node (lf 56628540203047) (lf 15033171996) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 918829988206706734) (lf 51132458688525) (lf 51132458688525)) (node (lf 1663147) (lf 1044959918455324698) (lf 1663147) (lf 1663147)) (node (lf 3408231) (lf 972880883537870908) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 13825531982) (lf 8191327234213792120864) (lf 581639)) (node (lf 3959873587) (lf 136347764326428) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1008908577555513402) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 1044938474623098940) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473615) (lf 123154228576308) (lf 7969885255928744820796) (lf 3288473615)) (node (lf 9224227824150619963546) (lf 136351925076026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160135155916) (lf 9371927891819419615318) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139))) (node (node (lf 10404368996933625331722) (lf 136348368306260) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1630279) (lf 100059182432300) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 124804905730074) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 990874391326457878) (lf 3506491) (lf 3506491))) (node (node (lf 3825606697) (lf 102258474123292) (lf 3825606697) (lf 3825606697)) (node (lf 1062962225558880396) (lf 963872580610506804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958119) (lf 1022413883442593828) (lf 1958119) (lf 1958119)) (node (lf 3473779) (lf 1044956069761974364) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1187973) (lf 16644087928) (lf 6936768496512700645414) (lf 1187973)) (node (lf 31339772698647) (lf 1015852) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 981896874993287244) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440164409) (lf 1022435875957178438) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1812127763) (lf 100064484425782) (lf 8191345265104976052286) (lf 1812127763)) (node (lf 34638576148527) (lf 123159127523406) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195735) (lf 1035951067919859808) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 7305757406889440149516) (lf 3244303) (lf 3244303))) (node (node (lf 51131384602653) (lf 123154228609120) (lf 51131384602653) (lf 51131384602653)) (node (lf 5436416071) (lf 1144026463994478636) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 124809066479704) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 846764700808478752) (lf 3490125) (lf 3490125))) (node (node (lf 3959808043) (lf 1035927976698888220) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998018190) (lf 136347495727156) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15973810352) (lf 1130506871703568422) (lf 15973810352) (lf 15973810352)) (node (lf 3539325) (lf 7969840199041750106134) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10403029131) (lf 117656670355500) (lf 8191210143922015158310) (lf 10403029131)) (node (lf 9076653869361651826838) (lf 12214255668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 9372062994310682837068) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 666610819571761164) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256632912558071889926) (lf 1035930177937129530) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819341497) (lf 14362116182) (lf 12819341497) (lf 12819341497)) (node (lf 1843297) (lf 1022407284762116108) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 990873291412176910) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 963865983540690990) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 1022424877619511318) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 828753600833847334) (lf 3342681) (lf 3342681))) (node (node (lf 34637904994343) (lf 963883575726948380) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 918834387863830582) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 846777891659677752) (lf 2007251) (lf 2007251)) (node (lf 8925904924) (lf 8117396139432208695322) (lf 8925904924) (lf 8925904924)))))))
set_option maxRecDepth 524288 in
private def p27958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c13c823117191e0e267804300820114023890312f609f41ed85b30c7623a449282e1070a1a843f287d70f06472c4a148ff8b22175a462c2cf059621c2445c8ff12fe2314471888b031e0b2c17090529273067c6f1419183a60642452c8fb0b2224e445281d30ade176247dc591118715b42eb48a592722d5c4ab8be112961a4c34b88c31c9a08dc4528305239a0b8c70e48c3846e230c89688f905962302461c8fb0596230a49ccb6f12ae2d5c2fd86030cfe15bc2b6868117c224e44a5c96f12e2471249cc6950d2608dc8eb91cd0d6a258422a8939093a38dc2928e3d09b2252c4a4807297c316442ee4b6f96ae17ec301867f0ada2f845b782c9059628da5f0c5910d2e39342ee4b6f97c20b444e54b5792ae2dbc14e86030bf61a0422f81310d262f8c34b8d5105960b545ab4be397c61ad45ec4b6f92ae180c34b85fb18a20a74340813117c22dbc1638d5092af47545918693164a17ec301867f0aca15b42b786810b221ad460c85dc92ab255c4aa80728ed71dac2064c19858a1a54344860f0c061a5c18082311c96117c22d812b189233646668bab198209ec653863b05c60fbc60c8625093a08fc8954e4b846e392c4b0c95f12c201ca725c69523ae1a5c72688a505c6115449c849d1c9613644a589492389475e4ab8955238924e649c89372389229611888a511464712726c8fb11f24712725ce4d0a4a392a8eac59123a70c2c2ee46d180a61b443be51cfa39e1b3a8e8c3eb0ef6473e3e28764a29b0c2c2ec459d8b3a16448a68073008208928e6c97312ea01ca8e5c3f1092611c28e4c31f06a9471e3f487a323651fae09b80728f1308c418c457b8d2a1a5c0a4414b8c7a13641fb84730f121e3c39f87eb055215ec35041498296006c0a451c5846e08d403951c383ba0b3c15451c18b8a08828dfc28104f203a4094810ea2ff0924123917ea3231a4c2e791908e831d043a3878aa37b1a4c32785c70d551dce3e58772a3771d1c3a0472b8e561e8e3db87a2a2db1a44170916ca373449c3e951718a7245c28dbc0d3016146d62cb8611091946ce1a08550a363025c19783aca35f1a5c12082e9058546161c383baa1ff0de403950fd8d2e43f416090ff048e09248c251ad8dfa46ae3688052a1fb1a5c2cf81e703d243f28d4c7c50e5d1cce3c68732a34f1a5c17c86aea34b155c2b846c98d921c1a8d1c5b10bad10fe34b85c1087d46863d78582a33f1704354439387220e4a8cec5c50439460634b8615048e09248c0848e8fab18945e746c18d821f528cdc69703c60bac15f519983c616823c0c7e30f01465e035806f02f946561a790fa88cb1704357411581d20452230c46100de119221fc2ed0d5d10e621f860708710e4e2e185a0871f0e4c1c780268aab14e42aa51938ca21aa28c8c2f90d55463e17d86aaa31b14fc2a181a88f531b243d48582a317160c10387ab0fae1c3a8c4c69b0b061f4c3f187a88d8b1b143c451878fae1e0a8c2c3972301460e046814123030e54013517f871a0e240135125a24a1e0a8bec023028d45ee8b987e6a2f315042a18026a2ef1f6c3aec7b70eb945d61f8849b08e11c560f182208d8f1b1c38a51738f961e82883d1070b0545c61a085548eeb1e8c3db8774a2c71a848b18206a2df160c3c387b70f5d448689086a0a2db08fc152516b83be08fc1565169825604328b3c3ef083d1d663c087e30eb145963c087e30fa51c4e3db8712a2c71c4c3db87e8a2c302dc05a801b00ce043a8afc28d00a61cc4368c7b50da1457618f8352832700d40e28192a2b701140e3820d034d1be63e886f8a2b30fe4244515781ce039430b41e5821a1964087409f8b8a029404f85b1010607942d040fb806603ea87dc65721f545563048615086d10a621184290c2d454e28e83e8a2a300cc0978072a28f155c1ba9146832706040c9514f87a20c941a84215842a0adc0c281eaa1f343e48a78355063e0eea8a7c371077543e61e890f8a28f01148a3514d808a0724039514b828a051c15b84850b4103d6071812f01e945261c585a0a28f06ac0128354a28b011c1ba8072a287038c07a51418062027a2f7c5f30bde17b42c185530f561f5c3cf513b808a44ea89fc1c5008a06040d5513d841a44e289dc1ab001e01ca89cc045038e06b23a8c7cf0ea144de3498647225d44d6345913108ea0a9c3c085e722671b243e9869aa2631a2c39b873f0d921b143e9878908e611d42f285750d3544be2e782f30d551b0e0c782d30d8544b614d829d00e544ae895869b0fa61b2439b87b9054a15fc2fb512b8ae615dc2fb82a522531ef43e5873aa22f038407c475b8d2a138488b46c3896a0cbc31480970a6e152c3ca86c30e121d6c88885810759442e1fc86952216123c1ca8352a24f1f8c39b51258d821f92200c401091d448e8578edb074642ca888c5af2221448688982a8a21b14dc31585a92219447e32c8616a23b1a541c5848ca2370b4c0c78f74a2331a541fc84eb222f0e4424351158d2a0fe42758391091d444e3f287398fae1ce2888c09703f5443e11e82a4a21b063c2a547618db61f3c3b0510b87220fe424751098b061f94883c7d70f55441611f82aaa2071a3c1f8849d08e1440618f837106711f863f187e0a1ff123430a82c0a1fb1234200c3ff0802009a87dc53f0b9606942ae50f9864a0d6287bc6530d61) (ReplayFast.packedGroup 6 0x15448e81a70b22208c415818f10b524e629b87910e3e1524127855f050619fa496c6230e3e095242dc033006a209c42d819f1ee1248e43e86230b4a1a2c34d8491096623dc43d45918a7e164248ec64d04821e840d489198aca16fc2eb49078c8e1c3a47fd04f1f8e097c82348fb8f6e1c2a47bc031006e0f12478c38522050f7e2e183de91c7077c88745918aca19242c848dd844e081a46cc5c30bb9235e2b285bf0bb1234617b870e919b0fdc26c8472917f42e42a290ae914b1a440ef82df0549221612787238f2e1edc39148838aa6259c15248798b2a1772389c7130e791ebe89485f68f57139429947a1852a0ba413c470f8b821aaa37fc18f208d1a2601a8037208a41b42a290668b2316fc2ad42098b8a08c42ec40b3852a193433f40a78f6e1e5a00bc017006200dc47f85650abe229429b86950d261a242cd85910d2e17741df80a70b4a188c11880b3041117ee44886b51105084646586b5117d0826479887d1216251449d892d059e07742d9838309424622059c6230d2a1a4c34486970166247c48c88ef10f6244444d863b059e12741f882e3225608f445a40b3806600dc1978d56814f089c29b895b130e24044bc891d0c7616cc11885a70706223c45381dd05c6160c3d687af0f561f2c3db87d70f421fa438786cf0d42082419f84db014e0f6c491401791fe15bc45288fb0c0616442fd82110bba005c0c880b3046e471489686810262350a367c5b30aa113ce3e286cf00a50a3e3b4816f0e8a1bfa08bc3e9239e014a059c0b3114a23fc10880170b2217742b2856f11f6180c2fd865d046e471489681170d02116c22f813103320a3c34a869705b6130470186991c290a3e6ae852301960a3c279872f87d21d9c3da86fd02e913ce1af83651b9a47246e5428f851e0d7c1b28d571ab20c7c19c428f837600b41f487650f8a1cbc367828f00a6063c44244d18f2a1f2c3ec40b3878e229447f8211002e16442ee856511f61a5434986030b3617ec1188237238a44b4340845b08be0d5c27984d110f239b41e58d3d0166007c03e8339077e12f44ae48b3841a06a23c1c1750f06113a0c8c95703221a0244fc7790dc71f3c371489988be01ca445c7a30f0d21e634a869317750646099894a802f16442ee85650abe14dc00b830b032109862da864323661e7c13087bb8fae1eec2fb41918b3601042c8804707b6011402186950d26183c30185fb0d0209f40c888791ae635bc12d83011af921e62cd80410b22011c1ed86930d2e21e449388f105c2222c12f83011c0d222e02283011bc521e643c80450082222c12f8ded07963492445ce0f079634a243cc047008a382c12f8de88323110c47688d911c623442d984db11ba115446b83f706821dd200bc59b0082164402383db008a010c3078603002e09f40c88e2d1c0634bc6ef8e271af2097c1e588d083231a5c47b40178aca19ec3068043008e180c21e80170d261a5c14a8231060a0644445889f10f221cc7198e27083635e243cc6930d2e241c43c88cd1166226417282d51c3923de439887905aa22ca439c2cb059e21ca44fc0450d261a5c4a988f711ae24e444f4be182de16762ce86e6977713cc2688e6496ab0b2c5aa4b8d96962dbe1658b5c93131bec0bb495d9cf625744a8c49712a1237646e86b511d9257634a895d12f7328c2598c7292bb1a5434984ad0d6a31e24a8c4a1093a3182268c69309a2250e4a184cb099a133c64549439286325426b8cc69287136426d8c8689a31a5434984d119a2249664684dd1975134634a8693120632fc2688c929207134c26a8c848423164410885dc8e331c6424ac49518f6126c6554495892612546344719999e31dc2538ca48df346a438c46d78df21b5a474c23d047e2eea394c7cb0e5122a631587bd8f961ef42fb477b8f8a1dea36dc7cf0db51e0e3bd859d8f8a1bea108c8ff114a23ec30185fb0f061a0414e856f0aca180c2fd86811286157c29b86950d1218342cd8591115208cc2ce8073228a0b74108804312f610f41ed85b30c76257449289509153159430185fb0d02250c34b8295060a471489c890312f622a4474893985c624e24b3c7a30e79250e3498989053a47123c1c8ff0ade1e0c47d86931312255c4a18ce312ce1a5411b8b6f00e525c616f8c2e8eeb190420f87750aa1259e349869519ae166c2c88971099a132c64d8ccb07b20f7422d80d32289250e47d86930f06262422f91c48f0723fc33d85650ade157c452853711f61a542cd85910f06117c22a895d12ce471431e86890b36164434b8041008a011c481897b12860f6c2d989258d42471c49247638ec62d5e3e886d692cf25448e2495d8992257426c84db12a2322403980d307b92576264895d197a01cc26e80d307ba32423c1c8ff0ade23ec34a859b0b221e0c667895d16ae132426a84d3192232f41ee845b01a601ca3c1c8ff0cf6159447d878319be259c22d812b198a136431d85b30d2e313411386890c1e180c1188b6b175a077417191630336067c13e8c1c92cf259c8e2478391fe19ec2b288fb0d12183c301859b0b221a5c3c191c511fe159434b84cf0b22166c301860f0d1219ec3c188fb0ade255c4b886950d262dbe22d84f696af23ec47f856f12ae25c434a869309ee116c8e249719cda148c6dc4957826a252e06c80729287183c30182dd05c2)) (q (ReplayFast.packedGroup 6 0x24ee0208d5c923b091449d47758a721dd2471c8f7237d052e348814a813f00c404f44018d2a1002468c6412365233602390f891670dac8a947e3808e442a2a9c5390aa51f5e3258c948fa3041c64447cf8c0e24723e5c69311a11f26349918e8f8b1a4447146cf8a721b3a3e1c04511651e8612087a08f831a3446647bf8c962eea3dcc69123851ede02191608f6b0b7c8b547ad8d1e45d2154c6910551151e29b85468aa314e42a84333805e0cca198c02f06610cd60178334813700ac04d409980560262081c03b0205040601d8100820b00ec08240ff807603fa054c039015102ae01c80aa834300f40d0479d8d2244121a2c03f06890d1e01f8346868700fc1a146f38fae1bca3c9c7d70f251e3e3f187ac8ecf1f8c3ce474b8f6a1d2a382c7b50e091c6e3da871a8dc31ed437047558f6a1d9a3a9c7b50ea91c0e3e287028dcf1f1437347478f8a1d4a396c7470e591c963a387248e1b1d1c38647778f1e1dda3b7c78f0edd1d7e3c7875e8deb1e3c37a47a78f6e46823cac7cb0f911c863e587208edb1f2c3b6474f8f961e523a2c7450e9d1dfe3a2877e8ed31d143b447578e8a1d5a3c6c78d0f4d1d0e3c687428e3b1e3438e40098fa2002235ec7cf0d791c063e787008bef1f0c2fb47b38f8217da3d8c7bf0bed1eb63dc85f68b071ecc2c146d58f62160a369c7ad0b05014e36a80528d9b1b4c02946cb8d9a014a35fc6cb00a5002635f80089c970b8c2dd868d027a077c89047ed8fda1a82152c69105490ab634882ac854f1a4415342ab8d220aaa34dc68b0d351a8634686a088eb1a3c23a44718d1e11c2239c68f08e511de34784768a9314dc2a4454b8a6e152a361c5af0d8534be0238d2e9a4b01046924c858a82321271bc04322d1241e34989068e1f1a4c3874e33808246da716c5b111b1119634984649c4f1a4c8cf4e158b9e469a707c6932325079602181e49c17035c8a04e07808e457208ac0430229380e34a91589bdb011c8a742158116085207ac03301e937a60e591469bc700cc8a14ddf80fe45026e6c693225d069e02281a6835301140d441ab808a06aa0d7c045035d0d56023835486b3011c1ac4353808e0d4a1a8c04706a10d5e02383568d5b1a4c35646ab8d261aaa357c6930d5d1aa634986a88d631a4c3584dcb8d2643da0d6c0450359122e34a848a89131a5424442c38d2e0b0a247c695091d121e34a8486891b1a5424640a38062028a0c5c54303150ca62a0832881f300cc07c40b7808202da2aec53f0ab936e60199116821f010c087411180860442089c043022502d602080b4815f010405740b1808202c2050c0310141029601880a481ef00cc07b410d808604322adc53f0ab5156629f8558833300d40cc4195806a06520cbc035032d0cde01b8336867700dc19d4339806e0ce219ec03706790aee34b82ba857b1a5c15e42bf8d2e0afa160c697058133663458cd8997b1a2c65e4d7d8d2a46d26bcc045231935ce01b91008d7b1af40044d6f86be045a6aec0af010e02242d04d5988fa0522193c3550a820c9c30b4d438c2e03cc6a14d5787f60ff40134d519aa240a428e902a9aa3148c29090c29a8716642cb808f22f134f682f908304be3f4a2a9c5b30aa534be19283529a5317f4302867c9a4b02240584cdf8082011410f4cd98d1e1a446234cd795ce13745824ccd8b52063c0fb4cbf9636133c5884cbd8d1e1a3466b46878d0e0a660238438852f0a6414b4c9ba1ea41742a290e6992b0a64084827c9927192c21d85ff0d01324681a854520291a1e325843908760c9c1a946858d0a17e43434c8d8cee19d409c4c8b913214d2644c3fd177532161b983770651226622e88989107220c4fd8c69093e31da60cc12b02521a025ddc45b087925762e1838707b924ee47b802101d206a41404297852e01ca491cfbd02ba3a8a47ecfb91e020f2c7d948f78086011414048f3896a23be1978fae9163004c00a81469107220c44bc4b509463292441ca15093628aa02ac05510b7171411885dc904f1ad4428479790ea21bc16f88768e6f14e42db864311e51c2e444887510de21dc29c85b70c86067c0ef888280ab20ac00b870b120e219442d88b10d1623dc02a88a311f225cc171879680ab219400b885b11621c2c47b890700aa003c031818f104e09640d38737112e22ac170893a8e6f248c0ed8591031e16b4313868b006a41240cf897d11fa45b439b88ef2265209e00b886510b622c438588f7104e063c43285ad002e241c45881db12ba20cc11e82e311d60a545dd81f7044e2f8e16d83129777189c38487cb0e4209524aec18f10ca22c449dc03505b6414a491c2df05ca241247bc86f120e216c491883305c621aa385c86510b622c438548f3833e154a458c8c511620b5443b470b90b6257441582dd0d161c2c45188f90f2f238c39b87e30fa624ea385c2dd0d16063c3858897047a077447982a48e17063c29b82dd0c4e16b434581db11de1a6c3ed87b70f2e1c2c2a481f70abe089c2f048ef831e1a2c24888f711de08f447188f38e6e1f8c49648ef91de12cc47946c98d921cda4aec82b05ba248e42d868b10de21dc44388e30e6e1f8c3e98922923b17fc212868090b70154031800f123a216c417495b85aa20aa4a5c2d70ff9216e42d8856927724dc2d686270d161a6c24884b311ee245a42dc063001e) (ReplayFast.packedGroup 6 0x147c28c8e72a5a739a428a8e66a59f4b3c96952dd8b0211da96dc54325b307440ca50f78b4e0cbc87b52d78a46394a96ac54106714b4e6d8851d1b651b363c686cca5a314fc2a0842706a94b3e29085231ccd1ffe3ff880100e54b362888db0a58300cc96052cb825e03ea964cd6102ba33da6cfce7d02a6367a963c1ab04394b1627992b6a2db18142fe916c8e031c0435f52c389ba2b7a492c69d128624926c4ce631cea106c6c44d9f9b3e39f40ae8d651a364b0607192bf80fe45e28d2c37523491b46368844ca57b16142c68220a5770dcc23351a5839646923a5c74b0ef94ae61c883dca56f1bec0ba52b5839206aa959c20520bd4ac6120865704f54abe12381e7057546362ae918d0ab14ab63239294a557035c1df52a98b6203541e052a781a245a2952c38b0976122a8c0c61523014a8e2cf81e703d21002950c5df06221a1294fc5c125294a76326827aa3db42bc25091eca5371a1422e845f0bc347142efc5e10b0a177a468c53911a14a66093810ea52f08ec322878ea52b0bb43555181891e0e5c8c0529387f210da948c34f0caa10da4c4c4f313114a3e03f82bea51b1594059528b89be380a944c1a904f14a1e1c883d88e5b1cb42a4528589be41b2941c24105754a062e08e0ea4ff1e9c3d8527d89d246da73dc4e91cf549ee0538786a4f30c4434052778ebe1e6293ac4e30d5149ce0e88198a4e30de419e526f83ba0a923e3c181034d1cb63c987c684cf1cdc0cf87a50e5a099a935d26b0256043c71b842504e649a2936c56f00aa01ca935c0eb01da49a633a866f0c2d355e010801b020e355a933c0ed01d6185a932c07d019e45021e2c5850b260efa1dec3c50b160ef2931c3b907661682930c0cb051e0f9292fc12d01ed497601580c70d7d496e33d837b0ae149661bc85b1066d1d5e3ab86eca4af01b4234400781fe001c0d0435786ea0d5a92ac5850b260f02929c13508d1172e32986ac84ff195c2e581a50ab509de13f860904ed49463d187b0a49f03bc30b426f80320ce2134c26f04d2185a377c0df027e040437386eea49b01f406780b0a497184c302827c839b07340ca5249839e0652923c119247e037c36f86e7020143fe01b90fe822f0dac28f80cb022d49161fc843a979f18a4315861d179d490e3d787c4a48308fc5dd523f80f602aa7bcc02f005a3de2135c26b022548f691e8beb0c5a32da91ec61f0c422f426abcd570875469e31391a68c6b18d45dd523b8c12185421d4d6f86e235ba91cc03700620efa88fc6970482447a91bc13101f548d61f7878e82d3025c0b4523383c646ba918c0d5014948be0938112a45b034405a522b8b92068c2ae5229810a051a913c5bb0d4148963908250a44708ec128522187de08ec8f251f18c4a47c28c8c2f903c6464430482c2a43f090417482bca43b0b64897c625225d485612082f7242a485a90dc2bd057e18242ca86aaa3f7169c8fd476383c60b0a201c0f10806007c0a3409b8ec6026a90cc0e9021d247648e81a9003a051a90bc65305ee1aaa90ac5950585484e28e83a8a423019c07b520f84820ba415d520d8b9219541a78558a417063c3158548a41308ec3de45ed8bda1a82903c2cb0f891f2632985cf0f91481631a87bca407090c0d452018aee1a6a8ffc18f049d47f61f88472a3f70cbc2a551f98566185a8eec2d1027a477237cc6ad0d5e182437c51bf8b9246fa238c57d08e1479e31385ad23cd47de16e86aca3eb191c35651f380fa009a0a5c13d029545d63139174a3e316ac34d51ef888e10228f6c5ab226547ae092810ca3d3190c0cf87370e571cac13251e785aa1a6a8f2c5390c861ef2726c5bd1c9946b60f482be82db46b40b651e380e201b423551e18afe45aa8efc23f054d477689882a6a3b704ac08951d981aa0efa2fbc7250bed475e0e481aca3ab01a4036817c8df3165415d422b8df208aa8e7c2b10291472e093810c883f0fbc20f47958f2a1cea8e4c3ef0811471e04380b6a38702048a0506d871641b28dfc34f07b146de32785c70d5146d6175914ea36718b43de47658e8e1d928d4c0a70a8d060e0c18194a34f0b5c207869b23431dbc3ee519f863e0d428c9c5c70c9e0dcc8c7c37b0ab146360e581a6a31303a40f2517585ae1a6a20fc447083d45b61b983750cf945ae36287b2a06b0cbc81a5169810a02ba82ec38120b945960749163825204328b0c02306a50786110822303c206aa8aec3f7088e440c8acc41f0ee61e128a9c12f01ed453e0f182ba88eb44cc23a5147810a02da38ec6cd0e3a08a28a1c5611f67169c7d95035893640d43d65133a2ca1a6a897c5ad0d3544ae00f80ae8dbb002436e5129810a38ca890c0850161445e2958684a21f0e1c1ec510b8c8e1aa2882c22f045a01ca880c2f321f3173c35750f78a8e10243b78798a1eb19446e650c38b9a383a857c3f709420e0c238506d8976121a833c5cd09d21aa282ec68b03be0b448c4504f839a0662824c3f1208b0e14238503588121db43c250158d8a440a7e3c6cd0e3a08aa1fec439086e0ff40864fb989be0fe42434fb3865e151a7b8c5a50d353c0606c817c9cf7191c736c5cd0d51399606980b49c9b076c3d34d6f863e0d526aec78508e53256883879e92731af435f47ad87061eb23cbc62b12711c2e3cb870a84c314e41304c89807e35ba5ddc68b2255))) (q (q (ReplayFast.packedGroup 6 0x4038905f0046032c5f08519211a039484293251d9a4d2419b40e5805e0d948d540cf800201a482f801b0046053c7668345210a00bc84480cb266e46aa000d089020640647c380e11fa6038c7fd905f01ba006c01180cb266e05b476686bf005e421400080cf01ca422c28f834517c2104c9bc434582a64d6484640e5802a0034098933e80031afc00080e52122008c7c393370206406406580e11fa604640718ffb01ba008478c9261210e317c1e586df0e8e1b9c1a2938501fd498635f802f210a008c1b883370d7e00bc842837101ba417c7c380e31ff603847e981032032008c99b816d1d9a032c08c8399076a42340a9851924c24da45f046bf80463e1c99b81032032032c0708fd30232038c7fd803b20be037435f91ab0db61b8c37e810108264c6c843934f1e3248fc1e3835106e64dbc845535186e601ca9a7d05f1f0e038c7fd80e11fa6040c80c8023266e05b476680cf26d54c6e7c380e11fa6037408190190232038c7fd86e301fe096436d875101ca424482f8023266e05b476680cb002a0034010931b269e422c0988c5f1e32033c0398377210a0c741a283c72499317e03d8c5e81cb008c7c380e501ce4cdc0819019019603847e981190076417c06e8df71bf24d7c35f86e326a2040484384132636422c098837b24d2119a9afc023005e4d7a9a8c37501ba417c7c380e31ff603847e981032032008c99b816d1d9a032c08c801500421b6c37180ff02020964209936306a234f41e39151247e033c78c533786b64d420b6c14f0056032c08c816c82073e1c00a8023025a4224081932d07ce3b3499b935186ca4dd299bc0e31ff603847e980d11e3201e401580b90076417c9a89087266e317a9a8c0e31ff603847e9802b0076417c06e802326a2422c08e86bf0db61b8c91f810126d30f1c2098350a6a300ac0708fd30076038c7fd905f26f6423c1e6923f266f1b7c279811b2596420a92ec6730cf2455a081c103211611461bd85de82070d6c03590891f0e04b40708fd30076417c08e8103210e0dd41b89091210a00bc92e8419211e4e0c8d5877d0cca05f427f852708a2101c846525d805e03847e9811d0076417c06e81010dd24cdc8d541039f0e03847e9811d21120374081800126d203847e9811d06b64df2081cf8721124d448428379212203847e9841b023a0d6c035803b20be006c081877924ba3b349ac908d0a224dfa9a8c0e11fa6106c1ad806b00360c749c3875126a20d0a9c3c02f01c23f4c08e937d8076417c9be41039f0e03847e980dd00421d44371834702064e1612c934ea6930e649a4416f82de02629c1d089018e03047668f1927030f54926534f8a9a153c9a7537f8cca113a99bc0c7266d4d2e03c934aa6fb1afc92e933781824cda9bdc373026a109c2948462a6f3106420d908f261e421a9bbc52b026a11aa9bac33921094dce1bd935ca6a30f1c1e59350a66f4cdc76653718b7e17729b7c51f02e94d7609a83e6a0bf4d7482f9082a6db11f4260536b803645023a5c74b08994da6371931aa6cf455c7c35365826e19ec14f53638aae06aa9b0c06f053d16762ce8174a6bf430c842535da5963e1a9adc37506a94d661da80a0a6af04dc33d837b08cd4d5606a80a0a0bf06dc0dd905f032641329a9c0d522814d460588f18a69f06ac82f431f863e0dc419b534d86ee118a9a5c0c7074602629a4c07901314d1e1af8342a68b2c7458d86b316312f8608c8be102014d0e39986eaa683194c355533f86ee01ca99ec077017602aa99dd267021d4ce61b98350a66f499478c533580fa033c050533381c2043a0e8c1d1228921b6436886b00e54cc62e686aea65f038c98a532d801a0054039532b8016004c039532986be0f241f2532780ce01ac235416d807605b2190c321066d15563dd879f0aa94c961da8336a647192c3248354a643075c2b8531f837600b408f80cb19114c7604080830b4125ee215897aa1870de419c4c5f879602aa4bdc12b24310f9e01880d500e5026e1b280c1074601dc04d83e6910713c4861471991061c644bd84a9095a317a441c9510e31084e4418213263a12dc25989f0a63b084c50584b918bd084e252849d094227ba105c20b0426168298dc41b02014c66293817c886304ac215810e81db10c4076810ea62f03a471b5315826203da989c3d506a14b1606492c4a62316c41e1530f86e20f548cf530d9d12054474a530b9352264c171898ca6034c040ad815119f54c263c9879ea48f02f492352bfa5a24afa983d2f51a954c1605e8d34a60704846af53019b2a053c68452ff9c02056c68252fd8a86073297dc13108d54be606680bf1a694bde1bb8338a5eb353c1268d44a5e700bc0168dc8a5e3353c0a88d3ea5df030c0658d1293ef27dc2b089f4a5db0ed419d4e759cea353a968c01300ae0282691c03d0072348a73ac15b19ed36de1b992d08a1314246d98db70a0a36c2284ce751cce14247354e758a3e143473a4c65825a03ea153c2a702c61bd439f4c6398ce31942b08c62a5d7040444f844ca5d3038c07c52e79bc6016496046d78db602a20b7c6d702dd4b962a192488e3f449c38f52e39c1a38241d18d04a5c3006c05052df8a8a36b2969c1190201385e01f803b1b0128465088561141d384670b86650cce384270bce170cd239da966d2d31b6a4b346d952d3a5a6) (ReplayFast.packedGroup 6 0x282aa12c5ff0881508e21d843907f60d4a991d3231c59508634985cf2331507e32884ed0d5939b62778e6ca83b2a349048aa2a83713b47075419856a16829e3c5b1278d13c656f84f115f9505e1c383bea78b4cfc9e2541589261334824503587e240d29e5c3ef2795504e2d884bb28230e2c1e0540f8a7216d41c287a6a40b14e4902460d8c1a184499b540da4ca0f6a82bcee503e2415aa05c5970c2d4fc611f862527e15026312868b280f0fbc9e754058722122aa01c57f0f794fc61f793f0a80311549ffc64b24894ff624e91fca74b12749d253fb821e09ea9fcc6490ab14fde221840ca7eb0e043d3505d8b5616f482e53f38b7a1e9a9f8c64517754f76893878107e204f49ee53ef8abe09fa9f6c4e314e11c1602280470ab906860d087050dd1490631c92409b970fc46e553eba24208820b7c0790186053c0b753e9805e103a9e7c539279d4f9e8ab80f8a7cb0e44270848a8a8f16a42a3440988121dbc3d953e387f2185a9f0c4df25254f7e2da87a8a7bb11dc2c082a8a3df0fbc8f753db86720ef29dfc13d277d4f6687683a31de54f5e3a093bea7ab4f249e9c73b08ee15f43de53d1827a2c4a9e7c6410f794f362e3864f0ab54f2e223840ca7931a443c2878b0f7a46ec2bf82ac866f0ddc19b53bf89364efa7c8cf911f29372e1c2847685f7173c17d8dcaa54b138c9524023803e008c0a253c7870e0f029e2c1cf029945262d89148a41318e490453c18a724f020fcc0970b5e07e29e1c38107593e467c884071f254606951918105810ede303848e87630ec41db85a08ec70be43b153c1833e14429dfc3f1070611da9ded31d01414eee9428146a773035c05253b78b0a4ed62c983ba8d9b1b347c553b38c92156a842c2f5210945f600f917ca763008c07c53afa63a382a9d6c0530ed20f927a3cfab1ec2057474b46cd9e8e054c7ad436d86da1b3295dc1c90351463e23392bb231d4eae10e821b0ba244829d4c12b021d0236046807f07814e9e25a849f18f14e961f88476a7471854159848c9c67087471982249c6f455471b8440a743091c94782c2a73f119c095813704ed4e760d482768eef4a8c8c082c28843191429c83410aaa1ecc131877708414e6e2d885c3070e25741ec92651ae60efa9ccc07f01454e5e2af82270bbd0e5e1cb802687ff0ffc1ca8486a72b170c27083dca727169c29b818f03b60b4c3d4870722214e4632386aa8e57067c395938f8ac21cda9c6c37506a14a161fc9284a51f0074010814688eb0e0c25084749d8b025c1698ec48103028c040928ea4df08f4163926ea71718ac39e873b014e1c842a48667049d247648e81ac8aab14e42aa526d8ada49b29c2c3770679045e0908116a2bb18dc8ae4327808e0c9a8e4c6252391355e0308d56a4b7075c92d42678c86099a8eec4a523b940d63149034a6df08fc9c2536986c24dba62fc0c118bd3fee1ca8ffaa57f00c495f536586ee119a459c0cd11654cce1ba9368a4570494999521d83ae4d92468c5b511a11f4632b922a8f9712dc90e426b825209aa2a9c63b0aa51f0e32587d08d9f18ec36747b5838e1f0a3d0c64d0f411c5e34887b48daf02fc11486d70e2d1f1e32987ca838b07143e35389825a378a9c3c37725a9467e1b8919e802f162400b4e0786e2381a9c2c1dd05c20a929c1c6471c4d1d063a082aaa6ff4494350537d8cae15729bdc37b08d51fae0e987ea8a231eec393826486631444198537986f215c29bac5d122d14dbe20b83c9068513ce01d811d09e54da62ab8352a6cf162c1ee5363a6d603da9afc0d71bbd4d660699168a69f1d841f25349826a05f2515c67b0635289e38d86fc9417040c5138a0b095228aa99fc08d0116168299bc5c3070e16c42d0471f8e3e09423a5c4010282009a198c365080e0e843a58330a64b194438753238b620e1c4ae820b84164c6e069893aa39312cc8e443a987020ea2989c5ff0c0e1a02930c4390c961f3c21b4223960e2ba426b8b128437088c2ca821aa49f139c2748adaa0bf417c848d09115dd453e245848d07f213ea848d05f210e12dc58d508b8aca1a12843d05f133d32ae12082e919554216120914ea0bf417c25484ab134d420e0689120a0bf2bdc2588998a09b0fe42768486a03308c48e040e7825a03dc6f180e709193fee00f802307fe0514246449781aa377a081c1030926126424b8a149fa7289c6518ecd896e333a6fcc5b103aa43fc1dd4cab852a09ea5f0cbe1141a12cc4f94be1897212dc6304747a2820ef235fc6070bfe19f20b6c3410ac21dd2081c103146212745064103894a127c65540cfa3561df4227400180023f4c0708f868003000403680711bee37e406784130206046c08e8f872106422c92e84668207033c209800100da01c4011816d2116119c35f81032646421c20e908f063614a48ea4103820637dc6fc874726cd1b3636685628e8f000403680fd0bfe180407d80f28d7f033c209800100e201b40b6908b08ce01a400a800d2259073e078924e82db05b40678419211e106c8438023000201c4209835121120dac9898f19078e4e0c01d80fd20be037491f86df0dce13cc07f802d209a073c0e28d3c868b02ec76640cf819e40646328f8682ff0c749a340cf819e05b67fd810381c63e1a067c0cf211103960bf81a0819f00ec08c80dd25a61ba406786e516ae)) (q (ReplayFast.packedGroup 6 0x187411f8289031e49bc163824f0e75449609e86910c3e0fc49e44b678b620dec1bb93b523451c5ea1e84db224915f638b857d059a1acc52f457d8afa1c5e35989a68afb1acca2d8b670e7e1b1439d871715ee127c09e945d07e215f238bc6b30d6e507c15087171949517635b941f0c7208fc34882a10c3e1c5c1f887bca8b71acc35b941f054211b438b8af6a35318743108bcc8f631ec433291a8a8930d3c22051df8b86468a5b3c2e123be4dbc09e8b66a87b16e426d86a0a85b16e426e86a0a83f0a8416d52238c3e08fc91147178d661c5aa0ed3d306354ff61648a92a7a701a4033829e8e2f4f4c52f82590d3a1c5c17e82e10d1a2c144d38a7b0ed60b3470c471794be187c4d3871727bb16c442d53d3a7a6197c52f861f250a269c38bc2cd15aa1c5c59153d585fa0c4a8adc31b22b60c529e9c6b31621156629c92510e6d0d2e2b386550b7e0d2c2ac522584620bf2204c537065e1022668c6550875312e09281108cbf197c0b68aa2989350b4a0d4717a1b60774a23873c82db05b49128c4b0e2d1c7e1c394488e2f05b430f82dd0c7248946248cd105e6267c55c823f0d2218e40b682dd0c3e29cc38b828905921c7c3e24cd1989e28cc6688691047e0fc409e93c9893e4f249e9945aa5bb187c96e53cb83be32ea984c5a519753126912816d1892312e1768b1c989305b462582f30b82506c4cf8c490d1605b416e8ab914e62c5457e85370ed531260b682dd19b631345d68cc50a6e1a443b54bd79892338a38bc23f17ae2e041f8813d093e4f5438b5223851246e616482508ed7077c11f86390c3e0fbc3de873b0e2e0a940ac876aa2874e3c98491429d9b170c99143b789de0e441db8e6c99770a948dc869a96c714dc93f424f8e42093a50dc0971d2905b60b68a1a8f67187c9e5416d963605b4625843f287a4ff462592231d9a1a2c162865f0c3e4c9465d8b630fb21db43d985392839488e9fe82c5189613b491187d927ba2d8e34586390c3e1a6ca0f8573168e2d8c11d876aa447187c3908a8d0512488aa1ed1bd18954ff658d816d1896486c37c943d0276132458493fd0d8a267c3ee87cb14ad50f658d816d1896486c37c847d27ba1c3c3048a57133e0b64a1e541fa3ce1f2c4e453dd896e267a0e9c1d322a14b76144823b05ae0942948c13302f948963598b1aa40300dc01883c2a2bb48943ec50db859a4dba857c5610e5316a4a264265833e1cec39482648b03127c2c042098abe082265dc3f107de32ea724c7e70d41331e11b91c2988b00840a24c1d87e22c22566c3f909d64a4488a416d82da286e32f8aa282e70e148ae416d82da2ae416f823f02e6286c348861f08ca2c248de932507e22c6c5668afc88e31f643e987bd0f0211c2566c4c909ea29cc58b823123ca38b43c290af159905ce32f8c45183905c60b8804f02e5286e32f8aa3198e286c30f8691047e11948de84c909de2c5c57e8adf07de10862da8420998f197c60e8a1b05c2338c66383ef05c208fc31c861f0d2239243ec87bd0a6e3372724ca330f962db250dcb1b283e197c50d8c4585c22c7260dcc45189918d61fc848f1836380a0b6c65f0c6a05b46258aa31636507c4cf84b705a24fc457e4c1d94363072621c6391885312e58d8c498d662c72621c19f0e6e199c1324c378e721b0490082a492cf1c5c4b3873698370e2c2634b4f896e0b449f8416d8c6a2d3c6258c1b189e507c62183ef088e119426484ef186e16d40b68c4898371acc6264b4f989a46f4622421b8436072c0f04a1b8d66307a31accd9169e2ae476684c11c92197c30f8635183a333c518863907e204f43de93c90e764b7231acecd0cbe187c35986351466307c66882d107e2490231acecd0c3e19748de863516120fc492082d1264a118486d8a1a8c6b197c30f8c1313ba306c1f882d10c6931163598c4e969f197c32e8c451d9a2d3c11f8c4d0d66313c99284611886436e22390da969f30744ee8bef05a24f743e987cb169d516e09e92dda5ba0ab2622cc45047e304aa2cd2e901f2092415e51438c3e450a948c655069e4a4498b8440a8af072c0d654558b521b52a29c7bd0d8a15f62be8476a8a304b40be535580fe4d52a27c23d289b063c905872304a9512e2238f9ea893170ca068d730775511e05388fb1f664e5c0fc5445a67e05123b5c61f07de111c3c7876aa71716a411e82c724de063c9c55403a24e1e4232fcb1b0d66500c32f54438b7a0e043d4465f8d66197c58e47b9859e1ee4897465f8ca6197aa01c2f116394fce1c293f28f5f12741f8868b27fa44c43c294030555197e3878b1c8b030fc430f823d027a0b2432f84770b0215f43d782aaa88308c410d50db89823b3486d543f8fb21db4206439787fe0e5c24353df8a724f7aa1ec2bd25d23e82a1dc4d915f950e616b8fa09987421495781a88f67187c9e58cc28cbf08f430f87850f161b143b687212376103412882ab0cbe15fc3d9515d86824572a04d4090fb150de06880b0a86b194c178870ea85b164ca165433a7721772a18c4ed250150be4f9832f145d1ee68dc87b8a85b0fe4276848ea8572f8463d84b5146141368268593283546361a786550b9246328c5c5390b6e067c8c54bd9865e2f62a14c4db20915036a0693c6a5874b0c57e5125a24a4112a13cb1d1612136c56f51998b8a4662766c1031d9a) (ReplayFast.packedGroup 6 0x129409e869b0bce0aaa389c5370d220774a2a455b8a6e169c1c086d4864b15742ad83252719081e16f88a5033e1c4c103501f83ae0a7a0f3c24703ce0b0a76aced5029e407a12bc62705a61f2c3ec872104ad371e0c78dc6a2e316d48b842558c5a0952a41c4b90b5645d2a40c07f004d4f8e34a93e28b970bc42e5547f956a023454f547d811a2aaaa3bcab7011a2a82a3ac2d1096232ea239c5f508e551ce2588a0aa5470adc951546986ea0d4a9d3c537274d331e1c585b10bba331c1df43a98b4e1c9c25383a8a89316c4a23c38b09760eeaa16c58b0bad505e2cf83baa8034c748a0441f8c6e107a3cecc570f3a30ba9f9c58b0b26175a9ecc2f1237930fe1718a7a981330fc2be8c08a7af170c1ec4c3b83f603140fb4c05987615f460253c1894e12ac4fd53bf8896197a397c12101961cba9d3c5a91c994e861a683d8a4ef0e449ca43a9a4ee0ea2908c7cb24221f6a9bfd08d1e4a080483b524f891e149c2464b97898a14b25c5cb8b05c22e5a908c2d9288d319e9088a130972319a3e8d449069e46fc3e8810b071d49060ef93f2a44723c424e9132a26b12941689134a42715c42ef449b87e20cbc24d840e917f22fc82945ed8d1a16e41c087a70e7a1fa42f682a499931114664505d89724172908c4b3096e27e2905c4b30e4e134434d51fba73613128fbc391091d47b61c5848ea3c317542d05199805e10428a4c5c124e92e762d88b9ca06b12ec88e47c189b24dfc3e04c5198a240d461951258fc222123aec7ad0f0e1d741c1832f0b4e484c81a51038b9a0f62872c3d91ff70dcc1aa4fb3894a31b2381c2950c9a1a0204ec09d01b51b9e11d862d0f75001e3738703000d39c6089810d0c96499a6aec2490585325664a87369aaf006c9084c7185a60cea636c3f709ae4112621c4d723d92e862d885dc973b1a5c8cc44f1a49e13c250fc1e72741287634a9148937301646ab48858c7a50b23e6c62923f51e5626f94008ed716c4a0b47278c523eca2c0c5a924150cee2d4920b031e22120b6c5b10bb1023630f858102da1ae432f879d09c60cec3b584b705a251a404685ab0d361f4c89388a508ca0b749f88a6e811b187c046858102da1ae432f879d06761dac25b82d128d2138c8db823f08ca0b7461b93f10e4e1e7c6368c4317391dae0b687cd09661dac3ce85810d72197c271833b236e18e411f86910f2a287c4dc914314391dae3ce858102da1ae4a34865e86771e740b686b928be197a0b6c79d0b021704a0d808d0cba0a844d3910309c605b42638461089612ac7fd8e71067643945d08c71237a0b743b5832f164531c604685810f3a440c27184c70cba1704a0d846102da112c4d384ab05423fec19d90e51aba2e86179823110b64af499a93d915a91dae046869117421dac6385103811a1e748db91011abb2b545afcb231652450c53d479587de1e52491c5a707511e762be94750f3a51dc59286c314c11ebe4918f6c8f3b02343d74265847e099445245818f3a16040468a8b15962c2c3618a548f3b26742c0c23f0c72440c30f8d5d16be1e7404686390c3e0fc424f823f224a0b7c16e91bd027a1a442c091e10d5e13248fe8785240a2b428f0c5cf16f9440e31c83f10f9a126c348823f0f2b1e544d04d5d87e21e7430f8639047e1a446ae849b0f2a268489293bf05ba1e1490291bd163d357604687cd059a29323e6c08d13291e76a3f861f0afa18e411f879d07e202342be8639047e1a443e6849b0f2a28e416482cd16951e763ce89a916bf0fc4348813d277e47849eb479d87e2023430f857d0c7208fc3488b5f13fa07749d3813d0f391f365af82cd13f91ec611883128f5f15f456b47958c3e14dc204832f0b4e1ec2046d1f728e61e5435c82cb0cbe1ebc046945f096e49022b9c3f1093a11c434d85730aea1ef43c291028f2b51cc2e0879523ee0a2430f8639134e2c44911941b0e4a2c143e684470cda157c8d14795a8e635742d894730b821a448fb86390b020fc423682890c3e05b422593c128fa263416f85d71316157c3ca547d9b9a08c43289478a78308fc34891b7220211944d193c113191e5693787950cd94f0616e93c0a8e715f49ee947128e651f435c865f23ee0b2c2be947f28ea4a1425b93f1160d51fe2be8b12a8fb15f4598547b87820ef492a83892186468a8fbca930d72197ca3b87af011a12dc16891f7151551e671684f4a8ef15f454a52a58a6e2c8a920d2a523ef187c271906d07da181c8fb9240a54b2bec9f893dd05be29c2046c7af133a0e2c95284bb0b8216c404683c11c1617723d7c61f0c7208fca3b82d1027a44943d782dd09921192a3bc61f07e212749ee898d13160b7c1679240a8eb15f44d454738afa18e411f89a9224a4f74a38c2df14f9357630f8639047e1a441f8945f134e04f424f912505ba0b7c58291bd14f62ca488093cf09923572a29c2df27e115fe3c2878b0f7a46ec2bf82aa8f3b1e7439d94530e7d37e62d885d71bf21772a37c4e320d951b61638b7aa8d7157ca33546989c64402a33c5c1234551962af85de87530cbc1d45377a32e4dda1d4c3e30751518e2538c80a8c31a4c32886170882455409592670219229611f88a4a8bf139c940545d83be0a92a24c6552891327e2248c9ea8b7170c1ed53f589d602c29e4c5ab0b4a27d2975c11d25d54ed62d593f4849f)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0ce85990c26081c19d84151bc2375c4a98ddd06360b040ce8dd90c0a17f424b8d0103e6351c99786811bde19a45bc4953833a37640df854305620c0c6c781971b4636f408f92f30a86065c6de802d1b4615040a9814f1a8e37c4680923725da49946f78dd11bca348c1b392c4882b0cec103853f0a86067c673841512a60ac41818be7147a065c5ba818f1b7e36846c68201029e34849328cfe92a714fc0fe819d0b32184c18d82c119de4a9c51e89531bee080469649538a7e2e6a19dc20703fa067408b86050b32184c29f85fd12ea0cec0cf841506020c241608cef147a2e3412f8b7112a61a0498b8d7717370b645ba4b8d9b4a4bfc9608d4a96e314fc1448be692eb14fc2a18117035e37841808ddd033a376497e942d1b79081e103853f0a86045c0fe81af12ea37840fe811705f9105629f8ce70a862f9c5ba81971b8d081e20a823f040e0b14a2e873d0f461cdc5b84207833a0a8408b81fd040e4f524bfc62312fd081e20a81df054214fc2a1811703fa06bc11392fd16e216dc0cf8207171a36f25b8c53f19ce2dd4a398be696db3814727866923a60dec7234a339c02390433491d306f638c24bfc5a528e9105629f8543022e07f40d7819d0c0a163c2c385fd0abe19fc2ec8b71082a37646f08667060237741678cf0882b18142fe819d0abe19fc0fe81170a7e254c046841492eb2af40cf8b9a8f3b1e7465c495399da30b40cf8bb4833b0674a504927924e39723fac7f51b5d249e737854f1bd51fd66d1854f1b751fbe29f854325691aee29f854106aa13ac1a944f389e6285c52184a9146513ce2798cad096e338a279c4b1095632e220ac53f196632c219dc8ed12fe067c45642618c5252d20cec33b09fe31ac33d865d0a7e045c2a181d70356157c2c394ad033a0a7411b926c833b045c302858f0b2e184429f80430082011c3fa88ed12ea25fc1ed843d124e254c1a08cf31cba379c6998e5f1b020dac0ce80c1082a13cc13087ef0c461aea19dd49f0b1e31fc2cc853f022e150c0eb81ab043a338460f8cdd0abe0a0c309830b17ba0aec5b6823b0c56338c5b7833a99c331fc635867b19c20c1c9674ce18a7e045c2a181d70356163c2cc8231043931fe29f81170a86075c0d5949f25b631fc08b853f19c233745d78c1f17ba067c6de818f16d9527e2af8283022e527c66e8c1f17ba338c5b6823b0c560b5419d549f98d60c1c33d92cea6c3075c30285fd032252b26e8cdef0a42368a63fcc6b25b619ec2cc8613259e0c3415d8c7f171a373c28e8dd098ff38c428e8e2a98d714fc0eb811726c215c2600cc0118d631fc0468c3496bb0b445ae549d8e1a07eaa39c581280649baa34c0d726f34cac8a052f3a8e6274a973c37b23a54b966a08d3f829e34fa8e9c1d529092dc629f94a516e135966e78cff074637220facd0d074a394a08bd49f03ea075c2c785990b0e14fc14a857126f24b94035837506f64bcc8a6920f1aca2dbc6e28e2b1c62389401f885b0bba4d9c1888ddd1b5206cc08b83c7079602d4696514d8b1e161c8e94d65a93e2fb49728599241e52720fad4a31aca527c0fa8d1b8b1e161c8a641f5a93e528c2cc86131c824b946ea81f525ce0b045c6cb6f28d22fb25b7cb8d05aa0b3c5e341f5a946527c9728dd51c82166468d81f516f62d2c9078b6ea6f314fc0eb93789a13342471083a31c5552d62d2920aa967072c0d454b186f65212a4fd49f296252b2a4ed49d18ad52c63028613295e0c2413c549fa93e52c416d82e9063152c63028613060209e4a57c53f0a8608d411881a88f130bbc3c4549f8636492ca57949f152952be2a181cd295b163c2c385dca95718142fe8680885f14fc2a0842f06a952a625484ad18d5529e2c785870bb152965bc856116e932ce6598561196d528e2af94a18b1e161c2eb524b8c0a184c29f854304f61ed492552dfa5be3682a4fcdb9260d5276a348b7b058e3712a39c9af031e28e2a34cceb031e2deaa16c24d15294d9e0e58d78a2bb14fc2a094689ba7374c2a28e5697af2f5c58c50ed8cb20bdca475039a2ba2242652cca50a4614848764ca5a07a147481c4a0ba8e6040c50584ab194948e632f8b18834700940d18352a34f16149b3515d80c2017c019803500ca207c465911b239924c632f89309037206c16988c8a1f30b5416c87fea1d748e42624f31a2ba1a6a71bc56d0ade01ca49cd0f11e620f2c87547cd8b86011c02090148dbb171c32787048cc7170ca16466186e60f62210c2f309d243e21fac56527f10fce1f9866308410fce2da83410eea198421041d1806a07420c6c6091c6d058e25d83bc81571b740554093a9061f7437a8167012602540b187d90eda1f6c05386250b560cbc90587cd234e10440de836f031a0fcc1fa8121127147ae07091eaa6a3011c9a852018b3e1634900549b95520b9453c4923894e248a445c88b22e152660949218a02b0e1c1ed473f8b6e081a2bac73f0aea4052a4bc7810be24112a4ac5ad05b21a6aa49c1db2221524617093f0a91f139c356548da7a60c628d6c0af22d246b2a45c6b516311c4e3af8712a9130bcc3c451718c8245c2a05c6952816123aa43c63b0d4109963218264a3670fc48d943af8be2178c2f485f317750eae1d785750755521629f8570a8ab1f6c0538580a71b0b3c9b745e7859e16b40ee873f0fba) (ReplayFast.packedGroup 6 0x23b203ec2851cae01046aa8b711b2e11bc2c3859707761844246933503ea27c203ace53008235545b88d9708da0a1472b809109fe00cc070843122f2396403a807d1a1a07d40ab80c701321b643b493291ca20dcc217459d8d662c3a0b8c6f702e111b61428c6b0a6a0242142cd551b7216746cb809108da36b42958e550a4e39641428d7f023a1a0c376877f0bb60c1c704459d88da36b49c48d5488db11b4048859d0a4a394c06586d70bb638249658d548bb73954729836b012213fc6aa858f0b0e19a42278db91afe176c2eb46d7812213fc3bd92b68b3b39642ce816b0a6602422cec46d012213fc6aa93151ca62e6c065859c88db2f746aa41d38c0a18440218047087904fe02091f28123355409f8dad025a02445f386d70b1e165c0be919701a21aec72983db1a6239441e58996827f04fc72a86d71ca6147c4cf413f81222f9c4a8847d1b2e1b5c6aa81311b7235fc08c813f1a6211b40e9846288db11b420984eb0dde493403c8d0c83a7074c2c78587118504fe6aa8951262a03740488db71ca22f9c23e8d970dae11b403d813f0de21b8462f8e5292a3395c4a88dad0a361b5c4cf495192a2355236bcd550dae36b40968adf01aa05f256fc09117ce2b7c23e8d971aaa1b5c6d681d31a1a05547109237061a52aa56fcd550dae36b44a8cbe70b2e039a36bcbe71aaa165c30885870dae395c24683bb02ba038c95f8d0c8daf394c5f380911aaa11f46cb92d70dae48dc72a46d783a63554221836b1a522e0c09080df0bb62e3444f92d28bb714fc2a0841308364d6c72841d398fe36b40e992d716310df610186d683a7328c7288be70122355456f81d325f64c54035846100364fd20e9ce551946394456f80411aaa163c2c389511cb60df42ed866b01a6074c704495198fe36b4729851f1946394456f8c7f1b5a2bf408b89511ca601046aa8b711b2e05440a78e211a1a453496d924d1c1237241e3931e99472f9c048858f0b0e1aec1ba85d695bf34c42c78597067e0f6c7298afd012213ec2098c7f1b5a2f9c1e58adf1aaa146472b8db908fa35fc9238d9698ff35542c785870a7e04b40be919723aa03642b885da95fb18142c785870d562bf46d683090bb92bf60488be709da13bc6518c7f25ae2bf2651c53f25ae2c5a63fc53f0a820d647288c7f1aaa48ac6bf841b06823954570813108d215841bd8e5a98ff2c9c581834115c92f9e5f385970b0e130472b83bb092931de32f8aee92a31adc3598a30892b254424a49f78a7e27da218c0e108612f9e5f392d71b5a31ae6328d549853450400d925e97cf355430285fd19464b2c32f8b19246e1a0237dc4af096231da25fc3bb266902460488d971cb212fc72b846f0b2e18442438b090a02394a048c5970c2212fc2438d550122343445892c08123355428280910b2e161c25f83c31a62395c72c858f1ca60f740fa8501079a3162282c04116e112fe37d8e531cb2355430286110c2617f428685051b5a395499784be8df7355437d8dad17ce4e246cb4be79aaa181430886130bfa04ec25fd40b097d1a0e06f8683020112fe2cb858724be12fc00d83bf23b2450237dcd550df62f7608c8b839b7235fa37dce591ca6032c6aa81750dee1bec371877b1706395498a8b9b9aaa03740708d7f0d064b4a5c1ce5306d62e0c5c6c44d277e113a5c1ce591aaa104c341922b1afd2dd62a18541006252025b6c1c7041e35e2476d3351a190a1629382848d63033411442859cb2390c302858f05091a0e209853f0a82106420e8e551ff6394220ac1d501b2161c9369484867701f470542858d621a7c08b42098b1e161ca57841526ce17620cec2950fdd065e5928125952a063c5304117824a0cec0cb8b2505ba067408b8a95158651c44768a61031e082414241978a86184c09282dd0b32065c161833b033a045c30285fd152a2c94530818f1b820a1412e82890abe35ac59793170d0528ce0208045044923b62c785990a7e44fc97e821c850b37046ea825b050a36f2456c6050bfa19fc34081311c6d0cee08b8aac840f0efc2634125a95a04940ce8117040e0c0419d8b6d18590cee0928207061e0c046d5811711d623b40ce86050bfa19fc34081d5046e391444c8523183d081e08b88eb11da067430285430bfa081c33f868103aa15b411b8073032a04c49838bbc840f045c617853f1852309c0ce8c2d0ac228cc5a982d5177904960ce8207024a0cec456830116da08c45da4b6d9c0a199c5b648ad822e0cec51e8125040e067430285fd16ea22b445583011c0a378433f825f0ada471460c8d7a96eb08c419d4a3d8a7e150c0e381aa86770cec08b8a3d06760bac16d8124947b082451e4b718066150c2a0808501c6009a5b7d3d1135128f62c78599043a0a1472742098b0e08224ddc1dd19751e5e89387968677081c53e42858a7e150c10cc1cb03550496103833b1376386c54a819d1c02045c29f8543050a04946ee81ab035e086489e913f00da34b46fb9307147a378c6ca4a3d80f61b5a092c19d1c020a2408b854304be35dc51e810d00da04940ca92f4947b067470086050a8617f407092f525b6065472080710a9e38942178683165d26ee1038613137646d44ba49bb976e2e0c16b89ba92eb2dbc62b946d17d9254e6c78d6704be364220ac58710b50cee29f8b2a840f14fc2a1811703fa)) (q (ReplayFast.packedGroup 6 0xfc438b48c9847e32ea454d1e709a24432444c5af236121ae42882310aca177a42fc6490aca19f242bc5911111214617d88650d66217a426c033006e23bc0198031110e204c424c0971d4120f6197818f20b50d3e1a78570906720cc35986b712c920ce58c86b51305209e29b88a888eb16ac23a48018a4a1aa217dc2fb226e1d4a3f8c55f28e51d4e032806300c2017c43643319922410a17dc753128a261419882fb0fe22414465823d11960b1430f8973112216a4857944d27de25f23f8c75300c640e23c7ce951ebe053c7a547578ca249123a9c3311086217c41987c9011a20ba282c34122cd0cc6435919110d60cc417c81e30b9e018402f806300ca46f4357913b0a0a0892383c8e711920a244c1450580be0034005922909de02c2198c5cf242d0bee4758945130a023448242f58b5a26ea13fd2bd10b508360ee8ccc82cf14dc3d487071999058e31490f680230cc403984c905f64cac996820d10da1a340b385d10722210c3a9810f1092134c31e83ef10a2058c41c8857002209fc4154011802213241aa83d884ff14dc282865704fe06942af87270f221e3c11c823d05020bd4419475390861fc40149115223204ec2488865104e058c41c87f9028a4214162882b0126215a0b3c83d1086219428284d510a213744249285107212cc2d587532466421409d82c50ff21a6c3ee86f50966059c04b88228ea7135442884dd109220cc9428839006600c43fc82d110460b6c50d4163806200dc0b146ef852a0c622acc6b3127d083626482fb066201cc426820d10da133c26d8851107a46549ee82310bbe2e5c22a85708a0b18b4415433189920bec198886c86870114020859f0b260892198c3310686105642584dd107d0d0e02380430992196422083f9107e136c4274331808e0104142c4c907bd0836436884d09b2212209fd333041a155c01281a88113022405b4103a4722832079c6430ab1025626391ed0981014650581031fa5013e04a804f01720d0c142813f066201d419586110b32184c2c38051266a03cc9488307061a511c15d8148850b01d419585970b0e0eec918413f8686025409f82850a4e0f5618483598c0a163c35481171aa61a7c6b14285812a02e40be80950b1e161c0378135050a175a09fc04f24ca04fa1a1c095009e02e46144331862204fe97c8d27018237ea04ac33b009e36c406092651a3d014601885430a8204fa027c09500a2013c06280bb018e0cec6d88d831a6a37ec5b68deb06223834925825f1c1a399c30285fd0bb61a0408b8669291630aa04ac09506e6013c06380c51bf602ec69a8041067636c409a858f0b0e10542eb4095809e02ec0638d3500820cec6d88135018a37ec188809506f6105204ac04f018a031c6fd80bb1a6a2db4493804f018e03146fd80bb1a6a2db46f58d8300ea0cac2cb8587077e14fc706924b04be2fec04a89de80a3013c02880c5018e0cec302858f1b6237ec2948e6b0d52045c34f83091c890146302858f0c22161c028843d087613948ae85d680a30cc427f804f0176031c19d80750656163c2cb8587077e36c46c18e5d1a6a399c20d83430a4e39ac1ec80508687399c03a8e69074e101c62e405180a202e437791211b310cc627f804f0176031c02880750656165c2c3853f0a820d641df8d831a6a399c1ea8e6b0dde36642828d5a809f344c0608cf5009e3444198834309fe01442c785870a7e150468980cd1a061d4c1b9835508aa474c2eb475380ea0cac2cb8587077e346467c86050c22345421d86ef19f6141467b46ef883201d406f92eb15fe0cbc5644343867633f403a832b0b2e161c6db85271a2a0f0c68b8d130742101c5634331809e34441988d19067633f429f8541232e0d4c1ea83428663013c688833b19fa02e4302861109920cc49a4843a86631814309860b0a7e17f48cb8326809f33dc67c833b19fa013c20e841b1a3234542948331068733d40608d128663104c19d8cfd0172165c30885051a261bbc066848d1a06176c27b404f80ea0c7467c832b0b2e161c1df8d13018233d42828cfb01be013c68c83c90685013e0608cf5019a340c5b68d01067633f467c804f017201d43778d1706620e8468a852906223414925851704be2fe2377c12d26310cee19d92ee8dd31d5c969433b90020cec3774343809e01441a181008343068407f43438dd21d4c1a148018192032c6fd436386c646aa142c6050bfa0a123f7c6f104da385a3bdc1d721fd1bde09081191b091bc601f803d1bcd11b62368e608ddf032c98245619952158465346ed8cbe2f2a370c9db0afa27aa36cc51d16311b5e093817c8d070c44a5645db8c0a163c18486aa897f4c1c400446f878e1354a13426d84da1fba236ce730836361a218c2cf0d3510be1f7840e850b1a040fac58f0b0e474c2ee41719286240c492407d80fa39ac1e58e6282df36240b78417083236020b7ce5f083a361204cc1272431024602180e916e901d603a92d506f2528203ec3cd079e397203ac46d00ea365c9978d5480eb01d4698846d050a395c04884ff00fa14a46db8dad1ca639440a98c5f0db605c203ec28518d614c4048407588da0a1472b809109fe35540208b711b2e01d46bf807d1cb214a46d68119013234340fa816e8133161c1428597097d01f603e82850b0e165c1dd80411aaa2dc46cb8e5702ae) (ReplayFast.packedGroup 6 0x50d444a40298ea620ac02a85b10b0a07dc01880290dfe261c44792ad058e240237fc1f7118a0b5443b92ad112100c6018803503ee50d44488973123e063c762881e805301542d88011001e018c0d385910052239c44a887511be233c47082118d16076c2db82108053018c008800f034e164401a8029114e223c4b78979033e1bfa014c23b00c6004400781a70b2201542c28037006a07dc3458029112221bc42b8887255a067c38590470a8a41c2014c0630022003c0d380550b0a07dc030805f006200d403287a7239a00a445192ad033e23e4764904703e2160a3d3c035031e00cc7ba4753806a07dc0088061001a003c0318753130a231c4468983286a0b540d3829f11ca25b40c7810d11fd1d4e3a9882a8eb3063c47f475380c601843a99435053e00cc032875928be119c3d387a905123e323d4c03311a6512c46a47a78f4e206c44747a785aa252a3acc9310d720184032846b00c60a7c019870712824efc7c9475383ee1d4a39fc73f0a3a14847b3473f9f6a1bd62918f688ddf50d414f45fb9262258a2c1c1df0e7d156631591fe8aab248c3ac94148a93067c8b844718b86138494341f783ee21920b3c6d302ce1d3c11383f5a8ca16021cfc49f28510e6e1d2909684230b542d58537073507de10885ab03ee1a34008889d117216ec49b853710fa076c16a839b831e0e7c886839b23ce1f6c47d83f50f4d0e6e1cd83a7293a160a1cfc2d50b561e443cd874f0f521c343ec81fb073e479a1fac39d03f50bee2df83f4842307dc2ac81f700aa16c448541f78d6a0bec2aa801100c2017c007806300ca07dc25985490c9a0a541088887114623044b091e70fa6449c20488f904821e842fd81a908aa422a108c55503ee1524312869d0022018402f806300ca0844238832f052a193425980550b461894008816910de252c34d920b0fb21f4c2af876d224e02cc3428601088611548e485fb081223d22fdc061001a0ba49fd454991be21d40b488ae842308440b485fa88e31ec444941f78d6a155402a85b10b4616342c586250022233c48b8471113622d448981db05aa063c37789090dea244424e912f0fb6029c47d8549272e07da37ac01100be002c05793948ddf22d40c782d5006600d4377891111de1bd416d869f05d23dda37ac033006a200c47784b71ef63df416d847d235d1bbe31284db244515563128031006e1acc41988c70aaa246c3b594491242256440c84db05ae22342d692228aab25b40b4888c88130b8c90342fb85f61acc01b84091066231c4469449123612cc377896c88131ad417d80630022003c12c81a700c2003402a85b1021a1024443802912be245c4608795096608ec4a4940923cd102602a85b10d6a0bec31f86250d1a14dc2048471122622d416a87950476063c48792351259102617d86b50dea16ec31f869d0d1a12cc1978409042222a42fd4409865e12cc0318011001e09640d38625006e1e543fc823b115221fc42b83ef033e1554204841b1f951fe6031862500c2017c03287b190e2076c90887fe8deb004401b88a12892228c44d832f10de12cc454889288e316c443d42fb80c2017c03180650d660bec45e895900aa25542d8891102d2220217dc2fb047620aa17dc3f10d6618fc312868d00220bec44988c70b76015446085a30b6214dc45a88710706076c93f42fb893a0fc4359862505f6479c446849d23ce018c008800f04b2069c019803700aa16c443d886f10ae221c197819f1f050bee0318011001e09640d3863f0d1a1f6423891e5104e136c26c80291242253c8c68976805316444b440118dea1ff4421801100521fe43d6878505f61ec431f83f10d1a221c43888238476209a3fec84310ca004401487f912b61fca3fcc2fb10ca210c00880290f6218fc312868d10f622d411d82d50ae51ec6014801110ca210c3d888cf115e1fcc16a88748f6300a4008886510861ec441c87f3893a18942d591330f591ec6428829505de0b143d8401180c6018402f806500222194421802907e21274411882f05f618fc42188650c4a1a34415823b23ce1f6441391e510d625a2014c8650052210c030805f00c60194488888112aa12cc19788a911791bd648288508ddf0cbc454440f84620bbc3774169865e12cc4544029908621943128851006600c4014803702d21ff425b87f310e20b5c44385a500aa45d42c585b10fb221ec3b6832f109a024c2078e99098e04ec0a783ed249e3d8a0b4c7f910ca210c030805f00c60194481818f124e43e4259912f0fba1bd44a1892502d605a44094943806600c474a81f104623e1a493c85100aa16c448b492590ca0b6c17582c50ff2240c0c785ad108612cc42188650c4a2144118831905060a54798823b11bd240e421885100c2017c0198031006e018c03288c10ffe01542d888b5065e025c74c47f98ff200cc006800b006a240c49281451e85249601980351086219425b8f7b00623a3442882fb02aa053c7ba8f5706063ddc34f8f7d0a4e2492481c033006a210c43284b71ef600c4746885103c60bac481919b05863d0c3008609029e3d5c18686810a56249626389058b620152481c033006a0bac7bb884310ca12dc7bd806100be0034031806508fa3df4008810d1e6a208c417882b04ba095a477c033006a22d443d911b100523b631485a9289d1ca631687289197))) (q (q (ReplayFast.packedGroup 6 0x431c2879028916b142c291902e915f0b8453e48ad85c60b7c55648ab87522ce2453d2c309aa134c56d48a3803e00940f548a19142148429190d6914340cc28e903088df11bc2678adc87cf0f9c0099352913f16e435088850aee18fc606417182e2088a44ec18f2925226e5fa823b178d10d621a84451d99211e2e192b8906f05ec0bc8837112611742f0483782f605e444992a08553077c17182a8901f0bb440c48099ec2056c74b47539c6602141124233846602b43a985dc8fef0b7c00845538abe066c2a946df979e2f7c3168cae8c3b0de4191c3230671068608e844f113e018a003c3f909d618745664005836a001c36f80a9000600140d047d182624d323bec0df083204023afc2e3244d1d060f182eb04410ab611f813d05591cb671684c28e0b13fc26045778b66521a01ac49d070a00d46e585770e8119b643885dc8c3b195c2e487050fa1152e30e872d0cd913460518d5701490eb6323929e87571694268885083e716cc1a084dd0ee90126024885480970b940f940498fee169c02589810c46152c3cc876f0092203c49e40498b4e26042a587990ede1d7c31184ff005600bc49e84b30756226c024404d8c964f82025c7f710c620dc2d3854b0f321d7c1d6874f0fb21dbc31184ff005600bc42383ab1136012445b948310110126024804b009a4664227877d0eaa0fa2423c491096624a449584551083137c29648378c46169c2a587990ede203c42043ad805600bc1c184a10759203e01784b3085d1fde431883710821694311854b0f321dbc3a787d9005e203c9428847085e12dc3fb480f913a203c25b91751175227624e83f127d11346268854a913700ac01793c28a9700b401786230a951c068bb83ac81cb00b401e870101c9125624a8499199d226608e8f3e8017002c456489580164d82449c00b1c6d224600593508eef002c3bb488f80164a8a3e8c00b0fa1178600585e0911b002c8c0439780160e5a3a5c00b0e951fae00587ea910f002c6cf488180164a6a43fc00b220921f60058d4290f7002c645429780160a5a43bc00b11310646005819090eb002c8bf487180164712437c00b21f90e3e005838e90d7002c8c1440180161002432c00b2289009e005802680e7002c03947c18b761f021cdc8650736426c1d1909887370e9c1cd48659da63b441d08ece8ec3182434041f3833e1d820f7c1f303de3b1a42bcb8b05ca0b8c5f948518c463dc23b0d17122f62212280c1ad23ae072c34240ff823603fa1f2c3cd0a020f943b0933c909b1654663472f86d61cba421c13d226915ce345857290731a3c8d94011847a0042419c227294d063630a818c905f197c60447c18c7a1f02415c68f248118ae3158c708ebb124c3ae47fd8c4a488a37dc5c30ff910c62d684308933126437d446f8d3a11ba413c12726310c962c98324903f187c8f7481b89524f0224dc6290935099616f82648fab18b43ea475789da1d5a40cc651291d204e09781310d09200e99f914a8fff16c4a3d47fd870e503238fc5b10e3d1cae321872a8ff31a2c9da47d5847a46e2128c62d04a1188631092088f63002c1bd81d512ad1eb60df92c48f532fac5bc8a41223633a23d3c2d905aa274a3cbcc7716311d4e2c2858b07b51c2e42d82310b1a337a383c04700860fe4325843c88931eb493d8726888b477c1c385c30a8214fc03a935b06560f6c932876a886b002c8ef8e2d03aa170c1c3895d07b24c8c0698375228a17f43088605290a116c60c843a87af0f5c1e985a084d310ac8ed412982524efc58c8445160504a65778aeb08922bd2076c12901da09a40868113086a499a37fc0751a160e8c72246c99cca0f5c98d46898b6224622fdc00b225913361e3846f284e133458944a3806e28fc66a84a318f900de01b84b9094228a2072c1b903fe03922f2c277240609ea208c61b0c4e1f52205c99d15da12dc58842cda1aa3ca41e590d88423137457d4105836e097c1469343020907e6101820120f907de78d8f1503fe3ca2032c23b05121562031c11d0201018620885e50815017e0f1821c80ab002c03987eb03aa19fa01bc9f9094a31d201ac625093a44cc9d240338b6200c62df85670bad00a60ed82cd03f21b2445240118c4e0b2c9e5400f8b3e0efa006d26f031e1e5a005c1f700c2017c03180651056002c02a85b1001a50d44c38891239a247c0b48944801b002c02a85b10b0a20ac01481f70022018402f800f00c601940d3859105b64ab445589871122473448f821112f9002e4158029058a07dc018800b130e26144758891103e48f44a285ad04760a2425b8f30801700a4162882b0dfe00c40318061053e004400781a700ca1704176929f264a46f4302800b0bf6003401a80330922131c26085b1143a07642b885d9044e00dc45388e70e0e25bc4bc819f0d1100de8f387db0fb223ec3908ccd102625b496e88de806b24fc35c894080670194030846700c60a7c01980370c5a3e44383868b0b5a12a434d87d90d7223944a7922112ed003644786b91119002e94f8609087e0bb4006800b09c6051c161858d0b3e43ac900821310722134421403183ee50d44a28259006200a437f81f7286a22440ed881f130e0ba441582c50022018402f8033001600d403180650f961f6c47d80af239a063c6668f7704063be237fc2db005100c60fb80111156) (ReplayFast.packedGroup 6 0x503a44dc901113522be16f88ae8efb04843be42338b8a08ca108c4db042104fe0ea813e97e703545f942b381de0aca48dc91b18410eae2e1910e809b115402640938756024a625c6271e6130b6158831898572f9c0a44c2982a6053c68b4bd78846447427c43fba5ee35cc1fd84408bf317e4a12482f963220bc5eb4c218b2e163c1ee4be78d2e47e2512c25d04b63f3a245d3e51a4a122a50cc37b0cde119a504cbe715aa12d457b4a019f46057c7de48c7984243c477a83a321cd215e42b88c718aa0b7c61648c790ae2ed226eca09118e280426e8a189413289451684d7141130962a0853f0b2e163c8724c2198423bac1d08ef098430e941d390e28b0b16142c6821c98333064610815302ba3ad2610cff502ae3b0a0accc2102b23fd40af901282b305440ac9040984340bc802815321a12e366108b8d1ed605447a94b8d971a05647a04c219ebe2e347d04c1f823e04647ec49039eda240c7aa4c199dea404c0a79040981b470c1614c09a6be25f2443c8871b75252e74d815d1f611fde3fb894b1e82055c74549f193e23d9a4ddc2db03ce26ea5fdc2d127f92fe600e914097eb470c15f4bf3a5c2497a1e7c3cf21d1127e5268a9914d22b445578ad5059e160a205c40b093e129457b49df93be3dba5f7c927063103260cf8c248177032405d4be7897212dc56343cf879e3cba5efcf49029e3a4a5eecf4f1ece053c74e4321863e0c841ed41ab83561f240d4496580ea26244b2835d1cb92f5623e91ce848f091c0134bcfa6be0c625e3d42b15dd0ace03f82b302892efe4d28999132202344c949d7a37a1f244eb4b9b9526291c1678a80972f0abc9344b93898249525c5c6430ae718942b9494b8fee054c0ae8e88819303244a54b838a4605da494d09b125202fc79748db8236097c46d915e967319fc8ab9152912f2e0c25c8897170528165058a05205924a65c5909a80ab035c02a446988d204dc18c47f792523daa0fcc98d132626444d387f7131d07de0fc81f71672424a5c6c15f02a63d2a1ffc3ff22f92e2e7f490ad21023cbc56fc11b15bd003e2c6800e94374e1c5b7408f871a023a505ca0b14363b940a7900282c305640b08eaa941705440af8a0a97072b542528aca93bf277c7df4b7f9eb63e2c0ae8e90810f021c0584b71a7460b6a5b7c5870b2e0eea59cc20520c12bf623e84c2892b126424a84b9094a31ca070c0e118952b7e12f8004948301c45204acd80d6019c2334a4180da119a4a4c12b129124a67a9814f1d41249e09b829e8f1f24a43c789271e8128ce0389256924b24944c94a29a5ca33f469f8cf6943705740a98eae91df07544774a0b82b63aca502cec102aa3fca4f6ca3f13da0b2c4e741f983f207da4ffc2031e5d246e6db891a93e33a740ae8fb68e8f1d1c05049eb80d244824bec97d1ebe3a2c0b08f6a92fb25f40ad815f1d4125f67d0815d1d2925564aa897c93bf057475249db871e0f6a043c01d010e4b1a4ebc5cf03c126ee1248026930f3f5484e826320c9151682a90c90a8a42ea4c2ca4b0596297a4c1ca91157e0b1c52e414d803a05324bbc02f00563a624b4c195030625a24a8c95112ed26060df81b91ee525f6799811b1eb925e61aa910292a303244a8497792a203340628ebc805b00b40158e8c92e725cc8528fe504be41ea4b9c9731fae096c7e6497384ba098c834496f84ba098c835414d804205324b6c58d282d257e01d895e92cb00bc065896492d3150c30b496586ca26224b1c54f1841257e01e80391e05256e02281c700e5231628788c491df010447749598d5613da4a8c9510186032c76849519d6e031c80d40bb92a23c2c05d8eb6817b02f44ac80c701823a024accebd01763c3205ec0c3019602f47434957864e0f6a4aac11f02323ce24a8c0c3017a3a0a47cc8f90d41253e023837100e5252e05f80c51d010d8e01f8362929303a408849458b6246124a1c6930d2a13da4a0c5870b2e0efa49fcebf02aa3fc249ec5170a163ef20d3c1c7034d24de5df8bd505c62dfa498ca9905ca29a2495c9a5012e2972494c78f02b64c32493c1551d1500161008004820b046c0824925931a0b7c4c8492387ee4564636492189d24cc23d5c4550f55247e1bc8d73067244ac80a491b8b2e163c1ed4221803602ba045c08501160882374c41b0dd24da248bc13508c5244e4e18a05136a275c31687ac92230fbc48841638abe058a488c4b502c51eee1a087bb0ee2459a487c18f1ef5242e29b8b1e830f061c0d54909a732036a482cb6f1585240e0a98fbc920308f411f8bbc91f318fc31d863d181923d60a78f6091df034c03948eb89ee13d42e69390919f132c4678b1c91cf239c811851d2041239e2918521215523964728e9d01963a2a472c0c701863d9a470cea31eaa055c7de48df8086011413b4189831207ac00d824a91ab01140e580728bef17dc12a47ad847603ca267c11f0f590a6e0cc927305361a12006c23d058e0032237c4ff08dd07be0f784ce91a7056c7b648cfa8762c22463c4d909b627fa404c8091f312316291852121dd23061088adc917b0b944c6449b8f0a1db424d47238ab21c8c88644cfa0aa07c477044cb899e2c4c2658b06899f134c2678afa917716342c28a32917329fc1728a62916f22dc6278c1f05be2eba45bc8b717260b945f748b785c60b845c448b5916a)) (q (ReplayFast.packedGroup 6 0x255a5cdc72f173530be2b294b2983b0f649ba83de97ff1934340860104f90de61bc88d492e304740918f38895b12b44b84be5a11e3c9c1009078968f08c49ac4a318cee19c430b45078a3a141c81d4a018a3a3fba07fc25d01fd2616291900c8e5f261416382d515810566287872f02b22f94500899f25d22c6ca1c8a8c9403143c84841598e5e143c0ac872f14024ba47de4a018e5e4ba48438a011ed926b65188b4713592f964679405128905660ac899e97c30b3c52b4bcd979a3e824a2c8a716391cbe27d83c7128a143c58d899f14ae0b64865902d0e5e43125a3ca3105ae0b645a34baf975e1acc5d64bdba4e21a125b5cebb02ae3fb24a2c9450a1e13ec9e38bc6935b272416a89ac94632dac51882d317b52f5e3268caa928b143c5e3926509f60e1c2e189451ae60f6a5e1c06d24312d565e18bd705aa2d525e1cbdb17860b3c5a34bd796d60b1c6264bcd9f3e101c7cd49af935e290a301c6030c1e09ea5d8c98d13520b944c84b9d895200425cbca7d115a2b0a5c9ced71d4e097c7654b8ba13e41d412f8fde96e72baca3f8b0296e352a4a318cb88c4f1894311862717992d8614a868496a3078c1759018935f26bc50b4b418b5a3152256c4a9095a2b1a3cec79d19e12cf6149829100e52c2616c8b40959730cc63e857d17fd28be4e982cb15020b5452542cb85960b3c52349d3987e2b0249ec8e91659143e49e8ca48a07140c28745ed83ba17b24b0c8930cf9143e4b085070a1e40f249ec5170a36144c81b45038a0624f24b8cad5094e2bda4b0d0f30a42410249ec5130a3640fa48ac56d1715240e5978ac3155a023457c48f394da29940468a6691d32b042be8aaa91b72edc4b88c568aab170c2aa8e2c81474994051808307b922be3d78ddf1205166e2cd83c52789214e7a38eff040a3e12082c6b70d720412415cf6d1eaa053c751479988a2484a1d3c075074e0e84689442b8b1e161c0fa85d68437171410d85d8877b0d7c1b290e084cb0ddc1de410598ae2fb45db8c2f19de0a2413240e58b620392030c10510a61164030845b0847163c2c3866c841339a42918db4820b01842c7858708b61164082840d084504160308547041219742098799270610ac26080511be2384c0828d868f3301842c7858708b61164211c117084617722a3c67b1a351036276938280c31034030845b08b2151a2aac20b07b5151e42988708853010402383de884b1ad443642a5a8ba0a940ee8a44881b1034325870f06020182206c06108b61164206842390e21ad4434440d80c2116c22c8237046a21b21d4c58b0b26177201ac23d006903961e285dc819321442d2882b0fb5018632582c508860184349888301921704713870f253e50d4a0d84c90846109c16e82fb01ca177c2ee855f24d2168c11c83a915662b1c57689990706210a1d4c40d115e2b2c58583a91611039657b8c47058a23a4072440d8fe62b1456781878b4a1ff2072cb1b115e2c4456a855516450326030808f8b822e82030c5df0192023c0308c710abe1ad45068c6116c22f2c6539455290503262ef808f0c4a018422c864b05b64e142638c71002e48dc22d865d058a110c2af856f0aca19d433d9273084a3de435a8be1122a31d405c83fb0fb239c43b68f8b1f2a3ebc79f8fb70192260401d811b06ca1c749f1915f11b60abc0c382e520f9032660e840c811f177c57b82db0cea109403092730cf615942b79385098e005c91b88f310363e2c7d78fb71f2a3dec0dd80cd06ca148c49e8f6b085610a41818f3f030e3eac08d8f85144a0392030cc7100c231cc57b40618bbe0b6c22d864b08b219d4030808f07162dc49f1408f8cf615bc2d880170bba2e4c9db937901aa18745cb831880c30b1416d808f01920fec3ec876d0886192c33a867b0b6212dc260838b27c60abc18c934923b20cac03043fb896e1f2c4288a5881930b6c33a84250cf6023c2d88e2d18e2192c00b845b13a6224c73885dd18ba0cac30e83fb17ce2f5c24886b5139226b44548a2e811f2c6c2ef85b105b648dc33a8425011e269c255885b24e615bc2d888d7035a03245b98b3d16a2067c7c240c98b62235c2b781ad0a8e2a4c4878f8501922ec22a3cbe5121e3392047c2db0cea109433d855f0b62235c638864b058a110c24884c107f20e2c9f18be7173a08e4157848f06321324213934901aa0344047832b14be258459186290a8e1e443cc879b0fc21dbc392857718d622e24b0cbe50e52339248ac56f0abe224c4b08261122931d64f98261145d23ce5188c7b11e6336a639c6b515dd1d7e889875e947308fc98449fd8d6a214a4e9c6b5102126be4d789d313fa05a451c4c7195f22cc44d484f3058a110c53086250f961f643b68721164a2a54635c18f081a17d412a4c5d8b264edc8ec84c106320abc9f14c558b4a2962622c01d188931462d28b24884b192c6558425223d1fb611d8250801b16a400645af8b7216bc0ee926f0bda46ec2f487ec988f31446234b8b84de224a4ddc5a500210e261c483c0915f2b745738ad915362e2c571438987124f6a194c8af05ca299a047c057001e0ca404789ba8b3716242cd83be86bb2c6432f8c60868f0c741ae83468c6b18d42604c4f81be4b4a610ca9b09aa2ab2266c9a51352264c2be899088df1334a13846f15d1222625a88888e5f147c39749018d1e) (ReplayFast.packedGroup 6 0x524377892719c30b6c3c74a2586120c043c749278dde1a9c04782370292249c51986d7061e08c45848a250d26180c42b8e1c944b08dc8a080a50b6208c498e84c10a7e176c925905f144928ce16d8314924f0c241808ce28ddf0b6c377472d8ed60e1c6b785548ddf023c11b9451195a05242608160898704a44c2434f9466249a047ccf5011e33bc0a4834f0f1e1fdc17f86ef19c2130a377ccf5011e1cb41a7d1d5252204cc377834e99eb4b2c04746a78b82170c27c408f85b633d4047831b062612541a786a7174133d667a808e925724ac56944a385fa06a432c827c869f177c1d480d100d201ac27c84f7069e516a047c08f19fe0b6c24a408f811e33bc67f84f91a024d240a482db161233247cf86691c5a128c2618fa09a0333fc396c4f9029233bc39687f699ff514467cc2db063533de5258a61149215f452e4cf580ce03ea679c13d161d33be16d8cad19dd33c63498317171a0bc435393d3238602949318b090f8933be58484c119db417c7d04ce981aa4a42672c14919c713045c64ce1a64a51e266fc0511ac1044e0878113004203ac9444cc999923e3224ac4c3092a2c247d04cdd95ae2b4c557857d153131de479890305ca0b8c54b4be9887a196417e4bb38ed613e25d7cc7717d1289e448843a8453289c1144b7f85fe25f2101c36b23a2113a05dc20311b5001605d8f47000a2dfa46dcbb3175e2c6242bc857116d001679f800504c63e1242bc8570d6e1ae446d4bf997f206a2663c5c510fe1772647c5df0bba0dd42df8352930f331c4c38fdb04be41ba4c2cc8f1ed1148629185211dde053c4c244998932336e2918f6a99ab192c989843c97bb26b45bb82d314311bd65ee851d0de9333e82c909303e23ba2512ca25020a215c7d548798b1a21e25dbcb0916ee415c8464bb58b86469c2ee4bb3976e2ed45d94bb78d6e1ae45db4bb58d6a2ed265dc0d71975332674981551e91331e4c3825d04b63f2265dc3b9277932ce2ab94b2995b03ec07c806726d5289645b8faa92df25bc5128fd89957057473f4bed8c962fb2653d0a11ffe055476c4ca3994e328c75c4ca782a2056c7564ca59e723dfc1318f8e994705547f54c7783fe31da64fc25b1fa1326632c85e4992f048c7cf4c91825e407a601c439087619541a94b6b8d2e5062505c94117ce166a502c2030e3924ce08d8f3a925f300c7ac48999f2a3d240ab8e92800b3eec44c8f3f1dfe00147c24161940a282c0b08b6a8da32c6432f892f12661b421e7cc91079d057e79f815f1e752b7e78790171f8a409456f901c99230f241e68f2c991f3a7c0a78f5098073a3c0a78f449697300c7ce4b0996960b261648b0898f740ac63d9000987b0dac6474c07980e30f20f7c1ef2111323e1b390ba9917116c22c8072990700ec01c8f0497273d7c0908f9e92c72e4c0a790071ff2098c7e045458a8a42f48398963219131fe9808da898f7053c771478382421e0a126cf77049a3e3a63bc2031e21312e6b9843c981f055475e4c039ece05447a746ed8dda2c62102d077216a081479246d186d61b425f6c0fb01f248dc4dc444f86d6113a5f5d0cd08363f8a5f4d2b31e310ee606b83b883f7063c2d481fa978b18ec63845058c821412289c5130a363da250cca190d6a1adc5f44b4997d20b645a44b5b812e2d6a584c2d1161128665f686b917d517ce50c85f296970b249fe8bc485930b4c16482d716b517de2fb87a78f4e0b5c5a5441d90e20c4a20bc417083a3f7a5e9c097088e3a7a5bdcf5d1f2a054c7a44b659f2a3d740ae8e92968b4ba44be45f18fee0ac47a340a38b8649944ae80a28aff18f42bf45eb8c8a208a2f4c2e503b60e1434785e90bd617c4884943c8bd30e1434790450e2e1e1c2f48e4c94330b5c16c8b44911316ec172823b23ca3922442c5ad1c9915ae31682d30ad50f062d883c0903f08ec2d58c4a8edf08ec3ed87d90fa61e8c39087e122e2156412d88848aff18fc2bf45f797da0b4c5bd45f397a60b4c5b245ef83b617bc07945e3826228622e4cc8f011a300a2b5c537031e17da23bc5e308ed0d262e483490ad64fe22bfc633181d11de2f885e90be615fc23b47138e2622222adc32f0ab61dbc40f423d8d2208f43169242980b301464b4c758d662d62636d1250fa5301e64c8c83011a301a128c28304a122be16884b9115d222e2528c6d033e222a639d0c1217e10647ee41ed83da2d6a638c2c90ebd31ae8d087b2819314dc0644bc185ae0b445e043ab8ed635bc1d54923894a135e1fb863709ae0d0482289230f0e1e8c33288d098c30fdc3d64c5d870a45bc6364c5781824d3c91f4281a5760a022bfc6910afd2f7e1f7925087632f7c7ae4083814a450493183b10b62020c1dd4bad8d662eb2457c3af20b911a6228846882e305c445747bd8c8a08fc3de47c5a5e236a23afc2e30ebe1f1247acf4d11ea3a5a469cfa311a63a8a62ac451122d2b7e05f8ade8cc3080c10290628853170c21493f30cc21782626c6090cfd311e2ff86070cfd2eb61718bac8cc7198ca2d43b98772500261fc6950b16164c1c593bc96f3072414f494180ea0cac4a0444b96f2112c6644b79993e32d2500c02b1d2923ce4798a788a0f141c5bc48c58a422802283c8c50a0d2de6462903f0a1640da5bbcb7716f61ae45bc4b778d6e1ad45bb4c3380f60df24abc5c30aca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5546c54157945217f430292cb0d01047e08f8cfd1b6a055c6c546838c723564332c44b0c0a17f499780f50d0118e629485fd0c0a1a0c340460d842635822b0cb190cbe15821e9c01507a515f606b83b9014911a657284691535153e2a7894c8ae315c40488db9049115c66dc844a8933017402d9484823f30a46cd815d19f5046608c8da5023635a208cc119023e35c21e9c05901ed086e95e821a816f02dc3348498811317042d8820b238e0222105c3d30b86082c2ee45178ba64782289c93d16610e4e4a1839288d32ac42be8ae8844b08b411243d7a4b2177a03bc07506562dbc9cc400580ee18142c78005252a07ba124cd7d19bd053e05293b9283903361698a9280ef001434b807703de0bb40669215025217042d893af0bb904a691880a527725232066c07727324d7c6ef85b100d601a42b8407780ee184c06680050b320b0c17681ee816f40cc803814f1dcd02262d083d7011101de0f780cd000a1a5c94f82ed0c12194490d919103ce0b0c2c681e9016e04a48cb91d5061e0c349298195049201da094c00503de03348c882ed253e1824161858d286a193c90d86510b8211a4094830b19221762094cdb9019a00140f381af0a2648dc28b8129124d145e91b80cd1b7204a44b18fc304ba40ca234c00503de03348c882ed253e50d432781e7035e486c328892f11ea11a418583b104b6144e5548aa30d722aaa05bc0b70d9223621c9c4f7072613ea276c4ed0c7218fc59744ed955218cc55644999daa3ff2124c12d01ee092443c82c286e339d46a04281850209ea066c371019a184c2cc80050576126457e860508fa01d4195929f1765126624c919723aa0c3ca42905f106637f224cd2e908974b246a04371800a033403a832b06e20bb423e84f90ed62bf21b8c005056203342c78587168a465c8ea8309290a1762066c005089603341b8919708fa45f434b8afd09da13e419c876a86e3112c002847d09322bf2066c44b019a001423e928f22fa22c434b86a715fa16c499f80270492126415d859f062e2d1c27684f90ed6516c1b8833889db16c48de93250e5a33ba24cc69705da0adc99b84f8889712649c480cd0a26145c11b934909da4c9482f8fa1135a112c16b86b91691112e2258fba89db4e2427645178a26126406685170009176e16b82d9148d148613b92b10351145e8ea831302660a7c43c920e8a270334002849927120bb4276cbdd19d912665a280cd819a0c3c8ea9197000a0ac40f791bd242507be9a281eb99c61adc67240cd800a03349b692e905620ad434b8cef266e27c424c8796819b4ba49b689f1019a13b4230850f0f2d04163b283e8819b4d1428b8cda811f3bfc6558ef6800b023c08282db019a32b4002823728a2058423d923704621a545848c7f01f2131c010801b0b6207ac2d085c103de4d12261c37d0cd2428a1dac5d30baa4cfa1bec6670cca427a0f7c6ef1aa21484462851d181d041697480cd811e033400280d90dae07bc2619265061e0c4418491d5232e08c49dc91c3161204142e085db143904168a0801d032a4ee42d8838b23861a541be83b50856183465d84fb0b7e174c64c81ad105e261c42b8105117e308a261c005019a0c3c06c9349011e130c2768b0902523e7a261c00504620334188830f03de332406c934906122c247cf8f990cd2338c50041ef9ab20334002830f19e5033606682db011e001405d8b8d0d2a4ee42d88b4b16121f1465d85c1268a148c7af40cd800a023c16d935f01771e3c23e897c800b00140668ce92596001406680bb03de0b6c678882f12061ad449e434f80de01c414f41ef83de1aea149ca7b14fa1acc53c41ef819a0a4c17f85df16124dec6a8879681770014047847d090a008c2ef93990b62430c1dd4005819a4b2c06680bb286a4f4c948808f09da0d3c2619291286a13bc276847d188a526489086a5237a4ad43cb8513000902ee06681ef25220c1c18680d104fe4b2c5848f991f0e02ec77d41ef819a4b2c0f78ce088d311a426141ef819a023c07a847d188a1b64186929101a21a9413f924917ba3e6450081ef176d280658c8c1b175a2c7236cc08f08fa033407a86a50d770b6c18b46a5860e2dfa24ac127022511e633286692151033604780cd19ea33e48cb84790b8221e42158a1d098d11e65f183030d4a2c2467683a91afa1a5424685ff27cd033667c808f19ea033406a86d726920b6c1be847924624d4c00f84948c1b1a54a2d86bb266d12562d883131c5a216c6478be909f50df66be8c3f229e123405291c30c1901de0948f891dfa3ea403b81bf0372414203bc37d186601dc75840cd99ea33e424a82db19922c247ce80cd01a24d247cf86690db103365848f871f3a033466481bf14023bec6808039192e3e7c1b5871d140a07f47cc82fd04b219a48af4d01961233fc9bb8fa099ff3a540ab8f4a96ef16c4a084acb959632020f7cb770a2e07ba67ac2db011e11f424a8cf3961233b24a5c94b1ec9339635c8b3098974bdc6254ce3965a1ad459745718bbe4dc42b8449598ca33e2047c149011e1254188830b19c64b2c3c74ce3811e035c24a830b0622450400d915319c908960d5822498f733cc55f493f81b25142493c96320451bbe63d8151927e056c0a88eb0892b023c0a486ef124e2894671830f092a33bc26093c699df13d499284f899c7) (ReplayFast.packedGroup 6 0x1dc03a832b101a05bc222852716de108a222c2a300b2015c0be800a8413115410442a38546002c30285fd08c652b43d8867e854718142fe8681001618142fe867d0ada2252104c07506562dbc00580770b1e14a48858c250a8d081e2959348833b112c03a40f380ea272c4e2832f1381002e0058059002a03dc22292fd0a1a002c1038077097d002e22286050bfa143433f819d06f6081c30692fd001603cc098887081e701d41958b6f260e1764104851b1a81002e30684450c0a17f4286867f03aa157c1038587033a01dc03a832b0b2e1664309853f25fa199495583bf001649b464593070256492c51e89cb139a27444e289c7139226f4314868b07de216c9af89b10582254c07989bf054618e2332c60d098d18e66d485231c55183622286050bfa143433f819d06f6117c43845d980ea2f2c5ec8bc8888b161c2c785d9040e28ac0ce4207840e067450d84448a8f165c30884870426137473c4445840e151ca568077088a4ee4104881b074e27ba2a3c19d295a11743064423884601d2030c45500c1081e2a386050bfa19fc0ce837b0be652b403a832b0b2e161c9af83bf0c7201d419585970b0e4d7c1034639833a183603b807508be108c43845f3a95a166430982db06020b0a2a3c547033914360ce84638cf652820cec19d295500fe01f8b6d0de106d60db81b51be50d6603a832b0b2e161c1df89f316aa34220ced2cb0339068673e85151ced06760ce8075065606845b792cd06b1112e2038d5e86b301dc22241a1833a118c0d0936d0a1106861ac807710224db426081a108950d6617f936d06b1118e0ce85990c2652b418582c1259e112e5aa8d4e888b01d4a178a0c88472054405832f1009067630285fd033a1a021e1c075005e1b2c4c48b571b62362c9a58cfc836736840d98da2833b4b2c0ce432d80ea0cac2cb8587077e34246e289f51382063c4d5419d9a5213fc19685870a6a14cc6a088e500ea0cac2cb83bf00fa01dc017853f0a82131426f935b0fde259496d819d1a8e06cc6a2432d9a52075ca56829d01ae161c2c788c326f1092637b8664807f00fc01c8d3280ff01d41b283671ccd01f69818d4080ef01f403b813500fe3c04a56411f80c2118a08cce791cd214346da4077849201f403f86050c2214fc2a080770232018422c83710db20244220835324ca246a08cc07700fa01fc2c78c251ac6229c885811680ef01f403f811900c20dc436c936d00ed046603f86050b1e04641b8844b023e28a2124d23700f9055e99a891a823f11f45ea8958823301fc03a832b0b1e161c2ee811916de4e6412441198c0a163c9dc844509ea13ec23e86ab06021b6203ec6050bfa1a0496586050bfa1a0403e811900d6015c44a8d28823301fc30285fd25221a0203ec11900fa01dc225407d80fa01fc03a832b0b2e161c103407d8232047c03f86050c2214fc2a08091087601f49ad8d2880fb184430280910876142403a858f0b2e35041ec816f249a33044a38c9d190e0cb45ba807d01ba34d469d8d331a3a1ba469b411f823e112c03b807f0491047e03f936d02331b642fe8605229a1a0203fc075065618142c785970c22184c2c385fd09fe055c03f84230232115422f932f01ee502c00d811f0a560f0c8858c25022e084ca1b8d171cf239a46cd82111a720d941d18c56823f184c2fe861102ae18142118119265e502c03f80750656165c2c3811f077e131208cc157023214b2211c07f02ae01d419585970c22161c211848707861832211c1570232358c302858f1002045c22a8c25082a117422f84228343165c2a1854102861d2a08cc63900ea0cac03f85970b0e0efc2fe86050d0219f430884c5249e04640e9804d22da225208cc1570b1e442c08b8075065601fc2cb8587077e17f430286810cfa166429f854101324d6c1ec816f21060c440ce8307052a0c3410f85f31a1224c470d407f8bfa181403f811907a6117422f858f0b0e1ada08cc5970c22055c08c848700ea0cac5b7860c823301fc22e845f02ae18142c786110b0e17f408c81a120da22c435b41a1a73204662c785870bae01fc302858f0bfa117422f85870232010c35b411980fe14ac2fe81a10cf6055c22a853f0a823fec302858f1002045c3098611281613fc612924d0d9201d46ad83650732117422f802f009e385c08c883f275a015496d89811a911b2603e82111a75068630985fd0c22055c302940b098901fe0d0807f00ea0cac364876501aa1d1a3b2c6c902ae14ba364c6050342166430985fd0c724d5434083070976052418682ba8ccb36cc08e8d68807b00f401d8d6c8343055c27f865d0c0a18442fe867d0d02075c31c80d50266219421b8295061a48bc0b785f326f238c46ca8d7706b6037c0d046398a66055e31c86c902ae1494332811e82af18142fe86810eca04bc6f181568f8b37ac0d98dce8ecb18142fe86c90c7201d419586110b0e0dc42258a2908fa282c26246c980ea0cac302858f0b0e17f43b285250d911d9637781578b32055c30982c10bfa181434082ff05851bbe2c785870d074d7c2ee41578bfa055c30285250d024b2c2fe81570c0a149434086830c72453436cd2f11a81055e0ab863900ea0cac302858f0b0e17f429a86c988be11745b792d10d6f01542ee468382ae356403b41578c721a0c08f852502ad1a969808c7f19fa)) (q (ReplayFast.packedGroup 6 0x14cc262847d09c211ec0fa84c916120b6c135855f04a2031c5418a4d155e2b1c4768ace818f002c2b2855f0c4e005c2d580c703a61a6c2dc87db0fa608740ec8517062e0c6c16e829511f109ae34285df25964ee43c7402994a229b454e8029156509463d380e683eb14cc26284e108fa12440fa82498f420a5417492330d0a079c61741f5833a07d41248ac715322a0c5628ad715a229345678ac90ede0fea124c2d905ae2d0a0fac19d036a14cc26485db03a616ac313869b03661f6c3ec87d311f61c843f085b9113e0b7445c81f5043a0764161823904a2046210ec3810b561a2c3fc93df121507d65288a6d113a2bc2040d45901021e3a0e9cad915c2293c3618a84833b159442f908b033a177c300830b2772289415e41b58462078c2e282eb0bbe08740f38218836716ac57c8a61164a2ba41fd8097065e0e0438041a185a211d20ced2cb0d09065652f8b2d160a2bdc5e98ad482ff42cc1e68f2082ef2a545978289155905be55f82e11551055e55582e514f50486319863d160504663008760822f2b9c5828a7b1556012c59440f398a6098462040e795ae2be459282611661031e3f487e5014e1e8c36080930e4e2bfc58f88d115c1024e578885115ed0246005867701d901de1d2807680ff12e40494077818e0f9203acc091719013e2568bc6807b032c5c1400b8122417c005803d00ea0cac5b7400b8b1e161c027803d012201fc00586050b1e165c03b82131afa49d40739355022e06741d386b318d1024603f8c65007a358203fc00b00ea0cac29f854300fe016c0228047093202443fa8dbb12d6065496f409180fe0f4c03f805900ba03cc005846b02ee06746af8515126901fe01e807506562dbc079811900fe002c29f8561012212bc253817f024101fe08c807f01e6002c8f181a11b7639bc0058075074214641ae4119807a01fc03a832b03662dbc079800b0a7e00f48f181a11cfa158408c8e6900ea06d40b789f7065e0f8c1d18a0302ae345a0dac0f3001614fc01e91e3034239f42b081b502de04620dac00b00ea27e41978a3482df03cc0b741b380fe06cc079800b0a7e00f48f181a11cfa15840bf816f023106ce01e807f01e6002c8f181a11cfa01d419586050c22182c2fe8caf12d2374a0d0c00b296105fe29f8a1082df002c00241218016284a048c16f095627dc00589f880ff00f4079800b0a7e01fc966856080ff01fc01e80f30016221c6dd81a1020501fe01e807506562dbc01e80f3259a2f1c079800b007a4b341ae807f0a7e15046da8e731cd20cec090809126b60dd48d2841323a64c846f881b50da1024601e807501e6002c58c865f1b6a39cc0908e610746345c302861103663274226843d0ef202443a886db1b3605fc62f83c7249a34e20d9c0f300162c6432f803d1b6a39cc0908e61067614fc654846d068215c414783e882ef074c0058499008e0114021803d0a7e39f46f88e6108da153a079d4a101e6002c2c7858725ce17720b7c00b0a7e318a079c03d0a6901de6338c7d147e12d465a403d801600f402e842a807b52840bb94ad01e601dc01e800b23a60dd40b7893f0a1105be3028611086e163c354811700162c64915816f0d6633120bbc0f300ee00f400586050c22118497d83731b721102079c177295a01dc01e800b0c0a163c18892fd0d520c3c9838a1901e505dea568077007a163c2c385d700164b9c284879681e7002c97e93070dd901f616182da80ef5284a56803d0016474c8cb94ad001601f48e9806f00d64b9c01e85990c264b3c079807705824d8c352835881e7002c9b686d9020501f6a56800b25ce00f4002830f259e040a03bc03d2582250457e403d807a161c2c7804f801652b497385d6807f1acc4e9403d807a36e403b403d807a01dc9c4803d0a4e00fc30886050876163c354811700161664309853f0a820b04a568309062209ec0278b0913da1b84708935b02dd013e2c786050d52013c08b4077807a149c1ea94ac809f38ec34f8e1a807f0c3ca56403d807a00fc03b8db90a66250400585990c260dc4a5684c509c611f426f811705824bf419680f313da08c49838a2f0d6609ac37f89fa807b00fc4a0853304120924027803f00ee01fc27f80750656150c352807d295a06cc9258a3d007a528496c817707864b8c0dd8d64836752b42c78587025e11142eb407d8c2600fc29989410c0a184430585870bfa21f4a5684c509c2216c732403f807e163c2c385d70016108c0fa403f80ee13fc22580910db201f403f800b0a7e150ca5681cd294207d40ea8375007e06cc9838d4101e627444e7833b07321acc0bb81ab022d06ce00581f500de075413680d70a8607342c7858710ca00fc9329433073205dc19d8db10182347a0bbc463036605dc37e875507d61f12231c075005e014c4c4876907d636c2225c6ef00ee166430986d90582163c2c38543295a073422585d7001607d403784448897002c9259307137e27144de808d139d11160ea800b0a7e181430985870a860a7c182885b0501082623e84c480ef01dc104442380de03ea151c32f164108264a08533098a11f42f940778b1e161c34185f28017002c03a832b16de0a8c02084231236015c009807704121d1c4088807100a0f8c1d38e6885eb0b3c17a400b8016108c29582a300b2015c0be44238546074c02380430016) (ReplayFast.packedGroup 6 0xd60368035018e12ec4ce40c7806a269c063853309ce13a401a806d09761244064810b1336265c5df93d9051d042e063853309d2132401a9137286a26644cb88f10f1646ec4c9898f131a249490340c98a6613a4264868f09760bb40ca91bd143e0eb4085898d13320fc4a33855f131616b40ed891311e21ff43c382d512022732063c035134e00d40ab80c9006a01b42488533018e0fc44d485b127ba246413584e526160aa438b863b13450aa64f389b5140626ec4e1426b802e12ec15640c78922285c4f493dd141e26dc2d282e3018d032601a89a7006a03240abc26b1351032603684bb0b624f7448c815705d203220abc03500da4f744c685b1123226641f88533099212440ab84e5135226442dd863f0551055e34b84bb02ad0aa634788bd0e2e0aa435042ad801616c427e8387266e170c7168555077235cc00742a98fce270c4118a0282af002c2d884fd0e5a170c1dc8e2c806b0aa40ab803500da12ec58882ad05be50d425d8359a8ee2c3a16fc2ad0a66139c25d8491226e50d45508bc1156e2beca298a70855b12ec57642a982ae00d4036853309ce13a426484bb05da46f457d8aed15ba2c341f783410b6a0eb4587844728ce157c3ba4157806a124429984c909d2139c0ab8ae715ee2c1482487870f0a1e2c3d1877323760aa4a1a8aaa85530aa4594864f0b8e46f46e6929505ba29ec56081df05590aa61a08549083e29ec89b8b2c82af00d4a1a80350a66139c27484c900da1244154815716e60d649ee82df059223c43fe87850b5a1db43d98a5c85bf2ac416882de86b30fdc3478ad915ea2acc54e8385208a186c31b82d1027a08fc23b916a82af44dc164815705be2d043fe42df95b62ac454d945314d5055e5598a9d02ae29b2154c53309ce13a426484bb05da287c8de83ad0216519c94f855f0c6210442ed82a90ae60b7c47887fd0f0e16b43d18a49148a1cdc52d42df953608ec54242a98d1e2bac54e8af314da3184543422595122a3c53f854914c5065650f824105ee194c87687c9242a46f44718281178606a2085c2ed23220654112403580da12ec01a8b11006a0d6416f806d097632f4248853309ca042c573878727ba0e1453d8a5f274e2c8a085caf728522b9a064c2950f42287ca598684806b00d41ac82df00da12ec24886b30a6613242728af5161e2b9431288f10d8a1f74a4a8a5c806b01b416f8359097632f424885330f56132408585b127ba246401a8a8b156e29c45e28b0c806b0b240648187027a44c41548a6b006a298a0c3cab1030e2aea064cad915662bc40648a6c8217002c29984c90f5612ec24886970b624f7448c829b06fa0a545eb82e904921a1418c810b076a4eea1bec6270a020df45508aed151629545858a71161a18fc0c788a9033e2224202904a86fb176c313837d07e20fec3e9878120922a6c5428a6b15c618fc444437d95b2294454e8a6d0b7216b42f44359966201b425d8b1305be14cc27284c906b20cb42488af915d241241b8c6c50fba5254530435d99ce1cdc613435980da0b7c25d85330f562c4c2648af9152a2ba416b8c510ff90b7e03682df097614cc1ae83711622002c299835d06e212ec27e84c909222cb48ef8e2d0b864f7411b8359027a2b0434b857d123e1daa1accb0515ee47f41ac878486e312ec27e84c90b3a0cae0908e2d27ba0cac3598b028657002c2e184910d662bd452e8a790c4a0b643e58e4b0fb22afc3b686970afa1dac195842e86bb2cc42488b2f160e2be45308c6b0f950d663b687b2865b186c3128cb685bf002c03684bb0a6613f42d880171c5a170c48c83b90e590a3e4ce89a509ae268a135c6b31349067600585c30b1a167c0ce42518b1a16542eb422585da46f42e781e3043b089438a40bb817629aa105c2d105b22d620dac2e5153d03362ed80cd14bd06ce00f8025072a10020cec20b07b50656894948d224105de07491892526043a036c06d0a66138c2624157847e0b7c8ee41519e3e3c4c12f8f06829f077c0ed8a4a817729e453b8a7109ae29ba036c06d0176269a063c9c5002226da05dc999132a26844c78169131501b6036819d0a6501b626280c70a661384036408181762cba036c49100da020411885df0abe06d412882c901631acc5698af504c22c82040c4c901622c2404086b315822b9c52f8ad513a616bc54940b196622b5c10e81b281032cbc55f8a7905c62cbc5968abf14ba2b4c572826b0b560ebc2f6406d898a11f4248806d016202dc04082c5092202ec0a7830b10f246bc09486b30329053e18c93b9130a19a41d840bb95f22c1c5988ad718d647c205bcb2d152229745698af502d22c82058c2dd05d2053c05d82c5051d01b626892cb01f603e4033801b01622d4403682c502a2328c90f8669067501b607d806701f2006c0588b51004201b496584d11b720cb4290833b02ee02dc359815686772cbca4d814e865b0b74174814f051f0a3c0bbcb3115ae2a540bb881f15590a3e3598a5f15aa2a4c59186c315ed053e5978b2d152229745818ae518da479a05dc14f017509b658284d9162109ae16c82d118e9087616c8b5c83eb0df426190ce818f14cc063819d89be1312063c0c7033a14cc26284e1036b2bdc5988ae715aa2c8c52f8ac1070216e4389419d818e14cc26284e108fa09240ce81b5022f045c59840c78922))) (q (q (ReplayFast.packedGroup 6 0x2e4214ccc8b23b6067e5258abb15022e6c3ac414da70608d411b85c10aca4ecc17d908b22b60dcc4488c8b0262009400e868906a20284277814d0f1e264a0a7c2ed033e2af48db832d0d160c1418082f306122afc533814f0d722ae4a2f927d09c62ad45588ab70b7a0fdc192819b05322a045cd8711051237fc31043258c9e170434993cd0aba0c942b38351114610ba1d9c0350a5d0cee1808309171a002c512432d85da2b020cfc2f305da299c1768abf0b6e067c182830105da0c2455d938f0f4a1b1c0a7829885b30bb441a82d910e621a216cc2f3044e0cb416c8828865b0bc441842d98dba160c42e42aba70613245c28b350476190c16a8573171d0a8e3458884816f149c05b4299862a0c6c16e88dc8503010c14c420b872a16c41c58919086a104442684eb1add069601a853482af0b4489881dd0bce0aac3628472824314e43208bdf11a102c60cf85ee813b1164030845b0839001e0408007006a01b6229845710e1001e01a88790102114c29280b1024219641f68491000e027425d8ba10b7e01b435d82dd096a1acc5878af515ca29e455f84db081102761d484c507f2123c8a3815707520fe4247939905b6036c59e831a80db0904174806d143e46bc140917d228e03a404e802682af242403640078752114c2928e2d27ae46fc26280070fc504863c48231016a177c92d8034800f001c93b921300d245a2087c35915d902c601a808108ae114c43883a90bc214941f6810f09760fe424780b10242052e90e844c8163115c22988710bc2157c1958cf7099a0b64058410f89da124426293dd1c5a2e842df810f161e2cbc57a8ae52936232a087c55f0d66186c3458aad021e2be453e8b2b07e21eb454a412185fa0a8a087c61b182e28b46698ba90e6e1e7c360949516d1031e43c821e810300a404085cb016f149401a40b58462216c17781a50b0902c605880e681030fb424880b50976055c04086b3016d02d601a83ed14822b3401484c527ba031c05a824105d2287c2908137097e377c60640b587da00d4262810f016a055a087cacd02624d8c25f40b5829200d429284c507da2b3405a895d04224f74248882b029600cc08782c902421acc1498b0f1c962afa0a5c4c5076600d429283ed159a02d44ae80c70052124459e821127ba16c456682c92386450400e814b0b7e2e841358603060238f20a5ca4103524e7c16e810f0d662c3c55f814b1605043e5748b07165e2cac26b8b12818f2b34095810f26d612fa05ad3dd273602d2014c03507da00a4063832d1482082c292843f0d2e1244262843506750cb6292843f0d2e0cb21b8c5df26ae0c6a196c32d0a4a124426289a9086a08441b88462897f4d9423383c506f6468a195c2eb0547487418c40c787da00d42928029018e290448185c11c4e46dc35787990602170434984c502922efc00594670bc61e3a063c3ed018e1acc57a40c787da0a8c014869d0afe124426284cd16e60d6406384d906550a8e01493dd098900a601a8525005210fc1518af9054600d42928029087e12ec221849113522c1c1f784be85471acc1f684bb15ea2b4c1f680350546269416c8a5c854718942d584910d361f643b6844305462c0a105c23105d62fba014c4bb006a14941f6849108da082c52084bb0a4a130c0148c01236e1e64113849e8053149426184d11482240c8db8799044e00a45df44d18922149426882c9177d13465b985ab0c4a1a6c3ec876d0fb61e8c261844323920cbc48185c1236e1abc7fd847109a22af45ca8c390a922fc2268c2dd27e22a92261d1011205082e359820b15ea130c5fe8c31292231ba261c4c316e5082e1058bbe8987110c8f887d90eda0a8e15191c8897f2b5c54a8625287e520a171c8bd13aa0b8c4d944b5920a298457c87b915850fb61f68565006a117422f85e088c72ba458988f115f10fee1f781f28447100c1fd42118446084446043ed806a14949c1845f08ba11542218017092221c42f083a90cea19ec337831906360b1425a84bf05d60abc154832707da4f5c5a086270d361f6434584c308c6302c5e88cb10bd63282231c46315b1130e5a08627287e1a6a25fc03508be117443885e10cf633e225ac03508ba117c43885e10cf60c6418d82e905b50846111821109b22b6a204c6b305c62a442048575002108961128a84895b0e3c9d0802681e703cc61a44ab83be2322253c383231512665578a99011a2b4a23dc5390b6e1b5220bcc73082e2faa23bd143157511d65608b2d28fa2bda236c023036508ae0df822b051902062fb808086771acc19d446b8b3a2c4a231ca9d15d62bcc0258a6c889b30b418d444b8a72077c64a444589b62b9a21bc13d1581002e005857c885f002c28b43b580160ed2215c00b0e590e4e00583928113002c044442380162daa041c00b0105107e0058a308823002c2aa44058016166a200c00b28890fee0058c2a87d7002c5f343e980164cea1f2c00b167103b600580ec87ab002c9d743c380164f8a1dcc00b1ce10ec60059460874f002ca1043a580164c6a1d0c00b14390e560059336839f002c0e7437d8016497216fc00b24d50aa60059268851f002c49d409f8016027a13dc00b100509ae00585a0832b002c30b410b8d662afa064c6b315a5031e1fb86b315ca526c38b406d84820ba459e8659063209e413d810912b5) (ReplayFast.packedGroup 6 0x267c52b820304461f6c3ec80a70eda1c845778b1b0c46267c25b8a8d031e160412b82550abe0a0c2fa93f70d09089600b84f7041613ea111cb1b133e1f2c577420385a62a320f9c0e9239506460eb886483131474101412188c2141a087c17b02f201ca044c4b323e1015602a85df021e115402a80350111043e22a80550d0a0c4402a85de81fb0a5c0848cd481cb189c34d405580aa20dc22a81a481af4ec41a940558abe115400782810e0e132441d8845109e112442c400f829a003c07e801700aa192c33780d701ca14cc29a84bb09f9035e2d885c307aa38b202ac055034a035c00780fd0d12005c06a810f0a4e139409093b712da020a090ce07122a187409387be821f035c02a8281106d035e02a80d70976053400b82ad0a66039600780fd02f203542b6856f26f1035e2d8868900aa14b446686fb0b62053402a852d09fa511c007853501aa03f40bc891480ab003c07e85b1002e115422f80550716511c25d861d122a4aa424682a901ae0acc1b84055801e03f42b7856d08be043c33a8455029a1a24072935d00aa2e8471685c509fa14c4040811681cb003c07e856f0ada117c02b93788033191c008870e801f04840d2883701fa1ffc25d8121029a069429380190f9a0f4c14090c3001e03940c4821111620c2418782bf16123e8a0c4c28107a6011c02084dd11fa201a0a6c6470b821c3c0088ba0824303f43ff84bb0d12110c22a866f0cea14ac91b85251c4e0eac0a693dd024105360c48211044620aa090c4bb197a043c07e855f0d1226340a683ed0242203440b8807104217d40f9414d93c6290c5118a07009628ea087c239021e089432680fd0ada15bc2af86890b62005c0c8814d034a019c22184550cea19ec91b842b0ffe0fa425d83ed0a4a331c1088af70bca093c5218a23140e0fec51d424f9056473c4694239844a03f42b685b1270608e40d28527071108e62e082250c9a20043ff410f852a08e4112810f0a561ffa11cc7cd00b2011400c8043044a193407e85b1052a043c13e87ff2186115433a8241097603ec292840519b2389c11c8211105508e63e680450086193407e855f0d1209f411c8120844b089410682250f9a011400c80430c9a03f42af8689002e110c22a935725ee237c13e944905ba08e41208cd9106a0484434862705a2093c2488525186e389c3b88211107e217442285051095093e2d893b707aa2e82090c81d101a205c40a880b100e188c090422581fa06442b7814d034a11549ab8067002e193433a80d707d22f5c67c4191906e06445d080fd0032083429590c3276d083614a810e8323193407e856d0ade08340c8822508aa4d5c18488de844b193493c820d81fa19d433b8837021f010c0228bfe81fb043c41b93f301fa16c41dd805d04dd043e2ef80fd0a6a11749f983c10b620eec19c801f1c1503f607e85b10bae177c22f845d0bc208d408741898422234a07ec5df01fa00d2087c01928d20ce41e240fd8622445a044c685062214d2028c83701120c6a014cae5011a2b62008c05100521e5c127846105da004407e830506020c246a888e7130602341448a86805303f417982ed05e2014447981df049e004434882d90612089c16e818908ea00a4106813108ce14c48c98b6709c62d040cf849f094e043a106c2d900a2093c18482f105da0c0423a802906a1062600882ed05e2014407e823f06120b741d984c909c6043c23a91dd177d014616c830900a202260d2845f08ba21c2028c24f002203f417982f105da0b742e08647047e089c5cd82a50e7a46ec47d87a30fbe0624028804f1cda1a241d08225011207641068ccd14be12a4528420d964612a4578418981260834591818914b108364288a5f041a2a4a127c01101fa0b64182830105e60bc41768309044e0b744418237046a4a04a18945f0992093c6458b9b21163544044424f8f2e043c1338af514a22bc41278a8684cf23cc348808d09260fc45728a5d208a0e143c393a71641067e593808d15e5062631282f4811302245f08b1a829f0b249fe408994e6160c58b401185e2067c00882670556067c07e82d905e20c2416e8aa328be00a40a7840909922a8454d8a49070a16b4421899080230aac0cf80fd05b20bcc178830905ba022411b8235029a2d045778bb918262e2424e80108113191c155819f01fa0b64182830105e60bc4176830905ba13fc1928e2709ea2d0414c904f059e02241a4856d227a1a148ef837706e612f438c85450a4640b2044cb4105320b3c27f86471c4e13d434988711aa204c419691df072a0e1c04486750312255a196cb41097a1c6403a81f8864b13fc0cf80fd05b20c0417982f106120b7411b823519162d0419242ab85564e0c155819f05b20bc4184832d2862102655180810a610d4603a8bbe865b0aac19683090a0d0cb627f943108c10c965518299059e3542155c2f309c6067c07e82f105ba2d045518a6514fe2e7454e4299967e2ccc5ce8b4c84cf1ae4554419f85e22aaa07ec2f105da03f454b414f89d214c20a6c877006a21ea07ec2d9029e413c176830905e20c04182814d227a08d411b829901fa47ac0cf40fd846e053c16c83050d0a224c3238681061232340a783050d0a157c176830905e20bcc18082d9029a2af42e0869305ba03f413381150676264a133c40d150208ec1338b990556)) (q (ReplayFast.packedGroup 6 0x133c6fa40538a3e032c1b58aef277e1e0c0018e1f075635d420d8d731c45000e29d853700060f14717836706660cd46a68399080e38d471483a31a0e2fcc0298da68007038c6a68003246e38ba001c0031a99014e28f802f806a080a001c539075635d43a48751068e388c017874501ba369c03c8d930dc61b6c3a6878d007604741e98067025e37fc1b78e3f0186014c0dd81b7037e370c6ed8df50302155c65987b503fa083c70c8d2b01fe000c054434788360d1a061c0c31bbe341a1e9c02f0e9203746d380791bc6364a03cc6e3075635d401d853d0a76313c06f877d08361af471c8e2300f601e469593811a0d038e1b28e2881bb35343a4802f075635d401d853d0a76497c06e80e30d7a0f4c6c940a183aa02821b7c5390a6e19ac0e1836f0ac50f3e03c83ce823b0f14717811d1a9a36e46ba43d380f601e469583cfa4ca341a1e2d2371a990eae6dc8d4c874f23ac246859307224e4427d439ba3ea1224467871921bd0e5e26584f7183103b61fc929301da10f21c9c3390a610e260b081f8830f061c55b405d80b600d402e4387a73602dc38f432da8aa479a135c61f235108ce1c385b104d5031e15980ad046637a4063409d813a116422d867b0509055e0a1815680df36e491b80fb01f210f40379160859b0fbc29c86410f75092627b84f90866516a018c0310b7e0cb20c9c2f30bbe14d411b823500b5044e1fc84df0752123a04dc29505d22f5c0898241038e026404e908b092e1e840c982f3024e193436b91d5232e08dc068828504fe417c2af8c2f123a026c9b68177108e068a04dc0d104fe0ea46dc87cf25522f6c24384eb0866026c0e9824904060b341cd83e313fd0b365418a4d121e2b3a124c98d04922e7c5be890f166d09264248b3b115629620e9c1f903a62b1204dcee921b20b346678f290136434a0e3c2c3057a0c3c43c411397ae1e8414a864d05d20c5418c81c704920e245b080610f1208dc44882fb02250e3e4638c5a87130a54174831904920d8a1bfc50f04050d8e11b82b284930a541748319062a2f5c09581090d0a0694a1a82490baa0ad41c983518a0e080a0fcc98b134e07e44ca8999131e05a44d042478462216c2ef85530b0907e60b989a90d661ad44d2800f040505ce4d3899902e6266ca2f8203048e517c1018883132e1704a0d899d282a1b141c28e0f09924c9432889a70d1626842d2875d132a16c487a929f0022235c4c689931346077c23d417383f2080c4cc83ef134e1894a1a89910c8a0d444d28bbf253e0bb421f864f1242132427189a3132e05cc4ce4351a86a26442e089a70d1639ec9569137029a265c4c9898d13424f244ca83810b7a08fc0ef8b6283f317044cc89a7095250d41a892ad226e26842d281f886a3269c123c6b91349004e009824681fb004c07e405180260142087c013021d001e0098006813b004c04e4349802612b2036c01300d90d0e009846c8673004c1f6432d802619b2040c013010106ce00981b2864b004c4ed42f98026322a17bc01312c10bce009883685b3004c3bd42d380264d72164c0130f610ace00988928557004c3bb42978026223a142c0130bc10a060098df8841b004c44641e180260e5a0abc0130e95053e00987ea827b004c9b940b180262202050c01321fd01ce009887e80bb004c43d405b802621da02cc01310e9015e0098870809b004c437404b80260e3a023c01310d501160099150804f004c0134043802601ca020c0130bf500567d68f9704ba327a009c0470082004c02580b1002a14a429583df04ce20fa00ac157041a012c27f813d00b2015c02d805d008a21b2009c0151162004c02180470082170c1c883e08087004c023804100860f4c47e883e8087010c20a804b008e01340ab4013802a010423e804b24ee137c0588157001e004c3fd80570142011c17d883f1096217441d83411dda025c41240b182ae1fec43484b9096e012c007890c8097010c4fe8868808704f402c805700b601744364015827a016402b805b00ba21b400a8043008b21a43458047008220c410186b310c20bec007805510ba20ec42585b30b5601142e1847107b6198c385884f10b20dfc412855f10520fdc31180b0808b21a42d5853910961fec020883f082a012c4148b51008a209441a814f05ba17b2021c869027a016402b805b00ba109200ac157002a010c5eb4015850204f402c8057008e010402d805d002a0b14436885d106a055c31d882d081e083441480610ebe0a1420a4157827a21a402c805700b60174159886c802b1fec02c8057002a016c02e80f726f21e3a09ec157027a0b2400287fa82af50d409e88690ff6241c16e81e1075a20a41018831106a077c11f897f10b104f616484c910d21fec2718297106a213c252813d02ae209214bc2c909c613a427386dd10d20a5c15587fb10622174425883f1052222c42742c9887e1fec023804107be119416e93830b8221a441f8861106a078416c861b10522e84457883a85671acc43042ad86c61bf2155c2f905550a5e32982f7052d0aae1a188bb074d0a662e280c6852f090447b4045808a0104a204281808e01142df937c83c350d42e086dd0082016c11882f303c109be20f901e848f03bc123814484cf0f3c49c4257964a2c843598b22849f18b4a0342398ba21d02111d137000a4402101c797162a) (ReplayFast.packedGroup 6 0x185412282430166174c2ea856d051e100410188b509f6049c192401d84620a5411b80d90602038c010809b003608d402e801d035216fc0a98149042a0e8426380f882a708c414a823701b20c040718021046a006c04d801d035216fc00b833b03f1049e27b82251bda131c246401d803a31148a0878f03f103e603a81f8804303ec07c9237102600846178bfe82032e6c08040e3846e03641808db90136005c11a823100362e6c02e80e302560b7c44893a927e60884a2d84fb020322d410140e3803608dc11a829501b20c0402e809b1736005c0ac86850982131c2e98d51044a082c03b899f128a234a06cc29500360c5404d82da806716c41dd401b86120c4406c8231046a054c07181010036193494e812706c61a1404e849480370c240a989070066006c06c831102aa4d24342855f04062aac35a84b1184e2ef41968b5282ab27944ee86b513c5054e00d8309025f07bc0508464825b2aac54b8129859e2922091c2f90e05020e62383a7073500ce019812d0105040684582fb026a2242074c25906522e5a071c1190c021824164867e814300140fc40338066049c041c01b1e0100ce0fc830906220c3c01980ff04b20c3c1848b09255e08c40d340339f1a3e6412e8f3a80370c3c06c8311061205e4118801b01f600cc05b852901064abc8d681a701c607cc05081f901d203fe65280ff1f02097c79e40ff84ba096c79b40e994fe0b5c55540af92de02ba050c0b701f6261c02c80e913b22f340508685020103a655584b71539038e0bc80fb17ea07e4066811c81072e6c0bc80fb061e0c247cc8033016e05e407d801b04620c3c06c81f905e631dc34984e30b82052408e8077a386020a02cc20514c900ce1798033003608c40bc830f0612015c232835b0a5a114c164837706e62d9c21493f304a204a47328059255e0afc0e683ff02ae084c108826719360e3a02ccb9b18ee42dc79090b31db601dc85a403382f203ec00d8231061e0c44184852b00b2038c827846518ee00cc54884791f51038e184830f0a56006c02c8231255e1be40bc80fb0622073404c81f50f52526c7cc4099819a07e202cc52b003605e418780d90612075443280590c2a181c1fe8099057a11fc20140998462016418486070d5a05e407d801b061e026202cc1d5021e159c06c81d502f2219429580fb003608c4187830901d2016491781f322aa0af404ccc7717363e6202cc0e90462006c89c80d903aa05e4432852b01f60c3c1888309087201644c3841718222e1c0da80e31f59016600d80e90a5603640ea817910ca10e432d8b9b01b205e4050830f06124abc04c86970baa18bc0ca80ff098a01641df40ff8d2e083402382b9085d03a618484648133125c5fa401b803607e2019c24d1f31006e0bc80fb05e603a4118830f01b20c44184809900ae08d424b93532462470c00e801b071a00cc58481a904ee079494c827900da4a14307842f03ea31ec7a540e9861e483c2c6830904820af4957823102f20c4411a803101d2330c13c409982f203ec118830f01b20c441848057046a50d404c80b70a5603fc6648b9b1f463e647cf869f0cd22cba07fc0b701f6052462284bb1612048c0d4856701fd048e0a480fb04ee05dc43280fe813308d40bc805701f608c4187831106122c2408e8c45013203a68c48657273902660a48b77188a03ec04c81a90b7e159c1a5918f01fd026613b8279013203a430a84df03c103fe0fa80fe823b33fc7d0411b8c2a1824513818c821b0f045044101930e07d44f040ff92563a52071c69f1f31037e54086250d16292c5cd80df156a0fbc071943515762a5c29b818f04764a5c49640e395861ad4101800f155e05a455d40df9736015455c80df2706220c20684c9030d037e35a8ac280f31a5c34986951b3a005c03c40c3a4ca014a03dc5350405014e061807b00a60dfa06ed2370a69030e03d853500a748dc02940afa0fa25bc7f3825f214d01e603c890481573bcc0aa90ca81530dec46a407b98ca014a03ccc7b0d66018e21b8b1080a71fdc0688f5300a60c3c18683031f1622647d580631e7e049c0be807904b2096c086922f1f0a006c075928b103202bca1b821709ca0b0c470869f120901e63fb8f5301a2014c1878f8b061a22641818fab00c63cfc093817d09fe06fc03c8fbb0cd2048c14687310e6a1d5438d877f1f6e22cc358844f078e07f420987b680f31fdc7a980d100a60c3c7c5830d11320c0c7d580631e7e049c0be852911c2122c34f8079120a2ab412081c680f3248488088190f6d018e0df80530fee037c08d825d01fe1bac3998743051a19a47dd93490a52238434f941f05cd014e7d081551d4100ee0c28cb28057102c0fc400981aa209a001c003078a38ba001c0531b4e35341d58d750006037c055400380a6369c6a680031a560344015800927120f3c6c9402b875635d420c80791c71002609683ab1aea00ec29e853b00c61b94004802b26c6341a001ce2900a6369c6a6812d00f6000c0158d0701aa4d8a001c0c10006387c1d58d750076047429e853b001202a437283c7079604047118413233d01ee6a6807b01574e246c940a98a7a14ec055405380a6353203cc0031c3e0eac6ba841308364c3c71140539c52014c28f836b088607e40b583ab1aea00ec29b80351c6a05740a98d071b2603d46ff935f10aa)))) (q (q (q (ReplayFast.packedGroup 6 0x33247cf8c970311038e4cf851d1f3d0386839908904023c8a06fc68523aa008c62290c30352476436b8bfe81b30a5400a831b05e6417c632809b17363e82049c64d052a005418d801718ca0bcc03b91d5232e026c12c865d26920b4c05c80d10bbe159415482df24e62e6c13e8c83035231140fc802d1eea33247ce8f87037224cc8af822b06ca18740f88edc80770054263905f03ed00be83f909504023caa00ec51d0a16437200cc02f00de15942af94350c8e389c1d6913702e60074348801916462aac53d8b290b4e16dc4b3844b00c60e042778ae6803300740378173005e0e642af943505a200e400e801900de05cc16882f3040600bc2578399226e157c48382dd075a00ea017c5c1075a00540178ba1155d022683b936d1fed01be00a85de805f50d42e08015005e2e8454c402f80320bcc101802f03be241c16e823f029a2b5456786230b4a51d40fc402f80320bcc3238e270992241c16e94350b8244dc1018a6914f6299453a86230b4a08fc0b991dd28ea29c40ec83a0803303640a686471c4e132448382dd286a0eb489b805d00322aac5328a99152e2a7434583af03be16ac04487f30fa62a84a2184ef153500663238e27029a017406c806f120e0b741d69137002a00ec2af8019063602c43428451023d006689b83ad120e0b740a680d90c8e389c02e94350506007411f82a50e7646ec39087df012600bc30c8625003100be02e87ed005d03661d68b9a80df005414e831b075a0b6a02ec21309c6013a01dc03b14da2bc45598af703be188c51c403b80762c8c56a8ac114f61c9ca0188a48077189401d8acf14ea2aec2d584aa8077189413085a514d212ac557403995562a6454e8261154900761d6801d158100be53f8a81148e2a4c11f82f4803b037c55940198c8e2c8c5498ac1001a297a00ac01904620074017801505fa008616d8076802b08d4118801d004200ec344801b046e017400b8225086a00541808203022e22d42ed81f8802b00ec010801b046e08d402e8225002a48dc1a84015846e006c00e8235005e017401080390076089400b843504621a240d684c1055604541018117002a03fc6104015802a01ba06bc6011899032e34a80ec81671a443de40838be225f2023c04702ad01fe05b936c80fb09ac36f40778626006c18a404b8d1e317201ec2d700fd00ee00d8237046a01742638039807648dc01c801b01f100e601d8021003a0c0401c894902560d8c088825101d601f201cc0b30b8600f4017801b12aa012c03b8301046e08d401d801d00ba08c432e80830196071489c802d0a9a15949c280bd03f22d9404789df13e200e4101804f0386148c198836c8107012c03b803d060208dc11a801b003a00bc02e8021002e08c48b483a50fee17545d880828197013c057c0af03f2214c53240b380ee00f41808237046a00ec00d801d005e0174010823109f602cc1ff933905f644e4065404b80ee00f41808237046a00ec00d801d005e017401082310d12012c89c812b278e1a2411280cb83f2080c08b8f470f5e12c44b78c2081671fdc0fc4077807a0c0400d8237046a00bc02e8021002e2f3c8e193b900ee0e542e98c47223a0e9c0b881f880df1ad4556404b8b62015c1bb93b7118500f6180803b003608dc11a801d005e0174010823101c204c43e883631122311c9f982fb265e4d8c988848d22721c64057932f04060e5c4c8403b8036143c11b823500ba080a017c235046e006c02e8237008215b412893f3053a0c141858017003600bc95782bb057e1804304861501de0bdc1f28c85004e050c26080f8805f08dc02083050616008400e8231003600ec01780a50ada094400b839509f6040201dc29d002e03dc1be803b040500be11b80410ada0c141858021003a08c400d802f02b201d413283771736267c82789af05c61ad445f8a36805f08dc020856d27e60a74182830b003a08d4118801b098e16c41df904f06ee253c0168b9b1aa222dc859902720a642e440490b1172600f406581bd055900863258237046a0be4010829d05ee1804020856d060a0c2c02a801b04a20aec017403b91423544074812c805f2e6c6a88202804308d411b82f9003a005c118801b0d0a422c2e982b30baa008401783b5062a1a14a2b8119053628cc15a842325d2062c09c8047020e051a017c01b00420c5416d801b004208d411b82f90d0a0acc2e9908b2626192c02a801d002e08c403b802f007613ac260837e8077006c03782030dea2ec4450402f82320b0c0f481e72626192c28389b905562fb404a8349133e11bc4704021846e08d417c868505660074845823128ae15b42ea85d30232192c14d8055002e006c18080210a0e324c93089b91b720bf4147802f0b3e0a5c1ee846f135a3e8a017c42f0316012c6974021846a08dc17c86850baa0acc2e9801700421f0c13d801d046e08d417c868505664c4c01087bf244a47ac2ea80170ba608c414783010232015400d82c10b3e0674124914f0e7e00ba010c235046e0be4342801704620c04159801d211615b402a801b086604e406b85d307a213ac17e842f056e01dc2608388803b005c11a8231046e0a5432680d9003a048c17c85ff0c021a14159856d01fa1f5c084813f007610ec1e8842e803b08dc06c8301052a193404d8017046a08c400d80e31736017400e827d0c02) (ReplayFast.packedGroup 6 0x4cc00e4023926625c484f401d80ae125c00d887901020c1c8e080570af60c342ef81d7003a008c01e80090cee19c404881cf007e03340048565035a15b448382f3271215ec02186a709f208cc190803b0412028a021c13b08fa417c0448fab00b2098c026403f8af605246228483049609ba01ec01b0bbe007401181d7075221e404083072382015c9c4830d053e0014a1a928302f602dc16c83c117362f345638af9224600fc57a40238cf614a4002401d8036177c0eb80a5052a00741bd8043021e4c9a00ec01b10f20c3418380a525060a5402b8b9b004602045da84650bbe470401e8c8f03224ccc2d883d702f6236c5f28baf01c205fc891801d18b100f602b8149188a020400d830708ca177c0eb887923820c340bb8c830872105c0f7803d021e159c95d403d861a015c0a4808100360c1c232887923824e2409d81ef00ea2b247cc8baf126e2e9c5d1803d17490296040801b176a0c1c2ef81d710f2470402b9389061a0a7c0f9921d0aca15b433880cd035a508c1ab8439082e3e645d78a6e81472f34536408180ae0c3400d92a701a2420c051817d0ba20a448428149011e120427083d910ca177a02bc01b0bbe020467482f3003621e406a830d060e2fd40eb82d903220a7c1f383a9286a159c02b8b090752029202bc0d500ae48c2052d2cb016e4f5c7cc924d23822fe45d7829281030c34183801b014a4b2c43c82bf1736177c7ce81d7243a0a7c7cf82f30101029614a8307025e0c341488295014a50d41838199259604747cc8f75016e3e8c12b869f02490296186921f1735028e00d830701464a44068827e8147006c18382f310f22de48ce408f8292420c042875b01e20512040c51d040501d625d852c80c745a48a3806b12f1015e9db82808067067c55e401f83f2002e015923700ae006c00a8063000a00ac00f8075017a01b427f803306160c040058231046a023c3fb89f112f625540519413090a02940868080814b2d940129339066e252c4bb83cb19122b941458a848103020429082da81471fdc27e928f286a46f40d5840b015d015e03a802b003600540318005003e00cc1858301001608c411a84e1278e015c098812b0fee05249478521042602060d380ae80af01d40158235046e015c448837b0cc501d600d801500c6001400f800b168e03743fb406380c603a400a81ee80c7002c00d8530803f08dc9dc9141071a16c4005802b003e4bdc1dd40338056002c00d80750262015c1bb837b27e6018c01993b880c700ac00d800b00ea4cbc0b0402b8016005400d802b0a6a0012015c00b002a006c29785030f2d002e0058705002a1e5c005801b002a037c0748231006a01b404084c514f6297c59892a5160a0e1c0ed85bb15ce2c8c2d4802a801708c40059359002a037c07481ef003600d40039277014a2b9a005c00b01d6006c00a80df0f1e289415582da8017006c00a80df26be4ee400584bb0c6a0484101400b8036005406f80a3046e470c9af80e90462018c34b91af001607bc2df8035000e01b408b40638036005406f80e9092208c40f78035000e01b453d8b311622018c58289d30f8103ae00d801501be48dc01a835081d3004423240e38af610d493b84c481bf02dc00240d9802a0c6206bc26d1661013606b804d1fc207e406c935f1d5103660ad8f3f27123f1206bc04d01be3f1406c80d703f1036602680d901bf4e2479f40d9889a013206bc0f502bd02ae055901081a7003c04540c585e601540c993570349022e50481f8804f009c29583390922110c00780550115009e29583390a4a4e0c22e845f001e015426280c5004e034c66b8b3081a701cc423839111de034c9ac814f188e123a062c00f098a015429583390a4a4e0c22e84430bbe157c9ab8565018a009c19c805519ae11c41aa81b3089a0d0a062cc811972332c4888cea804f1494007852b06724e0c248844300aa022c0138b308117285451189fb07de00542ef8163146d009e22f8525001e131491b852b067211742218055004e4ee42ef8b0516462b5457b855f1221009e00b88d3105611fc0628fad050a19d433782b307d6073c62289d30686009c11785c50115031615882da817f0204298404b8d662a42015cb110056012a052c1f90462005411b806d14be29ec5968b0503b616f405280bf09221ffc50440a5a6be029481a84bb28922d9c19140bfa8262c8c57b8ad5270a156c19780971a1d01ee3a787210b02199c2ac40218a1e01ea004c009004202e410140098012024e17981a48013008405c801501360a5416d831b00ee002404982f305ba299c5c080d717561fc459d402181360a5417780208173026c05c82db001102e653d86b5003229f204ac55f065900b601680bf068900b678c80c51d09002614a8077002a0c6c179809b00120464138934901a22e6c016905f26fd00b600a8295063601dc179800902324d240688271013647540c180d7027a2e6c070827312be0ea405c8601251a18543268c65232e096432e8917098e38b42d891d91896381c01181f9005a3dd46648f87037224cc8af822b06be07c476f4009852a005418d8c6505e601dc8ea91970136006432e81fd0126422c98980d9098e130471685b10716037c04a8225082600245ff84a303463352004c077063607f42638e2d245a0e6413a8827001202e45cd80e101c6)) (q (ReplayFast.packedGroup 6 0x12cc24e8bf6805b004c2e08ba128be2cb457b8b05006e00b457382ed087e46f4271805d1652135c5884037a86a11d2016c7c7155617045d08ad509d249f470a8b5e802717045d0945f286a07e4045802d05da10fc8de892109c602dc50f8037002606bc0fb80ba805b17045d0808b03f250d4a2f8b73009a16ac02b8039005a2bd454e8ab30c360b44621869b15da1f4c2719127220222944794057a8be236421084e9017e469c02b817b23f645a4061402d8b822e84a1a804d0b56517c5b981f9070200b432791b7237a452426482dd06b2210c7d9849b157500b61e385c1174250d4026945f16e6022c0fc802d00660d0403684e3016e05241ac900b09ae31ea036c62503f250d4880846511e60b744578abf08ee2a5a019c033154d011652e86b314c100ee54a82d514c100de17581e30016467410c85de8063139c27284df0062006c02a84c9052611ac01d86b315d212945308a95006b0e148f387db0fa6525c151402ba45a14d200dc0370a5200c427384e5016e137c02a85c50056011400d8b510291006e05b84e5006e137c27380310a5201542e2802b008a104c03c84ff02f2006c0bd8b5104fe177c14c809f06060c1c8d283790156329c01a866918f5011684180c28057129401540378062139c27280b709be132402a93dd006e01142348cdd070216ac235806d165e2414561861b034101b6359816f10862afa022c00b16a2216c175924d063216149e9834f0392448402287f680630204018803700ea01b402a84e5016e14d491b893d16a24934041407589ce2cc2036c2dd00d900de3c48037034901b604093dd0016015427384e5016e137c018806d00ea2cc444b831911d24f4c5a891210185020602a84e7010201d4555829305ca2cc2040c4df1622139c27284c915ce01b459885b90c661a843f29187073e2bda01bc45708a6109c03990fb24b6177a015c4b900562e8401b86b318f100d68088f092016403c804836101820f2c01a407d81922b5a036c06d165901d601884e7166201b426f8b1109ca2b9c1c285b9197a02dc2648a9300162cb4319807d00ea16fc05a8ba1164629ec56a939314bd01f600583190f120ba453d8c71158101d61488799004101b622a81a50063297c00d85df0abe139c02a825709be2c442728ae7070a2cc465e84c915ee00c41cf93dd0f0e4e9c149404789d64ffa01fc3ef0c5202ca01ec047007e1ae455481f909620b2c02386b9114a46ec3ef803c80af39b4277864f00ad011e00c804680c7089c0088583237a2c9a023c6b5054225d40f5804705421ad401f889b115a51748dd87df0e7a1e8c00a86b509fe177c2af905f10a20d72023c2a10d6a00fc44d88ad28ba46ec3ef85bf03d600542b288d702da168c5b880e4807f50d427f81fd017207ba01ccab100522a6a01ac31d010100c612b8ad508922bda013c027006900be5888445166100b61ab85de8047075c3cc4013a28e030a000c01307f2137c016802300c6000421c83430766006c0bd81790606177c1ba88d5180621e49d592a7108d000626f802d00c6004c26f843900020ecc03b801b02f605e40c885de800300b400984df0766018c03a802305fa0b74016813b0026137c94283f90766018c0b5801b02f605e41838795108210e4668843b09220cfc31888790bbe216c2e2855f06ea23540e885a31736087c0428145000207e403e8039000623fc0188abd005e15e42a8879f0d821bcc34d816516b62b2a018c23f054d00be55e802f01e61e72017c68d0b661b3c3cf86c1220e1a6c0f6402d8026137c1fc8e03091e022401a40238026137c0118e030556083418180348047008c0098840804707e426f801300c64a1421c831f006a05e40bd801b26aa050492f84ff082600742ef855f06ea23540e88865036221e40188047069a420c0178023019a00fa011c0cd12be25dc016802311fe34f45c58c3d019e3f1c33481f11d2500be26f80630026203c01a81790872006c3ca801d0bbe0dd40bd88d510f200c4023834d21062d44942855f058a0ac4017803f12e60a4c0e980e705ca0f340a8403fa50a00e2017c02f052500c626f923b087205e40bd828511aa07440c54013802600fc0188fb900da022600d83a880db137c29840318a5600c4009403f89be0fe424782ab041a0c041d4403188ae114c036814b0509004e22984df07f20d0c009865120ce46dc6248353262e17e401f401389be0d0c229845507f20224036811300c6110401883530eb6038c317808500260f0a018c4df00da044c031808908ae114c22a92850d2a00c42c5862f1f724e640e783c30a56051414280850ad2036c08d40898caa022422b845300da0ea47dc852b050a496c18d4089885a195422b845308aa022404882fd060211c4089921300d2448404ac28503960a62048c06d063214ac1d48fb8811310b432a845308aa0bfc185808918ee11c4089821b13d6484a044d2cb061a0bfc21681f908aa137c04880891f49024618592852732044a044c8f51e8e3eb42408fa727ae0f240038c05180d0206082934680eb1d5c295904c80c707cc98b83b2807f139c1d8402f807e00ba02cc53703b6059a02bd101110617341c883b70686018c95c404d89322b1a021c39d03f500fe3308f1703fe3c7201dca91165a1294005803a807b2144590403b8bbe297404a8b20803b) (ReplayFast.packedGroup 6 0x843f440258046080c59884d309aa32fc5828011223238b426340219646029c52f8a93002a0fd2001c009155608ec52f82dd00462cc4431886703fa0bac560872f164607749b79473031e16a439e873b014e23ec390910d199a30ec2ac836903820a1c38e4001800211545828af707de008c598863d001a0b740128ac103f22fec0108a7b00062a4a010c00d00462cc40008af708aa2c140fc80251582297c1778aab21b6008439d40258136000422a81f915262aac52f8b0515ee0fbc0118b310c7a1a3411d8028801b008c598868d001a026c555863f004a2c14549823b03f2297c57b83ef005315ac5914025813a0002006c025152600043398679158200245558a5f00462cc4170800d16450096000807700c2009400a8c5501b100965608009155601dc162800100c2009453d845f08ba0bcc0154025960a229439d8af7004300fc591400180462cc4010800115820b84014400180022c8c01082dd00ee0b1457b86850abe2a4c04d8aab14be08ec39440019526008416e800100462cc414a8aab05c20b945608a7b03c60054049885b005e2c8c14d8a5f0b624ad456a802507ae2bdc263804f107900be00a919c804301bc2b68021005300245554021952600840148b0500462cc4346823b00022ca43429313006e00bc2bb4037960a157c0118b310c7614e434684c909a6035c66b8203072247dc1d98af702f630741f7833f15261b3c373879e80531a142af80231662000459485b30c762a4c59180370d421324930833f0d9e1e7c3c98028806f1fa405380298b02297a010c25900462cc40008b290b6618ec29c8283053a0104549823b0042157c338867723d229ec01480370fd21f9c3d18551067e2bdc0658839162100de14e80231662000459485b30c761a84264801701260ee465f80470d0d00a6039855f00462cc40008b290b662c1401488f919ae170c06340298fd21f943d1873911a200440568028805f1f9c1278af6805308e452f926f1581008614e82848003008c5988a930aca1a145b0828315562bdc31f802115820b8401483ef07e22c14588920d0002004410185b909aa1a843f387210faa07e2010ca5f152615945b08aab0476008c598863f16462bdc3468021160a0fbc2b581f88043297c2b28b610d0a1afc0118b31241a00442dc802119a200dc02b84d5005e000410140379556008c59882dd05ca00dc0f18a7a804315943428a5f16c22aac324867d0c02008c59884c900ae0b741728a7b03c646d4161830d00fe008202bca930c92159433e8b23031e2d84555823b00462cc431f86850506186435087e70e42094a014c6490aca19f4591853715262d84555823b00462cc431f868505061864346851103361642011c035286a006423a401195ce004457486b504061acc57282f30672003c562801515b20314058831b0abe0b141308ae0802300a4101802305e20042014cae70d720064572401180222a6c176801900522ac2008c5c1002100d601a929e807f14dc01f400385b6000c11e404d90a22a949c68a5880730bcc1c9401180461aac01c86470ca2080c5b984750d722bd40088abe80470134011823100ad013601182310099015e01187c90b9e46f4490806b00e2021c4eb404d8046173c9c891bd0bba484c2ef81cb0b0900ae03983188047008c329870e8047017423284e3016e20648de8921009a1704483831923ae015c01580230bbd01768de804d08ca177ca2b8921245a138c05b85c1120e206402bc05d00ae07e202eca6f14ee29ec5388a6b14f2135c2528172809b17049a08907009a11d4026846509c6336426485c12682241c8de8819124201745338a6f14ee29c45358a6514f20fdc11f861b09ae48141f986990e760a9202ed1bd0b824d0489c846509c602dc4908e6500ae05ca026c0350e1d00de8b28d5d22c500d61768465007205cc01a86091242013401b86530c9e1a8c27180b7143e06bc02bc00b1742225c0fb4035809a191c01c8921006a193c53d8a7714d629e449193ed087d013601c89210c9e18242e781e30ec63854271804d010a44847198069143e06aa026c0391c2a138c50f81e30b9e193c10e403985da119432380a0806b00d43288a52806f00dc8a382c2806b193c30482ed006a173c0f187630072440449084e3251e01340d58752809b01a411693ea807300d401c8647009a440201ac0390406181c3288035159251bc17689210c9e015c5828a6f16022b6c57d868b0b5a076c29c85b7070a1b4c8b9946b0e6d00d601c82030072194421f84c909e2138c5448b0514de2bec250803480af194c3288a9e809b001408140398c8e13fc21f80050072194435c8a20807313fc3238651087e0014511401d803a07e201bc1e3238d00ce5568aab0d662aa2009c135015100460088013163100460088aa9006600b452e82cf00c500ce47982310059004e00884a900260b748de862507de1a2c5548033047e4f3c52e87d90861004e2548625155208fc17a8a5c8023004411f8aa88023004431283ef165e18f40b7801313c20b4425b8bba80272cbc0b78b4f03f1004635989030d721e5c00884e301d2004a008c0370d721e5c04684470c6e04a400840378d66240a008c62507de1a2c2e08037099213a42b985c9059a30548de82dd00222eec5d084b317ed00de2e0862508ca03a416e8ba11776))) (q (q (ReplayFast.packedGroup 4 0x43ec55540158b021e6c386818f03ba0b1c88881f8801b008c598801f03fa16ec0068a92802700c4233401182162b0a000c001002208c42ef832b0a26001c2988451002a019c0fc801b08cd004611884510bbe4f7442d817902f648c40878207002607e404a8a090b0a014c175808e8003171422f845d00e6177c02a80c70022159433d855f001e034c00082f306e200e419580d9058a132416e80e7113e1f9439c86c1009a214455d4015846206942ef921d291200542b7805a802b08c42ef81a5243a0cac27f885b0b6216240fe851319ee3374003853104d207e404f84b9012e25447608ed31db2307c0ba81bf045100360018b2d14be00340118257002a16a40c781ef166218cc01083190506177c0d2855f0886152a010c00d0046000c5968a5f04ae005400e82db048207e40668a7b0042004452f85a90006008c0f78b310d1a071c02c8497070a0e04588941315a900862d48003004607bc53d8b310d1a38b456a81c700b20e0c95392771621007603b801d062d005616e82e927162b02006ca5f14f62aac00f8a930132008c0018b3105ca076c596828904760034594872b164500360118b2d16621a342df8ba104ae2b5429b85a90e4601ec38480430da5000e5498001001a0b740118b3100120054555863f000629ec2dd80250d42) (ReplayFast.packedGroup 3 0x7e412b8015008a08ec196862b096e0a2457a4007801a000401a8045003e0ea443c855f235e00540fc8007092e095c196849109720f0403e4007801a000401a801f03f20ba400385350a620c641bd81370025000600f8009002e0154069800f05e6009c2b685650036014406c800105d60abca2b844d03f2030c32e804909fe06948ed845f0cde19d419e80fb1252257c56f832716f61b341de84ce80030bcc00d80d90012006417e80010349006e33d8092802b012c54a400d80462cc40018b2d003e157c52f800d14f617149ee8ad504ae2a4c2c087910f361d9c392801515820bac00e805f058a469412380651652)) (q (ReplayFast.packedGroup 2 0x7e40cb82d704a9003600386b9157e00f453c400b803200d410180070d722afc01e8a79044607e2003c0070002000e34e820303de1ad4001400780462cc2000c1f90002002c2ef4001800e007c000802c800f00340008015000e0044022801f0abe0b6c00e82dd28e6095a003c001001a157c01a80070066) (ReplayFast.packedGroup 1 0x10006002c00481ee8007000c101800703f2001401a91010019001e00c800380062ab40038003152a08ec530803b15f213cc89787d90e42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27958 : (runProg 6 (evenMask 217) (s27958,get4 s27958 0) p27958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h10 h15 h64 h78 h79 h86 h90 h96 h104 h106 h114 h120 h126
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27958 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3988 u78 78) u90 90),Z7357,(R u1 Z7 1)⟩,⟨Z1135,(R Z4851 u78 78),Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z5453,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6494,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4158 u86 86),(R Z7619 u104 104),(R u65 Z207 65)⟩,⟨Z1393,(R (R (R Z4938 u15 15) u79 79) u90 90),Z1393,Z1393⟩,⟨Z2330,(R Z5707 u126 126),Z2330,Z2330⟩,⟨(R Z3101 u128 128),Z6716,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4414 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1634 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2456,Z5978,Z2456,Z2456⟩,⟨Z3498,(R Z6898 u10 10),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R Z4721 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z5201 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R Z7098 u10 10),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4048 u78 78),(R Z7438 u104 104),(R u65 Z31 65)⟩,⟨Z1179,(R Z4873 u78 78),Z1179,Z1179⟩,⟨Z2215,(R Z5494 u114 114),Z2215,Z2215⟩,⟨(R u57 Z2950 57),Z6538,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4226,Z7693,(R Z277 u86 86)⟩,⟨Z1447,(R (R Z4958 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2356,(R Z5760 u106 106),Z2356,Z2356⟩,⟨Z3237,(R Z6744 u10 10),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z564 4),Z4542,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z6046,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3566,Z6992,Z3566,Z3566⟩⟩,⟨⟨Z938,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z938,Z938⟩,⟨Z1935,(R Z5256 u126 126),Z1935,Z1935⟩,⟨(R u117 Z2752 117),Z6294,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3787,(R Z7133 u10 10),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7483,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1274 121),(R Z4902 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,(R Z5550 u106 106),Z2241,Z2241⟩,⟨(R u57 Z3013 57),Z6562,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4290 u90 90) u114 114),Z7751,(R u4 Z341 4)⟩,⟨Z1498,(R (R (R Z4977 u15 15) u79 79) u126 126),Z1498,Z1498⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5796 u114 114),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3331,Z6789,Z3331,Z3331⟩⟩,⟨⟨Z644,(R (R Z4582 u106 106) u126 126),Z644,Z644⟩,⟨Z1782,(R (R Z5074 u86 86) u90 90),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6110 u10 10),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,(R Z7053 u10 10),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4787 u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1974 u104 104),(R Z5332 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6358,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3840,Z7183,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4112 u15 15) u79 79),Z7574,(R u68 Z165 68)⟩,⟨Z1355,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1355,Z1355⟩,⟨(R Z2289 u106 106),(R Z5665 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3063 64),Z6638,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,Z7799,(R u65 Z415 65)⟩,⟨Z1566,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1566,Z1566⟩,⟨Z2429,Z5846,Z2429,Z2429⟩,⟨Z3386,(R Z6842 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z672,(R Z4652 u114 114),Z672,Z672⟩,⟨(R u4 Z1827 4),(R (R Z5150 u86 86) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z6154 u10 10),Z2668,Z2668⟩,⟨Z3689,(R Z7073 u10 10),Z3689,Z3689⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4810 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2029,(R (R (R Z5406 u90 90) u114 114) u126 126),Z2029,Z2029⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z6414,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨Z3880,Z7253,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4009 u78 78) u106 106),Z7373,(R u1 Z18 1)⟩,⟨Z1153,(R Z4858 u78 78),Z1153,Z1153⟩,⟨Z2157,(R Z5466 u106 106),Z2157,Z2157⟩,⟨(R u121 Z2938 121),Z6502,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4170 u86 86),(R Z7646 u104 104),(R u65 Z214 65)⟩,⟨Z1398,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1398,Z1398⟩,⟨Z2344,(R Z5723 u126 126),Z2344,Z2344⟩,⟨Z3105,(R Z6732 u10 10),Z3105,Z3105⟩⟩,⟨⟨Z529,Z4470,Z529,Z529⟩,⟨(R u96 Z1640 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z5990,Z2461,Z2461⟩,⟨Z3530,Z6928,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),(R Z4732 u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),Z5215,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6222,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R Z7113 u10 10),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4056 u15 15) u79 79),(R Z7447 u104 104),Z35⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4880 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2221,Z5502,Z2221,Z2221⟩,⟨(R u57 Z2954 57),(R Z6545 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4248 u126 126),Z7703,(R Z302 u15 15)⟩,⟨Z1471,(R (R Z4963 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2360,(R Z5769 u106 106),Z2360,Z2360⟩,⟨(R Z3258 u128 128),Z6760,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4553 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1706,(R (R (R Z5049 u15 15) u79 79) u126 126),Z1706,Z1706⟩,⟨Z2487,Z6060,Z2487,Z2487⟩,⟨Z3575,Z7005,Z3575,Z3575⟩⟩,⟨⟨Z966,(R (R (R Z4750 u15 15) u78 78) u79 79),Z966,Z966⟩,⟨Z1945,Z5291,Z1945,Z1945⟩,⟨(R u53 Z2760 53),Z6310,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3801,(R Z7140 u10 10),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4086 u15 15) u79 79),Z7492,(R u4 Z148 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z4906 u15 15) u79 79) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z5566 u114 114),Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z6585,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4306 u90 90) u126 126),(R Z7757 u104 104),(R u4 Z351 4)⟩,⟨Z1506,(R (R Z4993 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2401,(R Z5814 u126 126),Z2401,Z2401⟩,⟨Z3341,Z6808,Z3341,Z3341⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4598 u114 114),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1797,(R (R Z5085 u86 86) u90 90),Z1797,Z1797⟩,⟨Z2582,(R Z6122 u10 10),Z2582,Z2582⟩,⟨Z3632,(R Z7057 u10 10),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4792 u78 78) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,(R Z5356 u90 90),Z1982,Z1982⟩,⟨(R u117 Z2844 117),Z6370,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3860,Z7217,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4116 u15 15) u79 79) u126 126),(R Z7582 u104 104),(R u68 Z169 68)⟩,⟨Z1370,(R (R Z4925 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2293,(R (R Z5670 u106 106) u126 126),Z2293,Z2293⟩,⟨(R u64 Z3071 64),(R Z6658 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u126 126),(R Z7819 u104 104),(R u65 Z424 65)⟩,⟨(R u96 Z1580 96),(R (R Z5011 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2435,(R Z5861 u114 114),Z2435,Z2435⟩,⟨Z3427,Z6852,Z3427,Z3427⟩⟩,⟨⟨(R Z678 u10 10),(R Z4674 u114 114),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u4 Z1834 4),(R Z5171 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2699 120),Z6174,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3696,(R Z7077 u10 10),Z3696,Z3696⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2055 u56 56),(R (R Z5415 u90 90) u126 126),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2920 57),Z6424,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3884,(R Z7279 u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u78 78),Z7388,(R u65 Z23 65)⟩,⟨Z1163,(R (R Z4863 u78 78) u106 106),Z1163,Z1163⟩,⟨(R Z2162 u10 10),Z5480,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2942 121),Z6514,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,(R Z4186 u86 86),Z7650,Z228⟩,⟨(R u96 Z1425 96),(R (R (R Z4949 u15 15) u79 79) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2348,(R Z5730 u126 126),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6736 u10 10),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z543,Z4482,Z543,Z543⟩,⟨(R u96 Z1649 96),(R (R (R Z5034 u15 15) u79 79) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2465,Z6002,Z2465,Z2465⟩,⟨Z3539,Z6961,Z3539,Z3539⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4736 u15 15) u78 78) u79 79),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1911 117),Z5227,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),Z6250,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3775,(R Z7120 u10 10),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4064 u15 15) u79 79),(R Z7455 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z4887 u78 78) u126 126),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2228,Z5529,Z2228,Z2228⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨(R Z329 u79 79),(R Z4258 u90 90),Z7734,(R Z329 u79 79)⟩,⟨Z1476,(R (R Z4968 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2364,(R (R Z5778 u106 106) u114 114),Z2364,Z2364⟩,⟨Z3263,Z6774,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z587 68),(R Z4562 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1734,(R (R (R Z5056 u15 15) u79 79) u126 126),Z1734,Z1734⟩,⟨(R (R Z2504 u104 104) u128 128),Z6070,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3585,Z7031,Z3585,Z3585⟩⟩,⟨⟨Z970,(R (R Z4768 u78 78) u90 90),Z970,Z970⟩,⟨Z1957,(R (R Z5301 u114 114) u126 126),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6326 u104 104),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3808,(R Z7154 u10 10),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4094 u15 15) u79 79),Z7517,(R u4 Z154 4)⟩,⟨(R Z1311 u10 10),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2268,(R (R Z5575 u114 114) u126 126),Z2268,Z2268⟩,⟨(R u121 Z3037 121),Z6602,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4328,Z7763,(R u68 Z365 68)⟩,⟨Z1510,(R (R Z4997 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2406,Z5822,Z2406,Z2406⟩,⟨Z3355,(R Z6823 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z655,(R Z4616 u126 126),Z655,Z655⟩,⟨Z1813,(R (R Z5100 u86 86) u126 126),Z1813,Z1813⟩,⟨Z2634,(R Z6132 u10 10),Z2634,Z2634⟩,⟨Z3642,(R Z7063 u10 10),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,(R (R Z5381 u90 90) u106 106),Z2014,Z2014⟩,⟨(R u117 Z2848 117),Z6382,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3868,Z7224,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4126 u86 86) u90 90),Z7589,(R u68 Z173 68)⟩,⟨Z1378,(R (R Z4929 u15 15) u79 79),Z1378,Z1378⟩,⟨Z2316,(R Z5678 u126 126),Z2316,Z2316⟩,⟨Z3087,Z6673,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R Z7837 u104 104),(R u65 Z431 65)⟩,⟨(R u96 Z1586 96),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2444,(R Z5872 u126 126),Z2444,Z2444⟩,⟨Z3446,(R Z6871 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4688 u114 114) u126 126),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R (R Z5182 u86 86) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u114 114),Z6190,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3718,(R Z7082 u10 10),Z3718,Z3718⟩⟩,⟨⟨Z1088,(R Z4841 u78 78),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5425 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),Z6434,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z3899 u15 15) u79 79),Z7302,(R (R Z3899 u15 15) u79 79),(R (R Z3899 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4038 u78 78),Z7424,(R u65 Z27 65)⟩,⟨Z1172,(R Z4868 u78 78),Z1172,Z1172⟩,⟨Z2196,(R Z5488 u114 114),Z2196,Z2196⟩,⟨Z2946,Z6533,Z2946,Z2946⟩⟩,⟨⟨Z250,Z4200,Z7663,Z250⟩,⟨Z1430,(R (R Z4954 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2352,Z5751,Z2352,Z2352⟩,⟨(R u64 Z3174 64),(R Z6740 u10 10),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4494,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5039 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2469,Z6018,Z2469,Z2469⟩,⟨Z3547,Z6972,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1924,(R Z5233 u126 126),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z6270 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3782,(R Z7128 u10 10),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4074 u15 15) u79 79),(R Z7475 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1235,(R (R Z4893 u78 78) u114 114),Z1235,Z1235⟩,⟨Z2237,(R Z5536 u114 114),Z2237,Z2237⟩,⟨(R u57 Z3003 57),Z6557,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z334,(R (R Z4274 u90 90) u106 106),Z7739,Z334⟩,⟨Z1490,(R (R Z4972 u15 15) u79 79),Z1490,Z1490⟩,⟨Z2368,(R (R Z5788 u106 106) u126 126),Z2368,Z2368⟩,⟨(R u64 Z3276 64),Z6782,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z595,(R (R Z4568 u106 106) u114 114),Z595,Z595⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5063 u86 86) u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6086,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3591,(R Z7042 u10 10),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z982 4),(R Z4775 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,(R Z5320 u90 90),Z1970,Z1970⟩,⟨(R u53 Z2820 53),Z6340,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3833,(R (R Z7160 u10 10) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7535,(R u68 Z161 68)⟩,⟨Z1341,(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),Z1341,Z1341⟩,⟨Z2276,Z5656,Z2276,Z2276⟩,⟨(R u121 Z3041 121),Z6618,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4340,(R Z7783 u104 104),(R u68 Z377 68)⟩,⟨Z1520,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1520,Z1520⟩,⟨Z2413,(R Z5838 u114 114),Z2413,Z2413⟩,⟨Z3380,Z6835,Z3380,Z3380⟩⟩,⟨⟨Z662,Z4638,Z662,Z662⟩,⟨Z1817,(R Z5112 u86 86),Z1817,Z1817⟩,⟨Z2660,(R Z6144 u10 10),Z2660,Z2660⟩,⟨Z3671,(R Z7069 u10 10),Z3671,Z3671⟩⟩,⟨⟨Z1023,(R (R Z4803 u78 78) u106 106),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R (R Z5397 u90 90) u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6406,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,⟨Z3876,Z7244,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4136 u86 86),Z7594,(R u1 Z180 1)⟩,⟨Z1389,(R (R Z4934 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2322,Z5686,Z2322,Z2322⟩,⟨Z3094,Z6690,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4398 u114 114),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1594,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1594,Z1594⟩,⟨(R Z2451 u79 79),Z5962,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3470,(R Z6887 u10 10),Z3470,Z3470⟩⟩,⟨⟨(R u96 Z803 96),(R Z4702 u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1860 68),(R Z5191 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6196,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,(R Z7087 u10 10),Z3725,Z3725⟩⟩,⟨⟨Z1100,(R Z4846 u78 78),Z1100,Z1100⟩,⟨(R u121 Z2121 121),Z5447,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),Z6456,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R (R Z3974 u15 15) u78 78) u79 79),Z7327,(R (R (R Z3974 u15 15) u78 78) u79 79),(R (R (R Z3974 u15 15) u78 78) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u78 78),Z7358,(R u1 Z12 1)⟩,⟨Z1137,(R (R Z4853 u78 78) u114 114),Z1137,Z1137⟩,⟨(R Z2131 u106 106),Z5456,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z6496,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4162 u86 86),Z7633,(R u65 Z208 65)⟩,⟨Z1394,(R (R (R Z4940 u15 15) u79 79) u90 90),Z1394,Z1394⟩,⟨Z2334,(R Z5716 u106 106),Z2334,Z2334⟩,⟨Z3102,Z6719,Z3102,Z3102⟩⟩,⟨⟨Z517,(R Z4416 u126 126),Z517,Z517⟩,⟨(R u96 Z1635 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u64 Z2457 64),Z5982,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3501,Z6904,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4722 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),(R Z5207 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),(R Z6210 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3735,(R Z7099 u10 10),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4050 u15 15) u79 79) u86 86),Z7439,(R u65 Z32 65)⟩,⟨Z1180,(R (R Z4874 u78 78) u126 126),Z1180,Z1180⟩,⟨Z2216,(R Z5496 u114 114),Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z6541,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4230 u114 114),Z7695,(R (R Z279 u78 78) u86 86)⟩,⟨Z1453,(R (R Z4959 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2357,(R Z5761 u106 106),Z2357,Z2357⟩,⟨Z3254,(R Z6745 u10 10),Z3254,Z3254⟩⟩,⟨⟨(R u4 Z566 4),(R Z4546 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5045 u15 15) u79 79) u114 114) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),Z6050,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3568,(R Z6995 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z958,(R (R (R Z4746 u15 15) u78 78) u79 79),Z958,Z958⟩,⟨Z1937,(R Z5268 u106 106),Z1937,Z1937⟩,⟨Z2753,Z6298,Z2753,Z2753⟩,⟨Z3789,(R Z7134 u10 10),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7484,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1276 121),(R (R Z4903 u78 78) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z5552,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z6570,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4292 u90 90) u114 114),(R Z7754 u104 104),(R u4 Z345 4)⟩,⟨Z1499,(R (R Z4978 u15 15) u79 79),Z1499,Z1499⟩,⟨(R (R Z2398 u78 78) u126 126),Z5797,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3333,Z6790,Z3333,Z3333⟩⟩,⟨⟨Z645,(R (R Z4584 u106 106) u126 126),Z645,Z645⟩,⟨Z1787,(R (R Z5076 u86 86) u90 90),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6112 u10 10),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3611,(R Z7054 u10 10),Z3611,Z3611⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4788 u78 78) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,(R Z5333 u90 90),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6361,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3841,Z7197,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4113 u15 15) u79 79) u126 126),Z7575,(R u68 Z166 68)⟩,⟨Z1358,(R (R (R Z4921 u15 15) u79 79) u90 90),Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R (R Z5666 u106 106) u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3064 64),Z6642,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R Z7805 u104 104),(R u65 Z418 65)⟩,⟨Z1568,(R (R Z5007 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2430,(R Z5852 u126 126),Z2430,Z2430⟩,⟨Z3422,Z6843,Z3422,Z3422⟩⟩,⟨⟨(R Z675 u10 10),Z4662,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u4 Z1828 4),(R Z5158 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,(R Z6158 u10 10),Z2690,Z2690⟩,⟨Z3690,(R Z7074 u10 10),Z3690,Z3690⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z4811 u78 78) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,(R (R Z5407 u90 90) u114 114),Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z6416,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3881,Z7254,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4012 u78 78) u106 106),Z7379,(R u65 Z20 65)⟩,⟨Z1158,(R (R Z4860 u78 78) u106 106),Z1158,Z1158⟩,⟨(R Z2158 u10 10),(R Z5472 u106 106),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u121 Z2939 121),Z6508,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4172 u86 86),Z7647,(R u65 Z218 65)⟩,⟨Z1409,(R (R (R Z4944 u15 15) u79 79) u90 90),Z1409,Z1409⟩,⟨Z2345,Z5724,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6733 u10 10),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z535,(R Z4474 u106 106),Z535,Z535⟩,⟨(R u96 Z1643 96),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2462 64),Z5994,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3531,Z6934,Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),Z859,Z859⟩,⟨(R u117 Z1905 117),Z5219,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6234,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R Z7114 u10 10),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4058 u15 15) u79 79) u90 90),Z7448,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4881 u78 78) u126 126),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2222,(R Z5506 u126 126),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z6546 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4250,(R Z7718 u104 104),(R Z303 u15 15)⟩,⟨Z1472,(R (R (R Z4964 u15 15) u79 79) u126 126),Z1472,Z1472⟩,⟨Z2361,(R (R Z5772 u106 106) u126 126),Z2361,Z2361⟩,⟨(R Z3259 u128 128),Z6764,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4557 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R (R Z5050 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2493,Z6061,Z2493,Z2493⟩,⟨Z3577,Z7006,Z3577,Z3577⟩⟩,⟨⟨Z967,(R (R Z4756 u78 78) u86 86),Z967,Z967⟩,⟨Z1946,(R Z5292 u114 114),Z1946,Z1946⟩,⟨(R u53 Z2761 53),Z6314,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3803,(R Z7141 u10 10),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4088 u15 15) u79 79),Z7496,(R u4 Z149 4)⟩,⟨(R Z1282 u90 90),(R (R (R Z4907 u15 15) u79 79) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2254,Z5567,Z2254,Z2254⟩,⟨(R u121 Z3028 121),Z6588,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4310 u90 90),Z7759,(R u4 Z352 4)⟩,⟨Z1507,(R (R Z4994 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2402,(R Z5816 u126 126),Z2402,Z2402⟩,⟨Z3351,Z6813,Z3351,Z3351⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4600 u114 114),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1799,(R (R Z5087 u86 86) u90 90),Z1799,Z1799⟩,⟨Z2585,(R Z6126 u10 10),Z2585,Z2585⟩,⟨Z3637,(R Z7058 u10 10),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R (R Z5375 u90 90) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z6372,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3861,Z7219,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4118 u15 15) u79 79),Z7584,(R u68 Z170 68)⟩,⟨Z1373,(R (R Z4926 u15 15) u79 79),Z1373,Z1373⟩,⟨(R Z2294 u106 106),(R Z5671 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3072,(R Z6662 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),Z4366,Z7827,(R u65 Z427 65)⟩,⟨(R u96 Z1581 96),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2438,(R (R Z5862 u114 114) u126 126),Z2438,Z2438⟩,⟨Z3428,Z6860,Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4676 u114 114),Z758,Z758⟩,⟨(R u4 Z1836 4),(R (R Z5176 u86 86) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,Z6178,Z2700,Z2700⟩,⟨Z3707,(R Z7078 u10 10),Z3707,Z3707⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4817 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2056 u56 56),(R Z5416 u90 90),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2921 57),(R Z6426 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3885,Z7296,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4026 u78 78) u114 114),Z7392,(R u65 Z24 65)⟩,⟨Z1165,(R (R Z4865 u78 78) u106 106),Z1165,Z1165⟩,⟨Z2189,Z5481,Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z6518,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z237,(R Z4190 u90 90),Z7656,Z237⟩,⟨(R u96 Z1426 96),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2349,Z5731,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6737 u10 10),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4486,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5035 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 Z2466 64),(R Z6006 u104 104),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3540,Z6962,Z3540,Z3540⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R (R Z4737 u15 15) u78 78) u79 79),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u117 Z1913 117),Z5228,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6253,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3776,(R Z7123 u10 10),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4066 u15 15) u79 79),Z7456,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u120 Z1218 120),(R Z4888 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2233,(R Z5530 u126 126),Z2233,Z2233⟩,⟨(R u57 Z3000 57),Z6552,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z330,(R Z4260 u90 90),(R Z7735 u104 104),Z330⟩,⟨Z1479,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1479,Z1479⟩,⟨Z2365,(R Z5782 u106 106),Z2365,Z2365⟩,⟨(R u64 Z3265 64),Z6775,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4563 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1735,(R Z5058 u86 86),Z1735,Z1735⟩,⟨(R (R Z2505 u104 104) u128 128),Z6074,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3586,(R Z7038 u10 10),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z973 4),(R Z4769 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,(R Z5310 u126 126),Z1959,Z1959⟩,⟨(R u53 Z2817 53),Z6330,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3809,(R Z7155 u10 10),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4096 u15 15) u79 79),Z7522,(R u4 Z158 4)⟩,⟨(R Z1312 u10 10),(R (R (R Z4912 u15 15) u79 79) u86 86),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2273,(R Z5576 u114 114),Z2273,Z2273⟩,⟨(R u121 Z3038 121),(R Z6606 u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4330 u106 106),Z7772,(R u68 Z366 68)⟩,⟨Z1517,(R (R Z4999 u15 15) u79 79),Z1517,Z1517⟩,⟨Z2407,Z5831,Z2407,Z2407⟩,⟨Z3357,Z6825,Z3357,Z3357⟩⟩,⟨⟨Z656,Z4620,Z656,Z656⟩,⟨Z1814,(R Z5101 u86 86),Z1814,Z1814⟩,⟨Z2635,(R Z6134 u10 10),Z2635,Z2635⟩,⟨Z3645,(R Z7064 u10 10),Z3645,Z3645⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4798 u78 78) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2018,(R (R Z5388 u90 90) u126 126),Z2018,Z2018⟩,⟨(R u120 Z2892 120),Z6386,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3873,Z7228,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4128 u86 86) u90 90),(R Z7591 u104 104),(R u68 Z174 68)⟩,⟨Z1379,(R (R Z4930 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2318,Z5680,Z2318,Z2318⟩,⟨Z3088,Z6674,Z3088,Z3088⟩⟩,⟨⟨Z436,(R Z4382 u106 106),Z7843,Z436⟩,⟨(R u96 Z1588 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2448,Z5927,Z2448,Z2448⟩,⟨Z3452,Z6874,Z3452,Z3452⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4690 u114 114),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),(R (R Z5185 u86 86) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6192,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3719,(R Z7084 u10 10),Z3719,Z3719⟩⟩,⟨⟨Z1090,(R Z4842 u78 78),Z1090,Z1090⟩,⟨(R u57 Z2091 57),Z5428,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2927 57),Z6450,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3903 u86 86),Z7303,(R Z3903 u86 86),(R Z3903 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4042 u78 78) u126 126),(R Z7428 u104 104),(R u65 Z28 65)⟩,⟨Z1176,(R Z4869 u78 78),Z1176,Z1176⟩,⟨Z2198,Z5489,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6534,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z251,Z4206,(R Z7674 u104 104),Z251⟩,⟨(R u96 Z1438 96),(R (R Z4955 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2353,(R Z5752 u126 126),Z2353,Z2353⟩,⟨Z3183,(R Z6741 u10 10),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z554 4),Z4502,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5040 u15 15) u79 79) u126 126),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2470 64),Z6022,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3548,Z6978,Z3548,Z3548⟩⟩,⟨⟨Z917,(R (R (R Z4742 u15 15) u78 78) u79 79),Z917,Z917⟩,⟨Z1929,Z5234,Z1929,Z1929⟩,⟨(R u117 Z2749 117),Z6278,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3783,(R Z7129 u10 10),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4076 u15 15) u79 79),(R Z7476 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z4896 u78 78) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R Z5540 u126 126),Z2238,Z2238⟩,⟨(R u57 Z3010 57),Z6558,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4281 u90 90),(R Z7742 u104 104),(R u4 Z335 4)⟩,⟨Z1495,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1495,Z1495⟩,⟨Z2376,Z5789,Z2376,Z2376⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6783,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z599,(R Z4570 u106 106),Z599,Z599⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5066 u86 86),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6090,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3593,(R Z7043 u10 10),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z984 4),(R Z4783 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1971 u104 104),(R (R Z5325 u90 90) u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2821 53),Z6342,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3835,(R Z7163 u10 10),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4102 u15 15) u79 79),Z7542,(R u68 Z162 68)⟩,⟨Z1346,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1346,Z1346⟩,⟨Z2278,(R Z5657 u114 114),Z2278,Z2278⟩,⟨Z3050,Z6622,Z3050,Z3050⟩⟩,⟨⟨(R Z384 u104 104),Z4341,Z7787,(R Z384 u104 104)⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R Z5003 u15 15) u79 79),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126)⟩,⟨Z2415,(R (R Z5841 u114 114) u126 126),Z2415,Z2415⟩,⟨Z3382,Z6839,Z3382,Z3382⟩⟩,⟨⟨Z666,(R Z4642 u126 126),Z666,Z666⟩,⟨Z1818,(R (R Z5113 u86 86) u126 126),Z1818,Z1818⟩,⟨Z2661,(R (R Z6146 u10 10) u104 104),Z2661,Z2661⟩,⟨Z3674,(R Z7070 u10 10),Z3674,Z3674⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4804 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2026 u104 104),(R (R Z5401 u90 90) u126 126),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6409,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,⟨Z3877,Z7248,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4142 u86 86),(R Z7599 u104 104),(R u1 Z186 1)⟩,⟨Z1390,(R (R (R Z4935 u15 15) u79 79) u126 126),Z1390,Z1390⟩,⟨Z2323,(R Z5691 u126 126),Z2323,Z2323⟩,⟨Z3098,Z6692,Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4400 u114 114),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1597,(R (R Z5021 u15 15) u79 79),Z1597,Z1597⟩,⟨(R Z2452 u79 79),Z5966,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3471,(R Z6891 u10 10),Z3471,Z3471⟩⟩,⟨⟨(R u96 Z804 96),(R Z4704 u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1864 68),(R (R Z5192 u86 86) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6198,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,(R Z7091 u10 10),Z3727,Z3727⟩⟩,⟨⟨Z1101,(R (R Z4847 u78 78) u126 126),Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z5449,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R Z6470 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R (R (R Z3976 u15 15) u78 78) u79 79),Z7333,(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4004 u78 78),Z7359,(R u1 Z13 1)⟩,⟨Z1146,(R Z4854 u78 78),Z1146,Z1146⟩,⟨Z2138,(R Z5462 u126 126),Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z6498,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4163 u86 86),Z7644,(R u65 Z212 65)⟩,⟨Z1396,(R (R (R Z4941 u15 15) u79 79) u90 90),Z1396,Z1396⟩,⟨Z2336,Z5717,Z2336,Z2336⟩,⟨(R Z3103 u128 128),Z6721,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),Z4418,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1637 96),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2459,Z5986,Z2459,Z2459⟩,⟨Z3503,Z6907,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),Z4726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),Z5208,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6214,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R Z7103 u10 10),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7440,(R u65 Z33 65)⟩,⟨Z1181,(R Z4875 u78 78),Z1181,Z1181⟩,⟨Z2219,(R (R Z5497 u114 114) u126 126),Z2219,Z2219⟩,⟨(R u57 Z2952 57),Z6542,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4232 u114 114),(R Z7699 u104 104),(R (R Z280 u78 78) u86 86)⟩,⟨Z1469,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1469,Z1469⟩,⟨Z2358,(R (R Z5766 u106 106) u126 126),Z2358,Z2358⟩,⟨Z3256,(R Z6746 u10 10),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z574 68),(R Z4548 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z6052,Z2481,Z2481⟩,⟨Z3570,Z6997,Z3570,Z3570⟩⟩,⟨⟨Z961,(R (R (R Z4748 u15 15) u78 78) u79 79),Z961,Z961⟩,⟨Z1939,(R Z5279 u114 114),Z1939,Z1939⟩,⟨(R u53 Z2758 53),Z6306,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3792,(R Z7138 u10 10),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7490,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z5559,Z2243,Z2243⟩,⟨(R u57 Z3015 57),(R Z6578 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4296 u90 90),(R Z7755 u104 104),(R u4 Z346 4)⟩,⟨Z1500,(R (R Z4991 u15 15) u79 79),Z1500,Z1500⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5800 u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3337,Z6796,Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4586 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1788,(R (R Z5079 u86 86) u90 90),Z1788,Z1788⟩,⟨Z2576,(R Z6114 u10 10),Z2576,Z2576⟩,⟨Z3613,(R Z7055 u10 10),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1976 u104 104),(R (R Z5338 u90 90) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6362,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3854,Z7198,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4114 u15 15) u79 79) u126 126),Z7578,(R u68 Z167 68)⟩,⟨Z1363,(R (R Z4922 u15 15) u79 79),Z1363,Z1363⟩,⟨(R Z2291 u106 106),(R Z5667 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3069 64),Z6644,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4358,Z7808,(R u65 Z421 65)⟩,⟨Z1571,(R (R Z5009 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2432,(R (R Z5855 u114 114) u126 126),Z2432,Z2432⟩,⟨Z3424,Z6844,Z3424,Z3424⟩⟩,⟨⟨Z676,(R Z4666 u126 126),Z676,Z676⟩,⟨(R u4 Z1831 4),(R (R Z5163 u86 86) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2697 120),(R Z6162 u10 10),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3691,(R Z7075 u10 10),Z3691,Z3691⟩⟩,⟨⟨(R u117 Z1065 117),(R Z4812 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,(R (R Z5410 u90 90) u126 126),Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6418,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3882,(R Z7259 u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u78 78),(R Z7383 u104 104),(R u65 Z21 65)⟩,⟨Z1160,(R (R Z4861 u78 78) u106 106),Z1160,Z1160⟩,⟨(R Z2159 u10 10),Z5476,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2940 121),(R Z6510 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4178 u86 86),Z7648,(R u65 Z219 65)⟩,⟨(R Z1419 u32 32),(R (R (R Z4945 u15 15) u79 79) u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2346,Z5725,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6734 u10 10),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4476 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1644 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2463,Z5998,Z2463,Z2463⟩,⟨Z3534,(R Z6940 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z873,(R (R (R Z4734 u15 15) u78 78) u79 79),Z873,Z873⟩,⟨(R u117 Z1907 117),(R Z5220 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6238,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R Z7118 u10 10),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4060 u15 15) u79 79) u90 90),Z7449,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1213 96),(R Z4882 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2223,Z5507,Z2223,Z2223⟩,⟨(R u57 Z2956 57),(R Z6548 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z317,Z4252,(R Z7719 u104 104),Z317⟩,⟨Z1473,(R (R Z4965 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2362,(R Z5773 u106 106),Z2362,Z2362⟩,⟨(R Z3260 u128 128),Z6768,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4558 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1720,(R (R (R Z5054 u15 15) u79 79) u126 126),Z1720,Z1720⟩,⟨(R (R Z2501 u104 104) u128 128),Z6062,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3579,Z7018,Z3579,Z3579⟩⟩,⟨⟨Z968,(R (R Z4761 u78 78) u86 86),Z968,Z968⟩,⟨Z1949,(R Z5296 u126 126),Z1949,Z1949⟩,⟨(R u53 Z2762 53),Z6318,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3805,(R Z7142 u10 10),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4090 u15 15) u79 79),Z7502,(R u4 Z151 4)⟩,⟨Z1299,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1299,Z1299⟩,⟨Z2264,(R Z5570 u126 126),Z2264,Z2264⟩,⟨(R u121 Z3029 121),Z6592,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4316,Z7760,(R u4 Z353 4)⟩,⟨Z1508,(R (R Z4995 u15 15) u79 79),Z1508,Z1508⟩,⟨Z2403,(R Z5817 u114 114),Z2403,Z2403⟩,⟨Z3352,Z6819,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u79 79),Z4604,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1802,(R (R Z5092 u86 86) u106 106),Z1802,Z1802⟩,⟨Z2613,(R Z6129 u10 10),Z2613,Z2613⟩,⟨Z3639,(R Z7059 u10 10),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4794 u78 78) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z6376,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3864,(R Z7221 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4120 u15 15) u79 79),Z7586,(R u68 Z171 68)⟩,⟨Z1375,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1375,Z1375⟩,⟨Z2295,Z5675,Z2295,Z2295⟩,⟨Z3076,(R Z6664 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z428 65),Z4368,(R Z7833 u104 104),(R u65 Z428 65)⟩,⟨(R u96 Z1583 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2439,Z5867,Z2439,Z2439⟩,⟨Z3430,Z6865,Z3430,Z3430⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4682 u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),(R Z5177 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2709 120),Z6182,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3710,(R Z7079 u10 10),Z3710,Z3710⟩⟩,⟨⟨Z1077,(R Z4823 u78 78),Z1077,Z1077⟩,⟨Z2083,(R (R Z5417 u90 90) u126 126),Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z6428 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3886,Z7297,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4028 u78 78) u114 114),Z7407,(R u65 Z25 65)⟩,⟨Z1166,(R (R (R Z4866 u78 78) u106 106) u126 126),Z1166,Z1166⟩,⟨Z2193,Z5483,Z2193,Z2193⟩,⟨(R u121 Z2944 121),Z6520,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z243,Z4194,Z7657,Z243⟩,⟨(R u96 Z1427 96),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2350,Z5737,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6738 u10 10),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4488,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z5036 u15 15) u79 79) u114 114),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2467,Z6010,Z2467,Z2467⟩,⟨Z3543,Z6967,Z3543,Z3543⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z4739 u15 15) u78 78) u79 79),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u117 Z1914 117),(R Z5229 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6254,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3778,(R Z7124 u10 10),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4068 u15 15) u79 79),Z7464,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4891 u78 78) u114 114),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2234,Z5531,Z2234,Z2234⟩,⟨(R u57 Z3001 57),Z6553,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4266 u90 90),Z7737,(R Z332 u79 79)⟩,⟨Z1481,(R (R Z4970 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2366,(R (R Z5786 u106 106) u126 126),Z2366,Z2366⟩,⟨(R u64 Z3267 64),Z6776,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4564 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1736,(R Z5059 u86 86),Z1736,Z1736⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6078 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3587,(R Z7039 u10 10),Z3587,Z3587⟩⟩,⟨⟨(R u4 Z976 4),(R Z4773 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,Z5311,Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z6334,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3823,(R (R Z7158 u10 10) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4097 u15 15) u79 79) u114 114),(R Z7525 u104 104),(R u68 Z159 68)⟩,⟨(R Z1313 u10 10),(R (R (R Z4913 u15 15) u79 79) u86 86),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2274,Z5585,Z2274,Z2274⟩,⟨(R u121 Z3039 121),Z6610,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4334,Z7778,(R u68 Z371 68)⟩,⟨Z1518,(R (R (R Z5000 u15 15) u79 79) u126 126),Z1518,Z1518⟩,⟨Z2409,(R Z5835 u126 126),Z2409,Z2409⟩,⟨Z3359,Z6830,Z3359,Z3359⟩⟩,⟨⟨Z660,(R Z4626 u114 114),Z660,Z660⟩,⟨Z1815,(R Z5108 u86 86),Z1815,Z1815⟩,⟨Z2639,(R Z6138 u10 10),Z2639,Z2639⟩,⟨Z3647,(R Z7065 u10 10),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4799 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,(R Z5389 u90 90),Z2021,Z2021⟩,⟨(R u120 Z2898 120),Z6394,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3874,Z7238,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z175,(R Z4130 u86 86),Z7592,Z175⟩,⟨Z1384,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1384,Z1384⟩,⟨Z2319,Z5684,Z2319,Z2319⟩,⟨Z3092,Z6678,Z3092,Z3092⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4386,Z7849,(R (R Z487 u78 78) u90 90)⟩,⟨Z1590,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1590,Z1590⟩,⟨(R Z2449 u79 79),Z5954,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3456,Z6878,Z3456,Z3456⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4692 u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1854 68),(R Z5186 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6193,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3721,(R Z7085 u10 10),Z3721,Z3721⟩⟩,⟨⟨Z1093,(R (R Z4843 u78 78) u114 114),Z1093,Z1093⟩,⟨(R u57 Z2093 57),Z5430,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2928 57),Z6453,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3970,Z7304,Z3970,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u78 78) u126 126),Z7430,(R u65 Z29 65)⟩,⟨Z1177,(R (R Z4870 u78 78) u114 114),Z1177,Z1177⟩,⟨Z2207,(R Z5492 u126 126),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6536,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z258,(R Z4214 u106 106),Z7688,Z258⟩,⟨(R u96 Z1439 96),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2354,(R Z5754 u106 106),Z2354,Z2354⟩,⟨Z3211,(R (R Z6742 u10 10) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),(R Z4506 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R (R Z5041 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2471 64),Z6034,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3550,Z6979,Z3550,Z3550⟩⟩,⟨⟨Z926,(R (R (R Z4743 u15 15) u78 78) u79 79),Z926,Z926⟩,⟨Z1931,Z5249,Z1931,Z1931⟩,⟨(R u117 Z2750 117),Z6280,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3784,(R (R Z7131 u10 10) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4078 u15 15) u79 79),Z7479,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),(R Z4897 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z5541,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z6560,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4282 u90 90),(R Z7748 u104 104),(R u4 Z339 4)⟩,⟨Z1496,(R (R Z4974 u15 15) u79 79),Z1496,Z1496⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5794 u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3317,(R Z6787 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4577 u106 106),Z609,Z609⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5071 u86 86) u126 126),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6092,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3594,(R Z7044 u10 10),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4784 u78 78) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1972 u104 104),(R Z5326 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2822 53),Z6350,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3837,(R Z7167 u10 10),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4104 u15 15) u79 79),Z7561,(R u68 Z163 68)⟩,⟨Z1347,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1347,Z1347⟩,⟨Z2285,(R Z5663 u106 106),Z2285,Z2285⟩,⟨Z3052,(R Z6630 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z387,Z4344,Z7788,Z387⟩,⟨Z1553,(R (R Z5004 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2418,(R Z5842 u114 114),Z2418,Z2418⟩,⟨Z3384,Z6840,Z3384,Z3384⟩⟩,⟨⟨Z667,(R Z4644 u126 126),Z667,Z667⟩,⟨(R u4 Z1822 4),(R Z5114 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R (R Z6148 u10 10) u104 104),Z2665,Z2665⟩,⟨Z3675,(R Z7071 u10 10),Z3675,Z3675⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4806 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2027 u104 104),(R Z5402 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6410,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨Z3878,Z7250,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4150 u86 86) u106 106),Z7601,(R u65 Z202 65)⟩,⟨Z1391,(R (R Z4936 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2325,(R Z5705 u126 126),Z2325,Z2325⟩,⟨(R Z3099 u128 128),Z6694,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z493,Z4402,Z493,Z493⟩,⟨(R Z1605 u79 79),(R (R Z5022 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2453 u79 79),Z5970,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3472,(R Z6896 u10 10),Z3472,Z3472⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4706,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1865 u104 104),(R Z5196 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2731 53),Z6200,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R Z7092 u10 10),Z3729,Z3729⟩⟩,⟨⟨Z1129,(R Z4848 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5451,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6478,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z3978 u78 78) u86 86),Z7344,(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4008 u78 78),Z7365,(R u1 Z15 1)⟩,⟨Z1151,(R (R Z4857 u78 78) u126 126),Z1151,Z1151⟩,⟨Z2147,Z5463,Z2147,Z2147⟩,⟨(R u121 Z2937 121),Z6500,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4166 u86 86) u114 114),Z7645,(R u65 Z213 65)⟩,⟨Z1397,(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),Z1397,Z1397⟩,⟨Z2342,Z5718,Z2342,Z2342⟩,⟨(R Z3104 u128 128),(R Z6725 u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z523,Z4420,Z523,Z523⟩,⟨(R u96 Z1638 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2460 64),Z5989,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3527,Z6908,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z851 65),(R Z4730 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),Z5213,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6218,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7108 u10 10),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4054 u15 15) u79 79),Z7444,(R u65 Z34 65)⟩,⟨Z1182,(R Z4876 u78 78),Z1182,Z1182⟩,⟨Z2220,(R Z5498 u114 114),Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z6544,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z281,(R Z4246 u126 126),Z7701,Z281⟩,⟨Z1470,(R (R Z4961 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2359,(R (R Z5768 u106 106) u114 114),Z2359,Z2359⟩,⟨Z3257,Z6759,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z577 68),Z4552,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),(R (R Z5048 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z6054,Z2484,Z2484⟩,⟨Z3574,Z6998,Z3574,Z3574⟩⟩,⟨⟨Z964,(R (R (R (R Z4749 u15 15) u78 78) u79 79) u126 126),Z964,Z964⟩,⟨Z1942,(R Z5283 u126 126),Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z6309,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3799,(R (R Z7139 u10 10) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4085 u15 15) u79 79),Z7491,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5564 u126 126),Z2245,Z2245⟩,⟨(R u121 Z3026 121),Z6582,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4302 u90 90),(R Z7756 u104 104),(R u4 Z347 4)⟩,⟨Z1505,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1505,Z1505⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z5801,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3339,(R Z6800 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4596,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1789,(R (R Z5081 u86 86) u90 90),Z1789,Z1789⟩,⟨Z2581,(R Z6118 u10 10),Z2581,Z2581⟩,⟨Z3620,(R Z7056 u10 10),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4790 u78 78) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,(R Z5339 u90 90),Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z6366,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3859,Z7205,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4115 u15 15) u79 79) u126 126),Z7580,(R u68 Z168 68)⟩,⟨Z1367,(R (R Z4923 u15 15) u79 79),Z1367,Z1367⟩,⟨(R Z2292 u106 106),(R Z5669 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3070 64),(R Z6654 u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4362 u126 126),Z7812,(R u65 Z422 65)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z5010 u15 15) u79 79) u126 126),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2433,(R Z5856 u114 114),Z2433,Z2433⟩,⟨Z3425,Z6851,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u10 10),(R Z4668 u126 126),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u4 Z1833 4),(R (R Z5170 u86 86) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2698 120),Z6170,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3692,(R (R Z7076 u10 10) u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4815 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u56 56),(R Z5411 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2918 57),Z6422,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3883,Z7261,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4017 u78 78),(R Z7384 u104 104),(R u65 Z22 65)⟩,⟨Z1161,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1161,Z1161⟩,⟨(R Z2161 u10 10),Z5478,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2941 121),(R Z6512 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z225,(R (R Z4182 u86 86) u126 126),Z7649,Z225⟩,⟨(R Z1420 u32 32),(R (R (R Z4947 u15 15) u79 79) u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2347,Z5729,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6735 u10 10),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4478,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1646 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2464 64),Z5999,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3538,Z6942,Z3538,Z3538⟩⟩,⟨⟨Z882,(R (R (R (R Z4735 u15 15) u78 78) u79 79) u90 90),Z882,Z882⟩,⟨(R u117 Z1909 117),(R Z5225 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6242,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,(R Z7119 u10 10),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4062 u15 15) u79 79),Z7450,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1216 96),(R (R Z4883 u78 78) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2224,(R Z5508 u126 126),Z2224,Z2224⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u114 114) u126 126),Z6549,(R (R (R (R Z2998 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4254 u90 90),Z7733,(R Z328 u79 79)⟩,⟨Z1474,(R (R Z4967 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2363,(R (R Z5776 u106 106) u114 114),Z2363,Z2363⟩,⟨(R Z3261 u128 128),Z6769,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4561 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1729,(R (R Z5055 u15 15) u79 79),Z1729,Z1729⟩,⟨(R Z2503 u128 128),Z6064,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3583,(R Z7023 u104 104),Z3583,Z3583⟩⟩,⟨⟨Z969,(R (R Z4767 u78 78) u86 86),Z969,Z969⟩,⟨Z1950,Z5297,Z1950,Z1950⟩,⟨(R u53 Z2763 53),Z6322,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3806,(R Z7148 u10 10),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4092 u15 15) u79 79),Z7512,(R u4 Z152 4)⟩,⟨Z1310,(R (R (R Z4910 u15 15) u79 79) u86 86),Z1310,Z1310⟩,⟨Z2267,Z5571,Z2267,Z2267⟩,⟨(R u121 Z3036 121),Z6594,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4322,Z7761,(R u68 Z361 68)⟩,⟨Z1509,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1509,Z1509⟩,⟨Z2404,(R Z5821 u126 126),Z2404,Z2404⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩,⟨⟨Z654,Z4610,Z654,Z654⟩,⟨Z1808,(R Z5095 u86 86),Z1808,Z1808⟩,⟨Z2623,(R Z6130 u10 10),Z2623,Z2623⟩,⟨Z3641,(R (R Z7062 u10 10) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4796 u78 78) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1995,(R (R Z5379 u90 90) u106 106),Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R Z6378 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3866,Z7223,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4122 u86 86),Z7588,(R u68 Z172 68)⟩,⟨Z1377,(R (R Z4928 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2299,Z5677,Z2299,Z2299⟩,⟨Z3086,(R Z6666 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z430 65),Z4374,(R Z7834 u104 104),(R u65 Z430 65)⟩,⟨(R u96 Z1584 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2441,(R Z5868 u126 126),Z2441,Z2441⟩,⟨Z3445,(R Z6869 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4686 u114 114) u126 126),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1838 4),(R (R (R Z5181 u86 86) u114 114) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2710 120),Z6184,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3713,(R Z7080 u10 10),Z3713,Z3713⟩⟩,⟨⟨Z1087,(R (R Z4839 u78 78) u106 106),Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z5424,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2925 57),Z6430,(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3889,(R Z7301 u104 104),Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u78 78),Z7419,(R u65 Z26 65)⟩,⟨Z1167,(R (R Z4867 u78 78) u106 106),Z1167,Z1167⟩,⟨Z2194,Z5487,Z2194,Z2194⟩,⟨(R u121 Z2945 121),Z6526,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z248,Z4198,(R Z7661 u104 104),Z248⟩,⟨Z1429,(R (R Z4952 u15 15) u79 79),Z1429,Z1429⟩,⟨Z2351,(R Z5750 u126 126),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6739 u10 10),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,(R Z4490 u114 114),Z546,Z546⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5037 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 Z2468 64),Z6014,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3545,Z6968,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z4740 u15 15) u78 78) u79 79),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u117 Z1917 117),Z5232,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6262,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3780,(R Z7125 u10 10),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4073 u15 15) u79 79),(R Z7474 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2236,Z5535,Z2236,Z2236⟩,⟨(R u57 Z3002 57),Z6556,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4273 u90 90) u106 106),Z7738,(R Z333 u79 79)⟩,⟨Z1487,(R (R Z4971 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2367,(R Z5787 u106 106),Z2367,Z2367⟩,⟨(R u64 Z3270 64),Z6781,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4566 u106 106) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),(R Z5061 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6082,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3589,(R Z7040 u10 10),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4774 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,(R Z5312 u126 126),Z1969,Z1969⟩,⟨(R u53 Z2819 53),Z6338,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3830,(R (R Z7159 u10 10) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7527,(R u68 Z160 68)⟩,⟨(R Z1314 u10 10),(R (R (R Z4914 u15 15) u79 79) u86 86),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2275,(R Z5586 u126 126),Z2275,Z2275⟩,⟨(R u121 Z3040 121),Z6614,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4336,(R Z7782 u104 104),(R u68 Z372 68)⟩,⟨Z1519,(R (R Z5001 u15 15) u79 79),Z1519,Z1519⟩,⟨Z2412,(R Z5837 u126 126),Z2412,Z2412⟩,⟨Z3373,Z6834,Z3373,Z3373⟩⟩,⟨⟨Z661,(R Z4628 u114 114),Z661,Z661⟩,⟨Z1816,(R (R Z5109 u86 86) u114 114),Z1816,Z1816⟩,⟨Z2649,(R Z6140 u10 10),Z2649,Z2649⟩,⟨Z3651,(R Z7068 u10 10),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4802 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2023,(R Z5390 u90 90),Z2023,Z2023⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6402,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨Z3875,(R Z7242 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4134 u86 86),Z7593,(R u1 Z176 1)⟩,⟨Z1388,(R (R Z4932 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2320,(R Z5685 u126 126),Z2320,Z2320⟩,⟨Z3093,Z6682,Z3093,Z3093⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4388,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1592,(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),Z1592,Z1592⟩,⟨(R Z2450 u79 79),(R Z5958 u10 10),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3469,(R Z6886 u10 10),Z3469,Z3469⟩⟩,⟨⟨(R Z784 u32 32),Z4698,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1859 68),(R (R Z5190 u86 86) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6194,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3722,(R Z7086 u10 10),Z3722,Z3722⟩⟩,⟨⟨Z1098,(R Z4844 u78 78),Z1098,Z1098⟩,⟨(R u57 Z2095 57),Z5446,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z6454,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R (R Z3973 u15 15) u78 78) u79 79),Z7322,(R (R (R Z3973 u15 15) u78 78) u79 79),(R (R (R Z3973 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4046 u78 78),Z7435,(R u65 Z30 65)⟩,⟨Z1178,(R Z4871 u78 78),Z1178,Z1178⟩,⟨Z2210,Z5493,Z2210,Z2210⟩,⟨(R u57 Z2949 57),Z6537,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4220,Z7692,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1444 u90 90),(R (R Z4957 u15 15) u79 79),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2355,(R (R Z5759 u106 106) u126 126),Z2355,Z2355⟩,⟨(R u64 Z3221 64),(R Z6743 u10 10),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4510,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6042,Z2472,Z2472⟩,⟨Z3563,Z6983,Z3563,Z3563⟩⟩,⟨⟨Z935,(R (R (R Z4744 u15 15) u78 78) u79 79),Z935,Z935⟩,⟨Z1933,(R Z5252 u114 114),Z1933,Z1933⟩,⟨(R u117 Z2751 117),Z6286,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3786,(R Z7132 u10 10),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4080 u15 15) u79 79),Z7480,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z4901 u78 78) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,(R Z5544 u106 106),Z2240,Z2240⟩,⟨(R u57 Z3012 57),Z6561,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4286 u90 90),Z7749,(R u4 Z340 4)⟩,⟨Z1497,(R (R Z4976 u15 15) u79 79),Z1497,Z1497⟩,⟨(R (R Z2396 u78 78) u106 106),Z5795,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3319,Z6788,Z3319,Z3319⟩⟩,⟨⟨(R Z621 u15 15),(R Z4578 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1765,(R (R Z5073 u86 86) u90 90),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6106 u10 10),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3595,(R Z7049 u10 10),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4785 u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1973 u104 104),(R Z5331 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6354,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3839,(R Z7168 u10 10),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4110 u15 15) u79 79),Z7568,(R u68 Z164 68)⟩,⟨Z1349,(R (R (R (R Z4919 u15 15) u79 79) u86 86) u126 126),Z1349,Z1349⟩,⟨Z2287,(R Z5664 u106 106),Z2287,Z2287⟩,⟨Z3062,Z6634,Z3062,Z3062⟩⟩,⟨⟨(R u1 Z398 1),(R Z4346 u114 114),Z7791,(R u1 Z398 1)⟩,⟨Z1564,(R (R Z5005 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2428,(R Z5845 u126 126),Z2428,Z2428⟩,⟨Z3385,Z6841,Z3385,Z3385⟩⟩,⟨⟨Z668,(R Z4650 u114 114),Z668,Z668⟩,⟨(R u4 Z1825 4),(R Z5137 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z6150 u10 10),Z2666,Z2666⟩,⟨Z3677,(R Z7072 u10 10),Z3677,Z3677⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4808 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2028 u104 104),(R (R Z5405 u90 90) u114 114),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z6412,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨Z3879,Z7252,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4154 u86 86),Z7602,(R u65 Z206 65)⟩,⟨Z1392,(R (R (R Z4937 u15 15) u79 79) u90 90),Z1392,Z1392⟩,⟨Z2328,Z5706,Z2328,Z2328⟩,⟨(R Z3100 u128 128),(R Z6713 u10 10),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4404,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1633 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3475,(R Z6897 u10 10),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z4708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5199 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6202,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,(R Z7096 u10 10),Z3732,Z3732⟩⟩,⟨⟨Z1134,(R Z4850 u78 78),Z1134,Z1134⟩,⟨(R u121 Z2126 121),(R Z5452 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6493,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z3986 u78 78) u90 90),Z7349,(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27958 ok27958)
