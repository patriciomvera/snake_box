import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s28591 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113258757996598) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 1144016568389681206) (lf 15637881001) (lf 15637881001)) (node (lf 14027440272) (lf 1152999579327774732) (lf 14027440272) (lf 14027440272)) (node (lf 140753864818872) (lf 1153025969217847332) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 9597722763) (lf 117656670437462) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 102262098362426) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1153018271159943182) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1153040264479834172) (lf 3211535) (lf 3211535))) (node (node (lf 83418980732527781374738436) (lf 138546787041308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 963886874932985940) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229092) (lf 1153043560330412052) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391821)) (node (node (lf 14966841505) (lf 1144052852273938460) (lf 14966841505) (lf 14966841505)) (node (lf 7047159881) (lf 124805576917028) (lf 7047159881) (lf 7047159881)) (node (lf 1958119) (lf 828753601639153702) (lf 1958119) (lf 1958119)) (lf 3219847))) (node (node (node (lf 1335435) (lf 927843786745823290) (lf 1335435) (lf 1335435)) (node (lf 129754989985932) (lf 1144030862041055286) (lf 129754989985932) (lf 129754989985932)) (node (lf 12544308436063486623764) (lf 972865489838211084) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 990895283926171696) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9961593089371192508422) (lf 7516930055) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730989123407855654) (lf 113257214492748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002650) (lf 1153043559927758862) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277083) (lf 8560181070686570725444) (lf 3277083) (lf 3277083))) (node (node (lf 118207768879251) (lf 6040420380) (lf 118207768879251) (lf 118207768879251)) (node (lf 13356277955) (lf 1144031961552732246) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 990895282181341206) (lf 62129454243913) (lf 62129454243913)) (lf 3539285)) (node (node (lf 999903581216882830) (lf 9371783757939645825076) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13893197963) (lf 17181925536) (lf 13893197963) (lf 13893197963)) (node (lf 974947) (lf 936849888300892216) (lf 974947) (lf 974947)) (lf 98964972404764))) (node (node (node (lf 188423) (lf 117656670355532) (lf 188423) (lf 188423)) (node (lf 1369155862660448272) (lf 139646433361974) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9003002018649834406084) (lf 7010609501709550452748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544365527102) (lf 999920075367235632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731956877) (lf 1144039658738401380) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 6443188300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 140748226986004) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 140752388325470) (lf 3309863) (lf 3309863))) (node (node (lf 12416393365) (lf 116554273030172) (lf 12416393365) (lf 12416393365)) (node (lf 8412670170696942895236) (lf 139646433362010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811051) (lf 140748227035162) (lf 811051) (lf 811051)) (lf 3342687)) (node (node (lf 15369281699) (lf 954862083089530932) (lf 15369281699) (lf 15369281699)) (node (lf 100949364644900102929465358) (lf 1044959920871243838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566565) (lf 140750240350270) (lf 8389566565) (lf 8389566565)) (lf 117656804573212))) (node (node (node (lf 1253509) (lf 113258624057422) (lf 1253509) (lf 1253509)) (node (lf 29140480991253) (lf 954865382027067450) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1153043559793541132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 990910677626060856) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 98962086723612) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 8486466157483194499150) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 7674692292762348781588) (lf 843875) (lf 843875)) (lf 3506491)) (node (node (lf 33537051025429) (lf 7516930076) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023109831) (lf 1022424876948422668) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194637) (lf 990899680496353306) (lf 7584194637) (lf 7584194637)) (lf 3359083)) (node (node (lf 7046766631) (lf 8486529193584326639668) (lf 7046766631) (lf 7046766631)) (node (lf 8781587041621250719886) (lf 1044959922079203408) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 1044957170078908510) (lf 8523800679) (lf 8523800679)) (lf 98964972601396)))) (node (node (node (node (lf 548883) (lf 9060433974) (lf 548883) (lf 548883)) (node (lf 11879620749) (lf 6040420406) (lf 11879620749) (lf 11879620749)) (node (lf 5839167571) (lf 8191020978444014092300) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 8560081975002093977638) (lf 1024123) (lf 1024123))) (node (node (lf 13624369291) (lf 117656670568534) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 9298185936127558189114) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 990895281644470286) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 1153043563014766652) (lf 3178773) (lf 3178773))) (node (node (lf 810731505810817156) (lf 954865381221548060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228358201) (lf 1144030862041104468) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798918) (lf 936836693490270230) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408207)) (node (node (lf 12819062927) (lf 98962489393204) (lf 12819062927) (lf 12819062927)) (node (lf 15638012103) (lf 124807187529788) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913489) (lf 1044926383753330726) (lf 62129856913489) (lf 62129856913489)) (lf 3441021))) (node (node (node (lf 1597603) (lf 963872583764852794) (lf 1597603) (lf 1597603)) (node (lf 16040468647) (lf 117655261069366) (lf 16040468647) (lf 16040468647)) (node (lf 119311307530389) (lf 140748226920460) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304224653533) (lf 8191210149419573297200) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892722831) (lf 139647037456474) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 116554273030220) (lf 31339772813353) (lf 31339772813353)) (node (lf 16913244372) (lf 6789095454835348815892) (lf 16913244372) (lf 16913244372)) (node (lf 3473693) (lf 8191291226307494019142) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 7516815388) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 1144031961552781398) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 8191246163922941165590) (lf 15638257833) (lf 15638257833)) (lf 3211609)) (node (node (lf 11208532131) (lf 98962086920244) (lf 11208532131) (lf 11208532131)) (node (lf 12248998395249496195084) (lf 1022424878693253158) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 1044936279357980728) (lf 679987) (lf 679987)) (lf 102263507337244))) (node (node (node (lf 1237127) (lf 126450682920965) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 963872580610654266) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1153024868095590412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358756543) (lf 7010609525898806263864) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805715085) (lf 126452897808486) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559963) (lf 7516979276) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418639) (lf 7674584206371291693076) (lf 69825364418639) (lf 69825364418639)) (lf 3375413)) (node (node (lf 14564139161) (lf 116555749425180) (lf 14564139161) (lf 14564139161)) (node (lf 47834058006599) (lf 1135033558256894048) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 7674638252865355120666) (lf 1941731) (lf 1941731)) (lf 3473761)) (node (node (lf 8412526037914533249156) (lf 963869282344288308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912858300559) (lf 124809335308356) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 120959567921222) (lf 7852564533) (lf 7852564533)) (lf 126450682527749))) (node (node (node (lf 1384593) (lf 1144027564110495822) (lf 1384593) (lf 1384593)) (node (lf 33538661720085) (lf 963872580879171642) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 7305586271203111387150) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 8560289150480558047288) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 98963563118620) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 113256140849230) (lf 8389107741) (lf 8389107741)) (node (lf 1859779) (lf 990896381558767636) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 1279055281468424204) (lf 126450683084828) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8486466157489772093574) (lf 1022439170734014478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 990910675612794906) (lf 16980484325) (lf 16980484325)) (lf 3408241)) (node (node (lf 3825606697) (lf 9371981916323250487348) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 1044959922616074328) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1153018272636338212) (lf 7986798647) (lf 7986798647)) (lf 98964972716084)))) (node (node (node (node (lf 1204357) (lf 126452763508790) (lf 1204357) (lf 1204357)) (node (lf 15906250893) (lf 963883575726948406) (lf 15906250893) (lf 15906250893)) (node (lf 14295916739) (lf 6789095450437302304780) (lf 14295916739) (lf 14295916739)) (node (lf 2072827) (lf 8560118003799113007142) (lf 2072827) (lf 2072827))) (node (node (lf 9887580933094851559428) (lf 1144031962157006934) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9002857885867424759956) (lf 1135009369001164858) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 990896381156114446) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293461) (lf 1153030369009254462) (lf 3293461) (lf 3293461))) (node (node (lf 954862087250813060) (lf 1026922976333217820) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1441185969646010416) (lf 1135023662652194900) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108608413863) (lf 140748227002390) (lf 128108608413863) (lf 128108608413863)) (lf 3178833)) (node (node (lf 14966513807) (lf 837768491838160948) (lf 14966513807) (lf 14966513807)) (node (lf 14564335817) (lf 124808529707088) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 855780696961564720) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359103))) (node (node (node (lf 303109) (lf 1026922978548154426) (lf 303109) (lf 303109)) (node (lf 104465417158798) (lf 138546787336246) (lf 104465417158798) (lf 104465417158798)) (node (lf 121510599237829) (lf 990888684440387596) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445872513900345131228) (lf 1153029268558086192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1695887) (lf 138546787385349) (lf 1695887) (lf 1695887)) (node (lf 3825639449) (lf 1144030862041055308) (lf 3825639449) (lf 3825639449)) (node (lf 16913244372) (lf 738678309751390228) (lf 16913244372) (lf 16913244372)) (node (lf 3195173) (lf 140752253927494) (lf 3195173) (lf 3195173))) (node (node (lf 3825410069) (lf 963883575726948380) (lf 3825410069) (lf 3825410069)) (node (lf 55530505150531) (lf 125351037239386) (lf 55530505150531) (lf 55530505150531)) (node (lf 893027) (lf 1044956069896192022) (lf 893027) (lf 893027)) (lf 3359067)) (node (node (lf 1351717) (lf 1144013269854945332) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 124809335144496) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007219) (lf 972880884343177276) (lf 2007219) (lf 2007219)) (lf 9060319260))) (node (node (node (lf 598041) (lf 963883578881130574) (lf 598041) (lf 598041)) (node (lf 12550840499) (lf 1035930175722324026) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 990900779068473356) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153061709118423230) (lf 7674701319752812838968) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14027071633) (lf 139646903238768) (lf 14027071633) (lf 14027071633)) (node (lf 1126004373065261210) (lf 138546787516492) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587343) (lf 1153018271562596372) (lf 17114587343) (lf 17114587343)) (lf 3408183)) (node (node (lf 50031738707987) (lf 117654187327516) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821732469624815622) (lf 1144052852273938528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 6936804518712649908250) (lf 2056431) (lf 2056431)) (lf 3375461)) (node (node (lf 10847144912192706764806) (lf 9371909858729212428340) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131406606508239) (lf 1022431477910601798) (lf 131406606508239) (lf 131406606508239)) (node (lf 2007253) (lf 1044949473497514064) (lf 2007253) (lf 2007253)) (lf 9060614172))) (node (node (node (lf 1646761) (lf 116557158940756) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593337364) (lf 9298122885732774887482) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 828750301896310798) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 1153025970828460092) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 5100716060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 1026933971449806926) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 990900779605344276) (lf 57731139018789) (lf 57731139018789)) (lf 3490115)) (node (node (lf 10805797007) (lf 125351842578460) (lf 10805797007) (lf 10805797007)) (node (lf 5436416071) (lf 124805308399638) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 1153043560733065242) (lf 7584211047) (lf 7584211047)) (lf 3506545)) (node (node (lf 11879653543) (lf 102259682132022) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434513) (lf 17181728988) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248985273) (lf 990893084097576996) (lf 17248985273) (lf 17248985273)) (lf 1035926879268028468)))) (node (node (node (node (lf 1204359) (lf 138547391594550) (lf 1204359) (lf 1204359)) (node (lf 15906349197) (lf 1135020364117164086) (lf 15906349197) (lf 15906349197)) (node (lf 1744981) (lf 828750301762093068) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756268) (lf 8191291208715307974694) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731940491) (lf 125353386082394) (lf 9731940491) (lf 9731940491)) (node (lf 34638441930791) (lf 963883575726948428) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 990906276760911886) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 1153040264614051902) (lf 3277079) (lf 3277079))) (node (node (lf 10256777027746147745798) (lf 1144016568389681180) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 175925887434800) (lf 9372081013107238862932) (lf 175925887434800) (lf 175925887434800)) (node (lf 1044962122311188646) (lf 6936804516513626652694) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375445)) (node (node (lf 999887088542466190) (lf 837768493180338228) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5302231115) (lf 124809469231198) (lf 5302231115) (lf 5302231115)) (node (lf 13577312604388730732592) (lf 1044931881311469616) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473791))) (node (node (node (lf 1351813) (lf 1144016568860000314) (lf 1351813) (lf 1351813)) (node (lf 130854635749518) (lf 139646433230902) (lf 130854635749518) (lf 130854635749518)) (node (lf 134704738771093) (lf 7231952416195958210572) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 990906279042613296) (lf 2089087) (lf 2089087))) (node (node (lf 5435957263) (lf 1035953265466703877) (lf 5435957263) (lf 5435957263)) (node (lf 101716906541208) (lf 1035945568885194828) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034767) (lf 936836693356052500) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 140752254009424) (lf 3162407) (lf 3162407))) (node (node (lf 10805780631) (lf 1035941170838618140) (lf 10805780631) (lf 10805780631)) (node (lf 97926681115941660810297348) (lf 139646433230938) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1007727) (lf 936836693758705690) (lf 1007727) (lf 1007727)) (lf 3490139)) (node (node (lf 10773348921001831055364) (lf 927840485727911988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61029271347279) (lf 1022424880169648188) (lf 61029271347279) (lf 61029271347279)) (node (lf 1859795) (lf 936853186835775550) (lf 1859795) (lf 1859795)) (lf 116557292929052))) (node (node (node (lf 1253511) (lf 113258758144078) (lf 1253511) (lf 1253511)) (node (lf 12550824083) (lf 927843784262795322) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254343) (lf 990910674673270796) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249059068) (lf 990899682509619256) (lf 17249059068) (lf 17249059068))) (node (node (lf 1543675923) (lf 837768490630152220) (lf 1543675923) (lf 1543675923)) (node (lf 4094124085) (lf 954876378217087054) (lf 4094124085) (lf 4094124085)) (node (lf 193520556818520) (lf 7674674278363839266836) (lf 193520556818520) (lf 193520556818520)) (lf 3309881)) (node (node (lf 12550627475) (lf 1135024762163740700) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 1144040757645934694) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126030764565872842) (lf 990895282449776666) (lf 1126030764565872842) (lf 1126030764565872842)) (lf 3506533)) (node (node (lf 1384489) (lf 1144013269855060020) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 1044959921408114758) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980549813) (lf 140751985180760) (lf 16980549813) (lf 16980549813)) (lf 139646432673799))) (node (node (node (lf 1812045835) (lf 1144030862645379156) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 102262098313274) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917878962176150) (lf 1044923084010487822) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244301) (lf 1153030368875036732) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 6442893340) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 1035941171509903438) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 990910675210141716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 12819112087) (lf 1135033558256893980) (lf 12819112087) (lf 12819112087)) (node (lf 5973286981) (lf 1022439171270885398) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 855774099891798052) (lf 7449927759) (lf 7449927759)) (lf 3539315)) (node (node (lf 12416524453) (lf 102261024309302) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 140753058463843) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248886969) (lf 990895283120865316) (lf 17248886969) (lf 17248886969)) (lf 102263507337270))))) (node (node (node (node (node (lf 286731) (lf 116557158711350) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 113254932774966) (lf 3959775267) (lf 3959775267)) (node (lf 114912791167120) (lf 720657313635139596) (lf 114912791167120) (lf 114912791167120)) (node (lf 140753864687800) (lf 990906278237306916) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10403029131) (lf 117656804655190) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447573) (lf 1135009369001033786) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 7674674275065304383502) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 1044956072446328892) (lf 3244303) (lf 3244303))) (node (node (lf 83418980840614172431630340) (lf 139646432886812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325179) (lf 116554675732564) (lf 17114325179) (lf 17114325179)) (node (lf 9003056068993060733092) (lf 720660612841160726) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457357)) (node (node (lf 10403111055) (lf 927840484519755828) (lf 10403111055) (lf 10403111055)) (node (lf 13490512069) (lf 124805711134758) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 891803996422455334) (lf 17114718415) (lf 17114718415)) (lf 3375485))) (node (node (node (lf 1597579) (lf 927843786880041018) (lf 1597579) (lf 1597579)) (node (lf 129754989887628) (lf 117653784674358) (lf 129754989887628) (lf 129754989887628)) (node (lf 12544308434414017740820) (lf 120957017620492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436585663037500) (lf 8191201142220318539824) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1216014781417381894) (lf 9060614234) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 93696104730989123407855638) (lf 1135020364117164108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 720658413683654676) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3375389) (lf 990906280384790596) (lf 3375389) (lf 3375389))) (node (node (lf 14429659287) (lf 6443073564) (lf 14429659287) (lf 14429659287)) (node (lf 13624713411) (lf 1035945568885276758) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1153024868766679062) (lf 62129454227529) (lf 62129454227529)) (lf 3424599)) (node (node (lf 10805772432) (lf 927840484519936052) (lf 10805772432) (lf 10805772432)) (node (lf 113263322349706) (lf 1022424878559035428) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 972878685319921720) (lf 974931) (lf 974931)) (lf 98965106622492))) (node (node (node (lf 319495) (lf 8926216268) (lf 319495) (lf 319495)) (node (lf 1450153) (lf 1144052852273938486) (lf 1450153) (lf 1450153)) (node (lf 8117540287063797563540) (lf 7674692288364302270476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 115457101795695841518534718) (lf 140752253747248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805715087) (lf 126451354222597) (lf 10805715087) (lf 10805715087)) (node (lf 94905178115550791936065562) (lf 7516930124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 6789140490831622602772) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 140753059414120) (lf 3326247) (lf 3326247))) (node (node (lf 14563877013) (lf 116554675683356) (lf 14563877013) (lf 14563877013)) (node (lf 1026937276495052932) (lf 125351842578528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 614443) (lf 990882088310046746) (lf 614443) (lf 614443)) (lf 3375457)) (node (node (lf 12148088997) (lf 954862083492184116) (lf 12148088997) (lf 12148088997)) (node (lf 100949364644899552838074382) (lf 1022425980218163268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566549) (lf 936856485370658884) (lf 8389566549) (lf 8389566549)) (lf 9060433948))) (node (node (node (lf 1384581) (lf 113258758275150) (lf 1384581) (lf 1384581)) (node (lf 33538930286629) (lf 8486457139288823463994) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 990873291411587086) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3416479) (lf 999920075904106552) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 98962489376796) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 963883577471844430) (lf 68723570860061) (lf 68723570860061)) (node (lf 811075) (lf 990895282047123476) (lf 811075) (lf 811075)) (lf 3522875)) (node (node (lf 33537051025421) (lf 138546787336220) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 124809334849548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 990900780007997466) (lf 8389501029) (lf 8389501029)) (lf 3457387)) (node (node (lf 3288670245) (lf 9371972909123995729972) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297806) (lf 140752723771472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 140752387833950) (lf 8523800663) (lf 8523800663)) (lf 927840488210939956)))) (node (node (node (node (lf 548899) (lf 9060483126) (lf 548899) (lf 548899)) (node (lf 15906250917) (lf 6443073590) (lf 15906250917) (lf 15906250917)) (node (lf 6107603027) (lf 720658413146783756) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 1153018272770555942) (lf 1040507) (lf 1040507))) (node (node (lf 909811796654784651) (lf 117656804786262) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 103915996881045) (lf 1035930176393625658) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 8191201123528620867598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 1153049060572987452) (lf 3195157) (lf 3195157))) (node (node (lf 954846693886673028) (lf 963872580610506780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228358193) (lf 1026937269984690260) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798886) (lf 972865490509299734) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440975)) (node (node (lf 14966546575) (lf 1035926877187260468) (lf 14966546575) (lf 14966546575)) (node (lf 14027399365) (lf 124807321747518) (lf 14027399365) (lf 14027399365)) (node (lf 62129856913457) (lf 140748629737510) (lf 62129856913457) (lf 62129856913457)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 102263507599418) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243151) (lf 1144031961552699446) (lf 12819243151) (lf 12819243151)) (node (lf 121510330785989) (lf 7231862344203410636812) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224653501) (lf 1153025970023153712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 13892722831) (lf 126450683084805) (lf 13892722831) (lf 13892722831)) (node (lf 3825655849) (lf 116554675683404) (lf 3825655849) (lf 3825655849)) (node (lf 1810644) (lf 6936669407425293664276) (lf 1810644) (lf 1810644)) (node (lf 3490077) (lf 1153035867104346182) (lf 3490077) (lf 3490077))) (node (node (lf 1677910037) (lf 138546787221532) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 1135024762163953750) (lf 14161633475) (lf 14161633475)) (node (lf 15638241449) (lf 990906277297782806) (lf 15638241449) (lf 15638241449)) (lf 3227993)) (node (node (lf 12013838499) (lf 98962489573428) (lf 12013838499) (lf 12013838499)) (node (lf 100344827885064449117683724) (lf 124809335062566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 111830139851395718072385586) (lf 140749837697080) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102258473926663))) (node (node (node (lf 1368199) (lf 8926396492) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 102260621803578) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 7674701295563557027852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773386943) (lf 7674692312553558081592) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879456909) (lf 1135033558256893957) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 138546787385420) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357932668993614) (lf 6936768486617095995412) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3391797)) (node (node (lf 7969822190145161576596) (lf 1135023662652096540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687948871) (lf 1144040757645852768) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 990888685379911706) (lf 2056429) (lf 2056429)) (lf 3490145)) (node (node (lf 1368103) (lf 963869282746941492) (lf 1368103) (lf 1368103)) (node (lf 122609573945543) (lf 1022439174357893188) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852433461) (lf 999907979665588294) (lf 7852433461) (lf 7852433461)) (lf 126452763508764))) (node (node (node (lf 1646737) (lf 116557158809684) (lf 1646737) (lf 1646737)) (node (lf 64325524299797) (lf 963872581281824826) (lf 64325524299797) (lf 64325524299797)) (node (lf 122610110881991) (lf 8191029986742780477454) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 1153043562746331192) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 1135006070465789980) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810909) (lf 113257214591054) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859747) (lf 8191210134026410508308) (lf 1859747) (lf 1859747)) (lf 3522881)) (node (node (lf 10478020865789331144716) (lf 7516979228) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489704943750) (lf 124805308383252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 999920073890840602) (lf 1941733) (lf 1941733)) (lf 3441009)) (node (node (lf 7046832169) (lf 1135006070466281524) (lf 7046832169) (lf 7046832169)) (node (lf 53331750412365) (lf 124809469722718) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 7010591500505180471332) (lf 7986667575) (lf 7986667575)) (lf 98964972765236)))) (node (node (node (node (lf 1335429) (lf 126452897726518) (lf 1335429) (lf 1335429)) (node (lf 12684927117) (lf 113255738097718) (lf 12684927117) (lf 12684927117)) (node (lf 14295916691) (lf 7674539165976971395084) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 1153024869840420902) (lf 2089211) (lf 2089211))) (node (node (lf 81000833945388945089052676) (lf 8926265434) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 1144016568390123578) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 8191210130727875624974) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 990906279982137406) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 1035930175722176540) (lf 1237015) (lf 1237015)) (node (lf 175926021685304) (lf 1144030862041153620) (lf 175926021685304) (lf 175926021685304)) (node (lf 131407143297191) (lf 7674593214670058078230) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 14966841495) (lf 7600896326860307644468) (lf 14966841495) (lf 14966841495)) (node (lf 15638077641) (lf 124809066578008) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 936845490254381104) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3383707))) (node (node (node (lf 565253) (lf 102263507779642) (lf 565253) (lf 565253)) (node (lf 130854635831462) (lf 139646433181750) (lf 130854635831462) (lf 130854635831462)) (node (lf 121510599237781) (lf 8191147079233580695564) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445872513900345131196) (lf 990900781484392496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1187857) (lf 138547391594592) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 117653784674380) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16913244372) (lf 828750302298963988) (lf 16913244372) (lf 16913244372)) (node (lf 3227941) (lf 1153043563685855302) (lf 3227941) (lf 3227941))) (node (node (lf 5972893717) (lf 113255738097692) (lf 5972893717) (lf 5972893717)) (node (lf 55530505183301) (lf 126450683084890) (lf 55530505183301) (lf 55530505183301)) (node (lf 893003) (lf 140752253534230) (lf 893003) (lf 893003)) (lf 3391835)) (node (node (lf 55528894275619) (lf 7822347327737772490804) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 140752723509296) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 120958896832572) (lf 2056419) (lf 2056419)) (lf 113254932381701))) (node (node (node (lf 598057) (lf 963883579015348302) (lf 598057) (lf 598057)) (node (lf 12148170915) (lf 102262098198586) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 990906276626694156) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445881521099197104318) (lf 990896383974686776) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14027202705) (lf 139647037456496) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486450842) (lf 139646433361996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139652943757518) (lf 6936804515414115024916) (lf 139652943757518) (lf 139652943757518)) (lf 3424567)) (node (node (lf 50031738707979) (lf 1026938369496236060) (lf 50031738707979) (lf 50031738707979)) (node (lf 98531217821735768226848774) (lf 9371981942711529554020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 990893083426488346) (lf 1958091) (lf 1958091)) (lf 3391845)) (node (node (lf 15503532199) (lf 98962489688116) (lf 15503532199) (lf 15503532199)) (node (lf 122609439695047) (lf 1022435875957178438) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007221) (lf 140751448309840) (lf 2007221) (lf 2007221)) (lf 138547525812252))) (node (node (node (lf 7379454317793767374980) (lf 1135023663256404052) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025196665124454420) (lf 9371909862027747311674) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 936836692953399310) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 990899682778054716) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 113254932594716) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 113257214640206) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 990906277163565076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 12819112091) (lf 1135032458745249820) (lf 12819112091) (lf 12819112091)) (node (lf 5973286983) (lf 1022424877619511318) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 792723705108496420) (lf 8523751535) (lf 8523751535)) (lf 3359091)) (node (node (lf 12416524455) (lf 954865381221548086) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418185) (lf 17181925596) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443580601) (lf 8560118002699601379364) (lf 16443580601) (lf 16443580601)) (lf 98964972896308)))) (node (node (node (node (lf 1335431) (lf 139646903238710) (lf 1335431) (lf 1335431)) (node (lf 103365905514636) (lf 116554273030198) (lf 103365905514636) (lf 103365905514636)) (node (lf 46734814781461) (lf 846764700271607820) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347516) (lf 8191183127821809025072) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 79174300680324) (lf 126450683035653) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638441930775) (lf 113255738097740) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564368537) (lf 1153035863346249742) (lf 14564368537) (lf 14564368537)) (node (lf 3293463) (lf 140752253861950) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546404981246148614) (lf 113254932774940) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 117654187360342) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 7674674279463350894614) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424597)) (node (node (lf 999903581619568790) (lf 8412553066105004310580) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 6107537483) (lf 138003608764510) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 140749300826160) (lf 974965) (lf 974965)) (lf 3506559))) (node (node (node (lf 1613957) (lf 1144016568994218042) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 126451354222646) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 7674674273965792755724) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529118) (lf 8191291214212866113584) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473613) (lf 125353251962980) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 117655261069388) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 972865490375082004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 1153043564356943952) (lf 3211559) (lf 3211559))) (node (node (lf 12416393367) (lf 113257214492700) (lf 12416393367) (lf 12416393367)) (node (lf 125908377182403) (lf 125351842578522) (lf 125908377182403) (lf 125908377182403)) (node (lf 909387) (lf 972865490777735194) (lf 909387) (lf 909387)) (lf 3539291)) (node (node (lf 10773348927599102173188) (lf 927840486801653812) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 52232238784527) (lf 140752723607612) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 972881983854805054) (lf 1859763) (lf 1859763)) (lf 117653515763717))) (node (node (node (lf 1384583) (lf 1026933973798649934) (lf 1384583) (lf 1384583)) (node (lf 837768498751226002) (lf 8486430117691059191866) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 999920072951316492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 990900782021263416) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 98961147199516) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 963883575995449422) (lf 4094124061) (lf 4094124061)) (node (lf 193520556818512) (lf 990893083023835156) (lf 193520556818512) (lf 193520556818512)) (lf 3359035)) (node (node (lf 12550627467) (lf 1144031961552699420) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 9372081023002843512934) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1153024869035114522) (lf 1941613) (lf 1941613)) (lf 3408231)) (node (node (lf 2751782949) (lf 98963563479092) (lf 2751782949) (lf 2751782949)) (node (lf 131406606491791) (lf 140752723689542) (lf 131406606491791) (lf 131406606491791)) (node (lf 16443547861) (lf 122060555944030) (lf 16443547861) (lf 16443547861)) (lf 139647037456412))) (node (node (node (lf 2885787659) (lf 117653784674309) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995749) (lf 1144016568389943354) (lf 103915996995749) (lf 103915996995749)) (node (lf 972895731106496662) (lf 8191093037137563779086) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 990906279847919676) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 125351036895260) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341883) (lf 1135020364117442638) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 999920073488187412) (lf 130307766132933) (lf 130307766132933)) (lf 3260743)) (node (node (lf 14966595735) (lf 1144040757645852700) (lf 14966595735) (lf 14966595735)) (node (lf 7047028805) (lf 124805308432410) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 120957286219812) (lf 8523735119) (lf 8523735119)) (lf 3252619)) (node (node (lf 15637749925) (lf 1035930175722176566) (lf 15637749925) (lf 15637749925)) (node (lf 101553901283135817486237712) (lf 140753059471464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248755897) (lf 1153024869706203172) (lf 17248755897) (lf 17248755897)) (lf 102263641554998))))) (node (node (node (node (node (lf 548875) (lf 117656670355510) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 116553870311478) (lf 3959775243) (lf 3959775243)) (node (lf 14027391120) (lf 6051198665889813790732) (lf 14027391120) (lf 14027391120)) (node (lf 134155989614776) (lf 1044956070835716132) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 13624254603) (lf 1026938371710943318) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1144016568389992506) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 990893082621181966) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 140752253845564) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 102259682131996) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325179) (lf 116555749474388) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 990876590483390486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490125)) (node (node (lf 12819062935) (lf 963869282075590708) (lf 12819062935) (lf 12819062935)) (node (lf 14027399367) (lf 124806382223408) (lf 14027399367) (lf 14027399367)) (node (lf 2089199) (lf 120957420437542) (lf 2089199) (lf 2089199)) (lf 3391869))) (node (node (node (lf 1335443) (lf 954865384510095418) (lf 1335443) (lf 1335443)) (node (lf 12819243175) (lf 117654187327542) (lf 12819243175) (lf 12819243175)) (node (lf 121510599237843) (lf 999887087602483212) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304224719069) (lf 1153024870511509552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1216014781350232070) (lf 138547391594586) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1515577) (lf 1144027563506122828) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 990874391325884436) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391773) (lf 999920076709412932) (lf 3391773) (lf 3391773))) (node (node (lf 14429642899) (lf 125351037075484) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 117655261151318) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 7674701301061115166742) (lf 15638257893) (lf 15638257893)) (lf 3490135)) (node (node (lf 1335331) (lf 954862082686812212) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 124809335046180) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 120958628397112) (lf 974899) (lf 974899)) (lf 8925921308))) (node (node (node (lf 581639) (lf 8926265420) (lf 581639) (lf 581639)) (node (lf 1450129) (lf 927843783054819386) (lf 1450129) (lf 1450129)) (node (lf 9003002018649834406036) (lf 990895281510252556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304358887647) (lf 1153043562209460272) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879456911) (lf 126452763590758) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 139646433181772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 7010501419716539875348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 1153049062854688862) (lf 3178801) (lf 3178801))) (node (node (lf 12416458905) (lf 1026937269984591900) (lf 12416458905) (lf 12416458905)) (node (lf 1026937276696404100) (lf 1144039658134208608) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133264657432618) (lf 990883187821690906) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408225)) (node (node (lf 15369314469) (lf 954862084565925940) (lf 15369314469) (lf 15369314469)) (node (lf 114912858300615) (lf 1022431477776384068) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566517) (lf 120959433703492) (lf 8389566517) (lf 8389566517)) (lf 9060483100))) (node (node (node (lf 1646725) (lf 1135020364721520718) (lf 1646725) (lf 1646725)) (node (lf 33538930286613) (lf 954865383100809274) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 8191020979543525720078) (lf 122610110882003) (lf 122610110882003)) (node (lf 3514795) (lf 1044956072177893432) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 1026919677798285340) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 9298122896727891165262) (lf 4094074909) (lf 4094074909)) (node (lf 1876195) (lf 1153024868632461332) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 33537050976269) (lf 139646433181724) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 124805308334094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 990906277566218266) (lf 7315693645) (lf 7315693645)) (lf 3285391)) (node (node (lf 3825541157) (lf 1035926877858742324) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 124809335472216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 6789194542823244169252) (lf 8523800631) (lf 8523800631)) (lf 954862085975212084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864630) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025421) (lf 138546787221558) (lf 12685025421) (lf 12685025421)) (node (lf 6107619411) (lf 990874390789013516) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 6936804525309719674918) (lf 1007707) (lf 1007707))) (node (node (lf 1155085) (lf 1135024762768031830) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 9298194943326812946490) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 1153024868229808142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227925) (lf 990900782423916606) (lf 3227925) (lf 3227925))) (node (node (lf 7822230218758660702340) (lf 102260621656092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228325425) (lf 1035944469373648980) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 120957017702422) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359)) (node (node (lf 14966841499) (lf 98963563135028) (lf 14966841499) (lf 14966841499)) (node (lf 14564270277) (lf 124807724400708) (lf 14564270277) (lf 14564270277)) (node (lf 62129722695761) (lf 828759099197292592) (lf 62129722695761) (lf 62129722695761)) (lf 3506557))) (node (node (node (lf 106501) (lf 102263641817146) (lf 106501) (lf 106501)) (node (lf 16040583345) (lf 6443188278) (lf 16040583345) (lf 16040583345)) (node (lf 121510330785941) (lf 8191093036038052151308) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224522429) (lf 7305793455477668479024) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1171595) (lf 8926396512) (lf 1171595) (lf 1171595)) (node (lf 3825655833) (lf 116555749425228) (lf 3825655833) (lf 3825655833)) (node (lf 16913244372) (lf 990876590349172756) (lf 16913244372) (lf 16913244372)) (node (lf 3522845) (lf 990910678565584966) (lf 3522845) (lf 3522845))) (node (node (lf 3825410071) (lf 139646433067036) (lf 3825410071) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 1144031961552912470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 8191291199919214952470) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277145)) (node (node (lf 12013854883) (lf 98963563315252) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386380) (lf 140752723427366) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 855787294031331388) (lf 2007267) (lf 2007267)) (lf 102263641554972))) (node (node (node (lf 1630343) (lf 139646903238732) (lf 1630343) (lf 1630343)) (node (lf 3557187619) (lf 102261024456762) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 990896381021896716) (lf 1761367) (lf 1761367)) (node (lf 1153061709118554334) (lf 990895284463042616) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14026940557) (lf 1144040757645852677) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065261234) (lf 139646433230924) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967038159) (lf 7674638249566820237332) (lf 14967038159) (lf 14967038159)) (lf 3424565)) (node (node (lf 1269787) (lf 1144030862041055260) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 138546787516512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 8191147086930162090010) (lf 1941707) (lf 1941707)) (lf 3514795)) (node (node (lf 10846928731713944436742) (lf 963869283820683316) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 131405666967751) (lf 1044959921273897028) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072821) (lf 120960239009872) (lf 2072821) (lf 2072821)) (lf 126452897726492))) (node (node (node (lf 1384601) (lf 116557293027412) (lf 1384601) (lf 1384601)) (node (lf 93089501971846011145191444) (lf 8486466146488078221370) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 990876589946519566) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 990896384243122236) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 1144013269854748700) (lf 12013756563) (lf 12013756563)) (node (lf 12685107381) (lf 1135020364117262414) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 1153025968144105492) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 1279055281468375052) (lf 138546787385372) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1646665) (lf 1022424877485293588) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 1044956070164627482) (lf 2072813) (lf 2072813)) (lf 3457393)) (node (node (lf 7046897705) (lf 1144013269855240244) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434573) (lf 127558584336488) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248985321) (lf 7231952429390097743908) (lf 17248985321) (lf 17248985321)) (lf 1026919680013271092)))) (node (node (node (node (lf 1597573) (lf 8926396470) (lf 1597573) (lf 1597573)) (node (lf 15906349221) (lf 113256140750902) (lf 15906349221) (lf 15906349221)) (node (lf 14430134467) (lf 990876589812301836) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 7674701309857208188966) (lf 2056379) (lf 2056379))) (node (node (lf 9887797105876965343236) (lf 9060483162) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857884217955877012) (lf 9372080998813587701818) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 990900779202691086) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 8191291221909447508030) (lf 3211543) (lf 3211543))) (node (node (lf 47832447000599) (lf 102262098051100) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926021685296) (lf 1135023662652325972) (lf 175926021685296) (lf 175926021685296)) (node (lf 1071984270166999238) (lf 990888685111476246) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3244369)) (node (node (lf 14966841487) (lf 7896044232040197341236) (lf 14966841487) (lf 14966841487)) (node (lf 15638143177) (lf 15235514528) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 120958091526192) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408255))) (node (node (node (lf 1155205) (lf 102263641997370) (lf 1155205) (lf 1155205)) (node (lf 130853696225422) (lf 7516979254) (lf 130853696225422) (lf 130853696225422)) (node (lf 134704738771141) (lf 1153018271025725452) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513900345000124) (lf 8560181059691454447664) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1140973581) (lf 139646903238752) (lf 1140973581) (lf 1140973581)) (node (lf 12416622761) (lf 117654187327564) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 846764700808478740) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 8191327260602071187536) (lf 3260709) (lf 3260709))) (node (node (lf 5973155865) (lf 113256140750876) (lf 5973155865) (lf 5973155865)) (node (lf 55531042086981) (lf 7516979290) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 828750302701617178) (lf 892971) (lf 892971)) (lf 3440987)) (node (node (lf 55528894308389) (lf 7896134304032744914996) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232238784583) (lf 140754334122032) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056403) (lf 999902482107449404) (lf 2056403) (lf 2056403)) (lf 113254932381703))) (node (node (node (lf 79791760605869320014184452) (lf 113258623877198) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12148170899) (lf 1135009369000869946) (lf 12148170899) (lf 12148170899)) (node (lf 65427317923927) (lf 8191291194421656813580) (lf 65427317923927) (lf 65427317923927)) (node (lf 1148555359906676926) (lf 8191210153817619808312) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7674638256168252850316) (lf 1144052852743716988) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004372998078618) (lf 954876376740692046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 7010591491709087449108) (lf 53332690018385) (lf 53332690018385)) (lf 3473719)) (node (node (lf 10404224881745549475850) (lf 1035945568885194780) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 118210990497987) (lf 1144039658134306916) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859787) (lf 7010609509406131847194) (lf 1859787) (lf 1859787)) (lf 3424613)) (node (node (lf 15503515811) (lf 98963563429940) (lf 15503515811) (lf 15503515811)) (node (lf 122609439694991) (lf 124809335324742) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980549861) (lf 120960775880792) (lf 16980549861) (lf 16980549861)) (lf 139646432673797))) (node (node (node (lf 1138699) (lf 1144030862511161428) (lf 1138699) (lf 1138699)) (node (lf 103916265447603) (lf 102261024571450) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 120957017636878) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 1153029269363392572) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 117653515976732) (lf 29139004465171) (lf 29139004465171)) (node (lf 138551150198964) (lf 1135020364117311566) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 8191291198819703324692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227973)) (node (node (lf 14966595739) (lf 1144039658134208540) (lf 14966595739) (lf 14966595739)) (node (lf 7047028807) (lf 1022425977131155478) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 828752502127525924) (lf 7584211023) (lf 7584211023)) (lf 3391859)) (node (node (lf 15637749927) (lf 963872580610506806) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192781) (lf 1044959923018727518) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443449529) (lf 7010609514903689986084) (lf 16443449529) (lf 16443449529)) (lf 1135006071070359604)))) (node (node (node (node (lf 1597575) (lf 139647037456438) (lf 1597575) (lf 1597575)) (node (lf 129754989985956) (lf 116554675683382) (lf 129754989985956) (lf 129754989985956)) (node (lf 48933972254741) (lf 891800696545394700) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756220) (lf 8560118009296671146032) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1171471) (lf 7516930053) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 113256140750924) (lf 31339772698647) (lf 31339772698647)) (node (lf 977398781112287384) (lf 8191327224318187470862) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326231) (lf 8560289153779092930622) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238889312262) (lf 116553870311452) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4765294659) (lf 117655261102166) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 990893083158052886) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 999903581619568782) (lf 837768494254080052) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 6107553867) (lf 127558583844968) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 846777895753318456) (lf 958547) (lf 958547)) (lf 3539327))) (node (node (node (lf 1105927) (lf 113258623778892) (lf 1105927) (lf 1105927)) (node (lf 7583703081) (lf 1144040757645852726) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206549) (lf 990893082486964236) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884496544902529086) (lf 1153035865627951152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957261) (lf 1135032459349426276) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1135024762163740748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 120957017686036) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 140752254074968) (lf 3227943) (lf 3227943))) (node (node (lf 14563877015) (lf 1135020364117164060) (lf 14563877015) (lf 14563877015)) (node (lf 954873085387358340) (lf 126451354222682) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909355) (lf 120957017735194) (lf 909355) (lf 909355)) (lf 3162463)) (node (node (lf 11342749859) (lf 9298086853637220974644) (lf 11342749859) (lf 11342749859)) (node (lf 52232104501263) (lf 140754334220348) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 120959031050302) (lf 1728691) (lf 1728691)) (lf 117656670355484))) (node (node (node (lf 1646727) (lf 1035941170838618117) (lf 1646727) (lf 1646727)) (node (lf 1482805) (lf 927843785336537146) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1044956069225103372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 990906279579484216) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 927840484519739420) (lf 1812127763) (lf 1812127763)) (node (lf 8389107771) (lf 963883576398102606) (lf 8389107771) (lf 8389107771)) (node (lf 193520556769360) (lf 1153022669609173012) (lf 193520556769360) (lf 193520556769360)) (lf 3391803)) (node (node (lf 102264984453258) (lf 6443188252) (lf 102264984453258) (lf 102264984453258)) (node (lf 118211393151171) (lf 1144052852273938544) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 7674701303260138422298) (lf 7584194661) (lf 7584194661)) (lf 3424615)) (node (node (lf 3288670247) (lf 1135006070466150452) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297862) (lf 124809335406672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443547829) (lf 127558114082920) (lf 16443547829) (lf 16443547829)) (lf 98964972421172))) (node (node (node (lf 1812062219) (lf 117656670388310) (lf 1812062219) (lf 1812062219)) (node (lf 103915996995733) (lf 1026922976333529146) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917878962077846) (lf 7674638246268285353998) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326221) (lf 8191291220809935880252) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 126450682740764) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 1144027563506401358) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 1044956069761974292) (lf 128108474179749) (lf 128108474179749)) (lf 3342663)) (node (node (lf 12819112079) (lf 138546787516444) (lf 12819112079) (lf 12819112079)) (node (lf 5973352521) (lf 1022424877887946778) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 999889287967916068) (lf 17114718439) (lf 17114718439)) (lf 3449251)) (node (node (lf 12416589993) (lf 102262098051126) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298454544) (lf 720654015100207116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15638143161) (lf 990896382632509476) (lf 15638143161) (lf 15638143161)) (lf 8926101558))))) (node (node (node (node (node (lf 286739) (lf 8926216246) (lf 286739) (lf 286739)) (node (lf 12685025445) (lf 117653516156982) (lf 12685025445) (lf 12685025445)) (node (lf 1728595) (lf 6789068428839538032652) (lf 1728595) (lf 1728595)) (node (lf 140753059381432) (lf 6789194543922755797030) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10403045515) (lf 1035945568885194757) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 1026922977138868282) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 8191183109130111352846) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 8560289152679581302844) (lf 3326223) (lf 3326223))) (node (node (lf 117110136316053) (lf 927843783054671900) (lf 117110136316053) (lf 117110136316053)) (node (lf 2089151) (lf 1135023662652145748) (lf 2089151) (lf 2089151)) (node (lf 57731273252903) (lf 828750302433181718) (lf 57731273252903) (lf 57731273252903)) (lf 3359055)) (node (node (lf 14966546583) (lf 98962086740020) (lf 14966546583) (lf 14966546583)) (node (lf 14564270279) (lf 124806919094328) (lf 14564270279) (lf 14564270279)) (node (lf 1958095) (lf 999890387479543846) (lf 1958095) (lf 1958095)) (lf 3416479))) (node (node (node (lf 1597587) (lf 954865384644313146) (lf 1597587) (lf 1597587)) (node (lf 11879637135) (lf 1035945568885194806) (lf 11879637135) (lf 11879637135)) (node (lf 119311307530437) (lf 1044923083876270092) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304224719037) (lf 990896383437815856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1187983) (lf 139646903238746) (lf 1187983) (lf 1187983)) (node (lf 3825655861) (lf 963886874261880908) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825607806998102042) (lf 720660612706942996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440925) (lf 140752253911108) (lf 3440925) (lf 3440925))) (node (node (lf 963853893275631750) (lf 126450682920988) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624729795) (lf 1135024762163822678) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 990896381692985366) (lf 15638257865) (lf 15638257865)) (lf 3178841)) (node (node (lf 2617548835) (lf 963869282075770932) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386436) (lf 140752723410980) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 999900283084193848) (lf 811059) (lf 811059)) (lf 9060139036))) (node (node (node (lf 1171591) (lf 125353251864652) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 954865381221695546) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8191201122429109239820) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358887615) (lf 1153049059767681072) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14026940559) (lf 126451354222599) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559987) (lf 125351037239372) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451407) (lf 7231862348601457147924) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 14563942553) (lf 1035944469373550620) (lf 14563942553) (lf 14563942553)) (node (lf 1630279) (lf 126451354222688) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 6936768489915630878746) (lf 1958125) (lf 1958125)) (lf 3440993)) (node (node (lf 15369412773) (lf 9371900851529957670964) (lf 15369412773) (lf 15369412773)) (node (lf 122609573945547) (lf 1022435875822960708) (lf 122609573945547) (lf 122609573945547)) (node (lf 7852564565) (lf 936857584882286662) (lf 7852564565) (lf 7852564565)) (lf 125353386082332))) (node (node (node (lf 1253521) (lf 1135020364855738446) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 9371900854828492554298) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 720658413281001486) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 140752253812792) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1035926877187244060) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 9371909873022863589454) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 7674701299961603538964) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 1279055281468424212) (lf 125351037239324) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8486466154191170060422) (lf 1022424877082640398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 8191291202118238208026) (lf 8389501005) (lf 8389501005)) (lf 3375473)) (node (node (lf 7046766629) (lf 9298194940028278063156) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092016033906830) (lf 1022439175700070488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 8560081973902582349860) (lf 7986798679) (lf 7986798679)) (lf 963869285229969460)))) (node (node (node (node (lf 1138821) (lf 126450682740741) (lf 1138821) (lf 1138821)) (node (lf 15906349233) (lf 139646433067062) (lf 15906349233) (lf 15906349233)) (node (lf 14430150867) (lf 720660612170072076) (lf 14430150867) (lf 14430150867)) (node (lf 1007675) (lf 7674674288259443916838) (lf 1007675) (lf 1007675))) (node (node (lf 42333143965709) (lf 1144031962022789206) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 9371981919621785370682) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 7674701296663068655630) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277077) (lf 8191246185913173721150) (lf 3277077) (lf 3277077))) (node (node (lf 954862087049461892) (lf 102261024309276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094107697) (lf 116555749523540) (lf 4094107697) (lf 4094107697)) (node (lf 131407277777095) (lf 999887088273571862) (lf 131407277777095) (lf 131407277777095)) (lf 3490127)) (node (node (lf 12819030159) (lf 1135006070465806388) (lf 12819030159) (lf 12819030159)) (node (lf 15638012101) (lf 124807858618438) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 846773497706807344) (lf 62129454063665) (lf 62129454063665)) (lf 3539325))) (node (node (node (lf 172037) (lf 102263641866298) (lf 172037) (lf 172037)) (node (lf 16040468623) (lf 7516930102) (lf 16040468623) (lf 16040468623)) (node (lf 117112149942421) (lf 6936768482219049484300) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664395965) (lf 8560172052492199690288) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706443) (lf 9060614240) (lf 13892706443) (lf 13892706443)) (node (lf 3825639465) (lf 1135023662652096588) (lf 3825639465) (lf 3825639465)) (node (lf 2064605) (lf 1153006176934510612) (lf 2064605) (lf 2064605)) (node (lf 3178789) (lf 8191327255104513048646) (lf 3178789) (lf 3178789))) (node (node (lf 5972893719) (lf 954876376337989660) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 9372081014206750490710) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 1153035863883120662) (lf 909421) (lf 909421)) (lf 3342681)) (node (node (lf 1017911383462019235) (lf 1135006070465986612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12249124496039062568972) (lf 1022424879364341808) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 936852087324147772) (lf 2007251) (lf 2007251)) (lf 8926101532))) (node (node (node (lf 598033) (lf 954876379626373198) (lf 598033) (lf 598033)) (node (lf 3959873587) (lf 1026922976333365306) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721043) (lf 990899679556829196) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153061709118554302) (lf 1153024871048380472) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11879587985) (lf 138547391594608) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029082) (lf 126451354222668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 990888684977258516) (lf 17114587351) (lf 17114587351)) (lf 3506485)) (node (node (lf 50031738724379) (lf 117653784674332) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217785703672605851654) (lf 139646433362016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 1153018271965249562) (lf 1958115) (lf 1958115)) (lf 3539297)) (node (node (lf 10847144904496058220550) (lf 9298122882434240004148) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912858267791) (lf 140752723673156) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007269) (lf 999913477223727184) (lf 2007269) (lf 2007269)) (lf 8926396444))) (node (node (node (lf 1646745) (lf 1026937272199315540) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593337380) (lf 963872582355566650) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 792721504877281294) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 8191210156016643063868) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 102258474139676) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021045) (lf 1144027563506221134) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971941) (lf 990899680093700116) (lf 59930430971941) (lf 59930430971941)) (lf 3359043)) (node (node (lf 10805797015) (lf 139646433230876) (lf 10805797015) (lf 10805797015)) (node (lf 4899528773) (lf 124809334915092) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 140752253567002) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 11342766245) (lf 9372080995515052818484) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 17181671523) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248985305) (lf 7674674287159932289060) (lf 17248985305) (lf 17248985305)) (lf 1035926877187244037)))) (node (node (node (node (lf 1138823) (lf 9060614198) (lf 1138823) (lf 1138823)) (node (lf 15906152589) (lf 113257214492726) (lf 15906152589) (lf 15906152589)) (node (lf 14430134419) (lf 747685508469276684) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 8191246172719034187814) (lf 2072701) (lf 2072701))) (node (node (lf 9887797112474236461060) (lf 125353251864666) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9002857885867424645268) (lf 954876376337989708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 1153030365788028942) (lf 14564384921) (lf 14564384921)) (node (lf 3227927) (lf 8191327250706466537534) (lf 3227927) (lf 3227927))) (node (node (lf 10256632912558071889926) (lf 1135009369000722460) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926021652528) (lf 1144030862041284692) (lf 175926021652528) (lf 175926021652528)) (node (lf 1071984270166999206) (lf 1153018271696814102) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3342673)) (node (node (lf 855771900466610318) (lf 837768492777685044) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1663051) (lf 16846127264) (lf 1663051) (lf 1663051)) (node (lf 13577312605488242360368) (lf 999895885037682736) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3441023))) (node (node (node (lf 1220741) (lf 1135009369605242938) (lf 1220741) (lf 1220741)) (node (lf 130854635831438) (lf 138546787385398) (lf 130854635831438) (lf 130854635831438)) (node (lf 119311307415701) (lf 6936804511016068513804) (lf 119311307415701) (lf 119311307415701)) (node (lf 9335178535360133824700) (lf 1153030368069730352) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3288473615) (lf 139647037456480) (lf 3288473615) (lf 3288473615)) (node (lf 12416622745) (lf 1026938369496236108) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 855771900063236116) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 999920077514719312) (lf 3309861) (lf 3309861))) (node (node (lf 10268893333) (lf 1026933971449659420) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 138546787385434) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909411) (lf 846764701211131930) (lf 909411) (lf 909411)) (lf 3473755)) (node (node (lf 10773132748219717271556) (lf 927840485325258804) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535523106831) (lf 1022424879901212728) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 140750106132540) (lf 2056371) (lf 2056371)) (lf 113258757996572))) (node (node (node (lf 1187975) (lf 113258758094926) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 1144016568389828666) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1153035863212032012) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067261) (lf 1153025970560024632) (lf 17249067261) (lf 17249067261))) (node (node (lf 1204243) (lf 98959670804508) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 954876377143345230) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 7231952420594004721684) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277113)) (node (node (lf 10404368996933625331722) (lf 117655261069340) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 118211393167559) (lf 1135033558256975974) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056395) (lf 7674692296060883664922) (lf 2056395) (lf 2056395)) (lf 3457381)) (node (node (lf 1035920284480454790) (lf 1135006070466101300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131406606491847) (lf 1022439174492110918) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980549845) (lf 999917875270238296) (lf 16980549845) (lf 16980549845)) (lf 139646903238684))) (node (node (node (lf 1006739467) (lf 1144030862041055239) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 1035930175722438714) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917878962176198) (lf 999887087736700942) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195149) (lf 8191246184813662093372) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 6040240156) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564735) (lf 1144027563506270286) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 1153035863748902932) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3211591)) (node (node (lf 10805764239) (lf 126451354222620) (lf 10805764239) (lf 10805764239)) (node (lf 5436416069) (lf 1022435872735952918) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 846766900637040676) (lf 8523735143) (lf 8523735143)) (lf 3424627)) (node (node (lf 11879653541) (lf 102260621656118) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 140754334498910) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248887001) (lf 7674692301558441803812) (lf 17248887001) (lf 17248887001)) (lf 1144013270325116980)))) (node (node (node (node (lf 1204363) (lf 102263507484730) (lf 1204363) (lf 1204363)) (node (lf 129754184581260) (lf 116555749425206) (lf 129754184581260) (lf 129754184581260)) (node (lf 12544308436063486623812) (lf 936836692819181580) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065690684) (lf 1153022671488221232) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1215980696489771014) (lf 8926396506) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34638307581975) (lf 1026933971449659468) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 140752253468686) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244315) (lf 1153043563148984382) (lf 3244315) (lf 3244315))) (node (node (lf 10256777044238822162438) (lf 117653516156956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97322144410151951708749891) (lf 1135024762163773526) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454243941) (lf 7231970436092025864214) (lf 62129454243941) (lf 62129454243941)) (lf 3490133)) (node (node (lf 999903581619536014) (lf 9297996781644673400884) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 13893198019) (lf 17181728928) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 855785095008075832) (lf 958515) (lf 958515)) (lf 126452897726469))) (node (node (node (lf 122887) (lf 113258757996620) (lf 122887) (lf 122887)) (node (lf 7583703057) (lf 138546787516470) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 8191183108030599725068) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902398014) (lf 1153040263674527792) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436219409) (lf 1144039658604183652) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 1144031961552699468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 999887088139354132) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 1044957174105440350) (lf 3260711) (lf 3260711))) (node (node (lf 10805780629) (lf 1144027563506122780) (lf 10805780629) (lf 10805780629)) (node (lf 1026930679425286276) (lf 138546787516506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 999887088542007322) (lf 811083) (lf 811083)) (lf 3318163)) (node (node (lf 12148056227) (lf 9371873829932193398836) (lf 12148056227) (lf 12148056227)) (node (lf 100949364644900102929465414) (lf 1022424880303865918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1126034062429536434) (lf 999903581619077182) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 117653515763719))) (node (node (node (lf 1187973) (lf 1035941173053407310) (lf 1187973) (lf 1187973)) (node (lf 33538661834773) (lf 954865381624414266) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 140752253452300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 8191291218610912624696) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 963869282075574300) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 8412679181188222074958) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 7010609506107596963860) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 15944730714125) (lf 125351037190172) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 124805308317708) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389533805) (lf 990896381961420826) (lf 8389533805) (lf 8389533805)) (lf 3457383)) (node (node (lf 3825541159) (lf 1144013269855109172) (lf 3825541159) (lf 3825541159)) (node (lf 8191291231262545068174) (lf 1022439175163199568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443416757) (lf 17181671584) (lf 16443416757) (lf 16443416757)) (lf 837768495663366196))) (node (node (node (lf 2885804043) (lf 117653784674311) (lf 2885804043) (lf 2885804043)) (node (lf 99517816152213) (lf 1035930175722487866) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 990888684574605326) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162383) (lf 1153035866433257532) (lf 3162383) (lf 3162383))) (node (node (lf 83417800140907063963435012) (lf 7516635164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705591) (lf 963886874530332756) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 140752253517844) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375437)) (node (node (lf 14966595727) (lf 139646433361948) (lf 14966595727) (lf 14966595727)) (node (lf 7047094345) (lf 124809334964250) (lf 7047094345) (lf 7047094345)) (node (lf 16040911055) (lf 140748495519780) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 15637815465) (lf 1135009369000722486) (lf 15637815465) (lf 15637815465)) (node (lf 14027440328) (lf 990869992742436876) (lf 14027440328) (lf 14027440328)) (node (lf 140753864818904) (lf 8191210142822503530532) (lf 140753864818904) (lf 140753864818904)) (lf 113258623778870))))))
set_option maxRecDepth 524288 in
private def p28591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dd42d54fe7876e3f9622d88528d171e043454fe380aa02447f0c6770cd93f6e06c811897ef2fdc3098fdb1fbf3f7c25b84b909762b9a7efcfdf15ee130c5944fdf898a131c56e4fdb8c263f6c59c8fdd95d2132458d4fdb8c263f64577cb21097a2bba7ecc4bf09822b6a7ebc2a30f2e1b4e3be86d29fab17243bbc77d0eee16aa365c7870d951cae3bd872a8cff1dfc33f4fd385f60bf44ff47138e2619de3c086769fa3051c7e7c0cf00e53f3606880729133226444b80729f9701540dc8fc98d6219b27e3c1451f8b03440d1467180aa19c43964fc3819e3f060a281a29f7f1cac3bd87149f7b011c11c46b38ef61aca7ddc8bf118201ca7dcc0c700e50c4676783109f6f05240394fb5892612b239cc5e3098a103425087390e9a1b843cd82c10a7a190a7d9ced30b8614cc30c444b83c606da221c4430b5e112a7d8c329064211027d7c2e91b653dbe30985851edd3eb637186ed0e753eae309857d0c9d3ea630782ff1f05190630684bb05f61902391c77d0e451c3e3a6870e9e771bb4371475f8ede1d7a3c8c60f05fe3cea31ec7910db6182c31e85a505793e9e56787829f4b183c17c8f3a9f47103425b849e859b185431985b105993e863c387448e0f1e4c3834f3f89c23cfa7cfc5e10aee18ea7aec34b0a111d2e3a58f5c9f3b19c402a46d98e7e1b627cdc40d08c13e66334863a8ec715cc31d45458ec615127cbc6090bc618fa331c6630f093cf61f685948cd318343c887950cd2198c3c187331e7a14cc30f4f4f8c1a0e6c2b38f4e9f2b02c41f14f8f8c1a1d2c7c78f5c9f2716c42de84449f23185418185850ca93e3e398863b0cd2166c3c186189f1b1e4c3984f5d8c1a128c250853b1eb93e2e30586409f131d1426d4f878af61902168c61505a13e163c287870dd127964f287069f07179431f474b8c121e443ca86690cc61e0c3998f828ccb19943a54f8389461284299859d0c313e0639886691eff1d0c26d4f7d895e3b027bdc411082600aa7bcc615060a19527bbc7310cd21d9c2ca4f7587420e7c0154f738c1618647a18f718c1617842bb863c8a1b138428646238ace170c3114f6f8606193a3b0c6690ec215127b6c6650e713dae2b38f69898e182c7b386190f0619a439887911dd53d9e263839d0af6182c2cd859d0c76100424f4f658f0e1cca200c4010e650cae2df8089065603bc0154f6385e215b410e4f618a3e142a7afcf410f2d3d762d1863a9eb713a4275802a9eb3178c264863a9eaf1e2c381c76f0e053d563c287870ed13d4e76687669ea30e6c3058f4f8f2a198c39987910cd21e0c30c859d093d3d362b98f4b8c1618f27a4c4e50baa15a42804f4781620c0411b4f4589ca15ac78c4f439e6a1e427a0c77d0eb93cfe1a5850c9e7b183424f859d0c393cee12782bc8c77182c31d4f398e621e4c37f4f378e623cd63c987829e6716040eb4f318b023bfa797c0550dae19c63b286709e5b0c841b24297807207bc0d481c8851b0a342d882969e57033c0d14f2981ca038c2df4f2784a20b32792c0370ba2174c0884f238b7a11da790c4650b7d36667908d8d03da3662790c1e903d636a26e8c38106fa3742788c51107123c42289c4e70a26156278fc5d305213c760f881ef04393c6e1e9832706c53b261e98ec89e3318542ac4f1180963c426b9c1eb03ce35ca78bc04b03e601ca78ac0e102113c4e070814102113c460eb802906cd3c3e23885be9e1b0e141e584029e17160411a4f09809a0e240394f0789ce184c2df4f058572174c14a4f0385020ae2780c0e1050a0422358c7810d613bf60258efc9dff07bc02581a903ad3bf60eb801300e5188633487830c413bee30486db0dc219a433287830e721284251859d0a66188277cc223043a0b4c04180cb01353bde30885690baa18ca774cee90c421e0c33486db0ee60af42a085aa9dd314c429a85ab057a1ddc3be86de9dcb037c0874edd80ce1272463c8c716792d662c383e695f3125423b4acf8f261b6a51dcee909ad27963c987428803198c3ca43ff87fe01ac200435d86ba00aa463c97716b22be433486e7118e05340a78a8b0c2a0c044f282d4918f2d644bb8af90cd21d0c37386a31476231c54546dd8c161b7437086630cca1e5439c863b0a76128a463c4bb1186231c16d82fb09b613640b38169062a0c4c1be8133017a07a432fc0550cde197c363824094772d644bb8af90cd21e0c51d8edd16ad28ee5ac897715f219a437389e505e212ec3058ed705ee3b943ca86630e66128c1cd8ace93cb09444f28a3b05ca0bf477ac2a706253b8e30a82f10ada18ca57cc4bb0f221cc43058ee30c7e18ec17b853b15f2128c0a78a8a9de7094414a4ef1833608ac0cc4eef8906135a27fc4e509fd3bb634b877b0d053bae305857b073a18ec2d1849e8dd71e7418a86678cce1baa774cecd0e853b9e30f853505793b763058edd0c3e159c5674ee58c1618fc771c5e514753b863ca8edf8f0e1b7276ec2e912ed3b6e30587310e6619a433187830f2a1864297863a95f31854305863b15f214ec251814d05a93b6633f877f0e213b5e30a82cc9dab095c0eb4ed38c1a102c24f4ed186420e0c2e785d106813b3e3738ecd8f261e42765c5d70c6d2be651d85e504ae232431f863b05ee15bc2bd8af9016208e411b81f103ad3b26193836a9d8f12f41cc834b077d) (q (ReplayFast.packedGroup 6 0x3d0c31d50958b961dda38ac6ed0e29424e766849f0a7618ea848c02104b5423e28e83470a2942362929086a1173db425050899e86186a843c5810a2942161908362a07341341f590390f19420e30d8fa79f4e0afa840c335083e0e9c83fc7030e3941f62be8387072a145283dc5270a2941e60a082b8a0ef3ca483ac279021141ce7b2849ea0e30bac30d506f8b864132836c5690baa18c2835c387071217fa82dc56920b541a6100852ca0cf07f415c46c18cda1b040e6445f88be1c8c39a506582820422831cf2902113c0e2b28f02a0c33cdc30d47819eca198c3c0505f823641763498660a0b7175427f505987361d5282bc5850c99415624184d8a0a713cc828c41f209f1c7c3ac504d8ace18623bcc3eb0ef1412e2b38ff520933cdc30c50478e1a1cda81cc66509ad40c63cd866509b53fd62068ff38736127a7edd00f1f9f3e343a184d89f6717343004fa383fe14b27c1c0fd143d3d761ce849e9ea3030c0394f03866a13ca780c5830c991c2e385872308bd0f7e2a983de9df30c841b34eeb87363b4a774c6091fe53b9e30a8ef89d8f18247744d378c123b9a3c9c24520711e1e27290308e73183c39c47818c123eca3bfc5e71eb91df62af8f508ef7131c77547798af23b1a285c4e10a151dce0208fda8edf13847fa476d83fa3f3a3b2c60b1a6d1d563068fa2889700c4225475382760ae23a6c60b1f051d060a08f008e7f07e478142c18c1e0b02279c4df09e503fe01780fe8a13138428441b9806206e20dbc031036d0cde0198336867300cc19c4095805a0252048c02d0121024e0168092812f00b404b411b8082046a08cc0410231047e020811e823b010408e41178082045a081c02f0205027e01f809e814b00fc05240a3807e028a0e7c043039d073602181cc837700c40dd41d180860742080c02f02010d3e022834e86a301141a8434d808a0d321a9c04506a518fe305863e8d4b1e1c35247018f0e1c0237dc7870ea519d63c986748ce71e4c339400d8eca003235fc7650d7d1ad63b286b48cf71d9433d46858eca1a1237cc7650df519763bd865c8deb1dec37a46bd8ef61af234bc77b0d2d1a363bd868c8ddb1dec37c46ad8dda1ab218fc74d063d1c963a687248e3f1d3438f47058e9a1c12355c74d0d5515163b785448e7b1dbc3b646cd8efa1b3238dc77d0e351cbe3be87548dcb1b943a047178dca1cba37ec6e50e2d1bce37286fc8d831cfc36046b78e7e1ada378c7810de5196e3bf865a8ddf1dfc39e46b98efe1ae22d5c7790b5519d63b985aa863f1bc418f46738dde0c7a02ac67500a919b633980548cd719b402a46618cd60152006c6610019197632e800ca08b0cd42b285c7075e023411181b109f11b8e37186ed0f3a190a7b0c57109c23d82399c7950f0e1ccc2534f878c163e1a15ec60f05790b1630782c4857f183c15f42c38c1e0b0a30cc6090c31187e304861e8c87182c32144a38c1a128a253c60d094d127e306849e8943183425044a58c1a129227ac4df09e913de26f84f689f3137c27c5037809a40da799c04b1e653b2e3088eca9e5b01347964f478b0e3d1a7acc57b1eb13c9e30a8f269d9301347644f1b809a3c6a789c0371e253c460fa8f109e2b00dc78a41d78096075a1b3c04d06cd0dae026836a86cb01341b24363809a0d8a1b4c04d06d1194630986508c9f184c32746538c26194a326c6130c99195630986549dab012c76a42d58c2a0b5231ac6110c69026e01a809a835f13ac0d7432d89d20cb2087c037021d042e01b810a821300dc084451b89ce146a772c0371dc9049e0248126821b00dc0864111806e0442280c4e50a01140e27285028a33139c28c451789ce145a28ac4e70a29072601c81c8867f00ec19f433d80760cf21a1c03b06850d0601d8340868b00ec1a242cf8c2a0b3a169c61505a5141627285048c6f184431b46338c2218ca318c6110c613b4601d8ed08cb7196c006504386ce13a419485bea08316fc078903ca07f105420b802aa07b15540458f5aa077009c00f83a28a1715dc2855039818e033411a8eff043d40de1e2832706c940d62d685fea047408c819c04d08f940c627581c9043d40be1cc83eb078140b62e8849b0c0540ae23c90298b5e180a813c5d10926180a812cdc509e235ea811c47d08f20ca41b25021881e111a80fc3a1015e022a80ec1470345406e09e813b0c05406624b847aa02f16c46b0c5ff0c02052415c442b8ba210ac2df4c9399263a541db8e8e989f33bc6b0815f189d3e862e884990bfd188630486208f0b3e843c250158b82158c30dc6090c35404e17e82fb0ff140466fd8ce504ce393a807c39d1da540360af8b7aa01700dc01c85d31de540262f58ee8a00f3b3c189461d8c12187279accc11852057c6a04d37881a1314250463d9e6a18f2386c76f0e19306e262863a8db7306c0af8d368c43188436d500588ce16fa801c0612003017c0d14fff84b616fa7fec249054e0a827f0cfe100a93fee01b803b088e120426b47318e621e4c3a184d69ff33ce41d3475d8eba1df43854ff7892611da3abc76f0ead028601f80a09feb15dc284466f8ef619bc02a4fc980aa3f240db4ff38b82158c26f8293052206c416b84f50c363fc63aa877d0f113fbe09d80729fdb3f447e786029fd71c9c349c77f0d253fa63af87369f9f05147e747758f0e) (ReplayFast.packedGroup 6 0x139c27581d6a4770b0c91cc5430949414e2b2833520a548de0a79223896e486620684a08f0f486431682f30ada1e1c911523589ca13a421883408f0f017c3c38b9ea44715b417992190c5a488c5cf523389ce13a42358366a447400c91147a18f421e8c039523187160cfa90cd21900be01840d18b94a43315b41799218928f0504088494589ca139c4a489470a3e2512917c4e509ce23a4473851f11c948b61c5921ca4571e5476f82bea44f1394273805d00b614b2800d001244d486690c8b95244f16b43c39227034648a69098604a42f0bec90b52278f0e4072912c9690a3e25aa90ccb95200348640a29000a443052403981fd2441488e2d69219203a180a910c1f9043d41ae2d6906aa43f07e40e4521d819a101290dc5c909e209ba7eec6391fbe3f72834c4e509ce41a25f3c4e509ce14b25bccbd717ce116c5bc52198f0e3f0290bc2fd13f1485610082b8a4271394273921180de01b4296478780d2033c0648786a41f01a40d1520d88664472905c73b1e760afa904c39d0945481e1c9920581a6100a864c5dd2191480e26284bb14d529a653484bf14e919c6338848c8e2b0df426a83b5069a1c541fc52018a8e08da8ffc48f0df21cb28fec1ad04b547ee14b91f98ad613fa8a8c13d22a147de06f8108a3eb11cc2df51f383e6075a8f8c0df026e049a8f7c1f103fe14628f6c2571dad47ae09f8108a3d3050c78a50e1a1c216fa8f3c5f10b7d479602480470341478e067901ca3c30cd48dd51df8bca3d2a8eec5cd1dc5476e1739014a3b31a1435045df881e177a8ebc5e3081a3b6a865d0cb1fe94756844863aa3a710348e8477f89c21dfa8e8c619239f3cdc7ae51cd8b0613447bc51cb849217ac33a41b983ce06e28e4cd931b720c346d051c786c211da60dc5e3183547162b58220a3873cec3ce8f4aa3830bf47a551bf9e9614f415e51bd8eae1cda8ddc4f3074e46e63828758a36f419430151b5871e0cfa8d9c5250c0946c61a58f5909921e6438683bea35f0cbc1d351ad9eba46ae7b6878d0c3d46a679b84a0a34f12bc6ef51a5854a120430151a38ae615841fa8590a34312ec7cf519f8a3a08ec2c95195a32a1e628cec1c70ad608728cdc393080546667668f4a8efb15cc25d877d0c75465e21d828ca32b1cf42c951939ea618ea8c8c2dd0c3d43262b590c8a31f231c5a3518d87fe101406383e68243009400f81212251462e794917aa313099c0db40eb824e03a607580e90b7d00260048001076e02848c3c34d230b1bcc3435183886645ea8c0c41d22ff0364081517d8a3614b28bdc13f0215073e28381ce8d87141c0e783530de61b0a27dc4fb067d3f2e012802102b90f961c9840487bf0f7c1f245238afa19520dcc0430062069c7e581cf0d721abc3308523037145e61c9839100e201bc15c85d30bfd45de0698404a2eb03342014007822e001c0e6517387120da28b8c06b034545be26a8e3ca2db0344201806f034545ae0a2873ea2d32b3c8b3c6e706253b162c78ec49f9700c4290851f1f954596064901ca2c7447408585d31e51435686a8f8522c3157c2e282e70c35457e2b685d90c6d10d60f28031008204b47ce4427884e10d42df515d81da16fa8adc0d9020145660d581c8a2af09fc08451558cf202528a9c0ff000202428a8c46f024d453e2e78500a29b0384085514b81b6057c08046b78106026a348c6b70d21452603b80a10126451e33b8680a28b15ac2ac514381fe444408c51418866042a89fc0dd02ae046434b869ea27b16842d3913b9e963b8415e435da07e44a423b812506b944e60fb81c8a21f3dd48875137881a102458351358a5e3d2a899cff109e544c62d282bca25f02dc6c9512d80fa0282637c0b918dd331e01780330062331a336c0b90d6e19b2895c40d08122c22894d03f08f1449e2f08f711ebe1dba892c5bd08f13be61c18ef8a247069c0db5121a0623e2a390c16d0d5a1c8288fd11b1dc544760a18110a23716c416951199e86187a88bc25905a5445611d8234a227120c07e840908413d467a88236a2231a2c34a510f8afe1562886c6cd04e1442e12882d2a213172c883c2a7049203f41385105849217a2881c3eb157544060f38f9ca1b3159486c50ff8cf61a3a87ec24b05b20afa87dc39b075d43e607e8422a1ef3e74396848e8e8f1d1c26c50f58b9a18ca7b7c6571edd43ce2f1863e8e271c4c04a50f18ace187a877c2a704920a8a876c79b0f1a3e2c31f852f0b361862875ca5d07d6294a874c56d0c65177e2ef85bea1cf15fc1b08514a1cb03f44bf50e38a860b12543c563150d43862f68514a1bf170c30e50dd8bb218ca86dc40b0941436619a84f8a1af26b41f589baa1ab0b9c77a50d3859616fa85bc2e3029e42da868c53f093d433e2b38ac88e73053c39c50718b8a41c2866c3470785432e2b39060a193071c28045e989c217a43bb50c784a20b3a862c09d046d430e17590c18b8a187285fc6750f0542f63378682a1773eb425150b9849e0afa85bcefb057d0cae323832b1e3142d6174861ea167019c20250b184a20a4210ac2150ab142be2c28654a15b1a2c33550ab838e42a62b58504a14f092c16150a58b0e1562851c2510b7d42862e184830c3a1e1426c509f8ac6170430c509d837e087284dc14500e54266192833ca12f15f43264edb9db6127c299853b0c32))) (q (q (ReplayFast.packedGroup 6 0x3eda144c14102220a2494a450386fa02fc330443f8bb6140a217c42f087e16fa981c041025e19ba980c4cd08f900161a6800501414bfe2888364a5fb15341f152fb891e3fac08c52f989fa072297bc1ed026a19ba76cced907f14bd60338402a5e7033435b52f18a8e0872977c0d120394bb60448558a5d7034420252e981120e8a973c50f079a0d92972c25300554b8e2b3839b074d3f3609c8fcca147185485152e18b0a0c1c32752df84a609547ba52dd87320e9a96dd071049242fa95fd12d01ba4afa96cc5cd0c694b5e2678adca5ab1e5476f90b8a5a73d6c76883210b7e095c0154eb58f161d5c27c434189d213941a04eaf94761d8a64ecc9d1d6a0edc757494581b22512950c377063a0ed4950515b8256456a941c2b32506045a968c363250e0d9a907c06d241d4ab618e92aca59f0e1c039525d80fa4972966c5f51e514b2e7ce872d09214b260a282b8a58f033404d40e98bde03a28aec3bb01413f860af8079017a3f8404940ef81de4572962c39525794b0e1e78402a583097408152bf9dda045a95ec1470e254aee7998514a57314440eb52b7871e0d0295ad1f903914ace064809aa5630c841c1833ca55f0e3424e4093817a0e9404952ad86e20d32955c20100e54a0e36c869a928b04ac4a29282a29302d41d283bb22914aa603b80b501414a9e1c38362a54b039c09352a38102030404d52a188ba0d32329c5830ca54a7e0708edca53b174c1288f20a537004400c8072a53306ac12d5297801e005c039528da51a042a94acf2902150a1e14382770b7d454e33b9152a527019c034827505714a46191833ea51f0424946cf251e514a2e13b81c8a513043413c82890b7d4a1e2bf8516a4fb0a0c7895279810a1562937c391027a11b424e526d89fa0cfa92ec3b70141494e017927c812b01dc1d280948e2700d4064807287f70ddc05c83a500ee1c4c1fd522f87221012913c5830ca9484e2f282fd054e0c447a5515f85e6457a8cac325068545561178558a283116c08c510181b6099c07f5001806204bc020838122013b760a191409d9f01ac76e49e1840207e4280499b881e124c2e88446928b444408043d987060f64842478780fa027a38ac21d0446032c04d466d85b22412148c0871eb5025e2b685ad0f0e16ec04b866d24b649b4148466da4f640020ddc2232272088204bc56d0b5a1e1c319927b0c6e16ec27284e91712025c10e82231702032c3368b9d03762e3492c86b716d60a545bd826902c248ba0ddc09717021e1c2b685ad0c6649ec10e8223019619b45ce81e70476195c27384eb09e21c540fe894504ba06ec0eb86af170619fc35c81a7039e2e3c9298b91013601d40408b650172027a4a2c2a5171225141348b6b24f241924a2c5bb09ca139c91789e113c60b6c4cd8ed705ee0c5c7678f708e2b2e745c084f1171249ec2dd84e50b5a2e1c147826311ca0b6c773899a8cdb2e040188b8909ca139c2fc8fa30bee484c0ff8f09170e0db41c98b93171e098c0f28b91026a01141848b8b044a08ac5c18b650cda448a04bc787171215b42d68633012e08245c28715173a17e48aa4715928a2e3404b8209170a1e1c5c4856d0b5a18cc93d871522ab0c3c5c34ab98b1e2e4238ac37b03d600cc273921f0bf64a2c12e828517263bfc5b5841d0e2a2e0c0b0804316f6020c94381030d1e3e7455bc0b30135251604b8209170a15b42d687870c66195c27284e709d20cfc1c7838b07062e745c88b8f1dfe163c5c18507231d025e3c38b890ada16b4319863709ca139c274822116be44e49468097050a17e42fd8b6b173a2e4c77f816507022e0c38a8b8d067e0e2c1c18b9124ba2e3c283896907ea25da38ac5b90b5a0cbc20e84471289025e2b68787044208ec5af8b890b5a18cc32b927b0c6e16e42dd84e509ce0a445c380971726181428e8fa3244e0e241c7839306da2e3c5c68b91063a0e9405e8715156e2dc409b80df08323d6c19b80750dea455255bc11308b611ec55c8abf156e2aec2b891951f3d025e27284e90bee49cc2198143173a2e3409b810b06f607b45b880e100822dec0b1926f0cf2025c9408b90a4df00b4337928924dd4a362dd85ad25160a445c3812d026a2dc45c98433026d4a2e14285fb16d604cc5c95289816a08ac5b24097874a02f404b528781ae03647ad804916e14a16095928381b2045a940c39122ed497e92f8bcd06ee2f8293fc269224549f67ce868f020149ee01c8035044549e600f809aa4ef01e4048513989ca13ac89c527580de45c2939c38d067d49c60d18b86a4df0c245c54137826e037c085526da4ce04fc7958220a4d704fc0d1526982fe08e2933c13f24cb03240d15263970e2e241878b84a4c300cc0188ba2a4bf0dfc1bd8bc4a4bb2e245ce8b5f16d62e445c18b93005a059405e8097008607840998fe0a2a71a2c8a9525b828a068c06780c90441496621d8342a4af005c02b809aa4ab0a1490f5253809a139c274838506ce48741118221007207e40699221248201ca78ecf1d03ad48ce1c39232a4a32e4c5cc84d51721493e34c811897632f742c78bb0a49b04fc088524b857e059c35586e08e2b114c38a524981c2043a923c5ad0c0147de09b91f6a32b15748ca521f89ca13ac90f5245879e0d92921c09b003e0422920c13b247f16e427384e908f611e41e58364a47b) (ReplayFast.packedGroup 6 0x438a8fcc5db23f149a60c09268a8370fd42b08594a83315cc2c8541787de2b421f8c3f1077d4dfe2c8937f0755467e864919f2339438e87184a6a82b0cbc27c5413839608c22ecc5d90c69471e26691c6a82306fc97b5197838e465c2ee53e7849e183c25d840b27cd2a7e1f783f5153d503e1fa89a2a81b13047c353f58c224fd236fd3fd098e1b7aa05c32f089143762b690dca807161ca0154099dda1e1a88ac5870162072c88a54079e761e743708f6d081a1314321853b094d501625d8ff2a173053c85c5403816208d2a00c14f26754ffe26083ef09ad4ff62bd84c70c854efe12782ff277d4fee2c0851686b70d6c23b53f9841615629fbd13b211144d62059134a7eb161c9cf53f3865e4b728ccc0fd05be09c289ad1350a6214dc8cc8618a53b15cc94e53f18abe186285fc4df217e427a9f7c0fd19f54fb62b9857b15e54fae0248047032d44368868788a11f0e642c8908f077d43463c487830eee3e3486853e98dc60b1291cc14f24720b129f3cfa927821e5c29b8776a26b18243ba87770f2a1e2489a53e58e3e10829f1c76527c3100460d53df8ae6306a9eec58726b54f6e976815ca783183431d879727821e529ecc08325654f5e3bb8735093d4f5605893d38b0e08da9e8c09d04714f3e058819ea79b092c2a05135a26a18629e5c783237f3b3456791be8a1b15dc28649ab9356276c1f689b884f709ec2df53c9816208c29ddd3bb13320b9c54153c785d20b6c54153c581923f029dad3b51331395e72b862d1ca54ece9d989dd05ca25b29e1c4c7201d4f063bb8f6521a115063058540a77f44ec98953b18c1e3b7c9d85199a3321e0a9dec2e90c3944f684f89668dbf10047ae45ab8dbe44f22a0c5410b561ddc79d913d8f2e46fa2a0c54122794eee16e82d913b94ee67408e75083a33929dbc38908f919462678650a76b0b6416d88e29f0b3e1418953b385d20b9c47153b18b4e1dd29d7c9d326f626e29d6c40920114b5e26892d6a757065c32481989fb712e47ed505da0ba04629d4c307244f1344913535ba5da4d6a607c165181d4e9e1788ed6a74b3f3c86d53a386063b5a9d0c57d0a294e7e2b680970ab10d161c68344a72716149c9539d8e7a1d229cdc4cf0ca94e4e2679392a73300ec01c8504a72f12e480753958b0a4e4e1838654a72306a410f454589c215e41ce8544a0130b7430482f9049e4022763c24f0b863b1a9c7c14f09494e367d28a328b4f15042d382bc9d8f10247634e9d8b1e3a729c5c23b043d4e2622a8776a70f16bc302538586fe19ba9c1c15f18454e0607e87f6a20f441c40d537f8a3a0cbc27f537d8b6218129bdc4c3201d3cbe79782b29d8f17ac7635379959e3e34205814f26c14dde025804d0a351afe0e686bf0d314dd6128933ea6e70c346de5371805e00cc211536f85d2244a388c4cb0dde1c429a9c4e126a54db6794810e9fff009c0148ffea6d70fb496e504fa09e13e29b4c41d1ba9035605380d4a6cf0be485c51b9a37243ea9b2c3a30ab14d8e7b28edf26c31294160c54305814d662ba9358a6bf020c0ae535d829e4cf291dcf8d159e48ea9adc0ef02b94d661f68590a60b4c1499e53579aa6492466d5355a546065a98ac2d926294d4e2f38776a6a315f428b534f871a0cf29a6c54d044545a68b490b8a69700e401a821a864b0c941c7833ca69305946d9534784a20bb4169534585da3c9a9a1c39d094d3cf62ba8f3ca683333c6a5815f18614cfe18182d4a667171c19a9333267b102c99d50458eae1c0c822533b8736129299cd27901354cde33f8502a66b1c540418222a66746f427c44b1883212c2998c32306794cbe7b286e88dfb0c04793405580aa1bf41fc46cb86261b2c374532d99b6354c0af8c3c821b050c086532b809a0d7c0154e619cc2336c20e8e58a65308849518230a64f102c25253258aa60cb2991c049008e067a872d0e513d94c86306840b0ee93e562c38f94a63f0bf48ef531d86020b52839cc1b081a1314839879493e727cc17d82f9144127ce53382fd13e54c6e2c08233233e145a98cc0a907bd4c5e2f28ecd159e3d2c29e8fa4a62b0a9c17c8e48a6270b7430d8783159e0bec2f28fa50a7a4222985c7830a7a4c2a988c38906c54bde0108714859b15b41665089a1123d2a887c4e7221d0d76266835ca53b157c9885283825a4a0a944c1412511438627390e0a35b12e48d646c386ea1b0a8a2c4e52289410e02690428f2317943c8527f87024bda901c615253929a69018a68801302e4004412180c204828d8c57b236144f629b913ca3bf15cc8ef4fcd80923f32880c1312201497605c925ca28304bc8a04095817202528c4c1db24fd46060979180839f07840e7467383ca4622271c4e30ce50c7e271831ea5ff0e2497f52f983f64be227dc39309f54b9e1c492e6a51707e4945526d871e49b295cc1f52571448e0ed9122837715240dd477f8af21dfa88fc2f1223d44be05c912e98df02fc637450b8bc2142a3b9c12b0ee51dbe2f0876e8e8300dc3a05235827e4532855c38d246917762ee90aaa10b0e0c8425037870a40da796c3831e59470e2c380b104711e4617f91c30f214b9612a92e4a62342248ef4aab961e1584555530f829a4c3618082d0a6172b3c15e5309829e128a86ec2f321b94c1e26384a2a60b3eb4161513b8a5e14d489d4fb783fa)) (q (ReplayFast.packedGroup 6 0x2f8c5c747938f263ad48558f3d8cb22fc275ad0690cb240d25fdc4e509d248c25f1cb830a0e2e725edc18d04712eee2b185c11d6a427a5d9c37b07022f1a5d6c1411e792e9e27384eb23e52d6ea63931c8f271e4c04b921f0502139c77f803920d216ec32c8bfb17762eb4a1282d316b6141c5ed804d298d2d6e5ad82e912f52d56316865896a70a0c4a347938f26230604b86588f271e4c27384eb03fa075c834855509ca13a45fd8bcf174e2eb4278903516a6141c5ed906b11820d949198f948f2741a42a784e50a92139c2748bfb179e2e9c5d984f1117e2d545a9858f206a2f8c0a491790f263c5c5d682350a0e49145ed54c782b2056c7ad54c585f220e2a5ec18d05a541a62fc8b9f20d201ac7e0500da01a2daa920c4e709d211bc1b34fbb886e52f2460c4e5118222fc06981fd0b7616cc27385ad070a3eec7db9241208502be05783e2a987092c33a54c183462e12a5fc4e509ce52de03594b6a8cf139c2749466a97b0e341a04bb197622fb255ccb9d15722e125d2cba509e22f22a5dc5b909ca13a42d6838d088a0d0aa5cc603072a3e8a148c0e705213d462a78f50a96f01a429654b58722100a9c0d3810fad43968728b16a96712b46ef4fb987223ee2286cf9f1ebe1432a58c0fd13a90fee75c8ec31c863a9c62f8c9f1d820eec2c783faa5fb151c97e54a58ad614948a7510da21a186a862c4930bfd361ea528d869e7b0a0c15c475d8ef21d743bf4eb38ed21c242ba8f3d205e08ec8624eab99360ef47554ca19d763acc1db8ca0a95f015c02e8404a95b3e7c35e54ab9eca198c7f9859d20991cc63989058a9530e648d854a78afa4dda1eec38707220f72a52cde10a0e372aa51c2eb2905528682c8a7926de29ea8a8c38722a211bc0138362a93f527c25f84c51669527e59284bb163952762f282fd1ff9526e2b581c125ed5266024804d08fd218643188610055525e17e8f70a92b13546dc52cf809a4b3aa49c56d0c6d501e7368c4d02ca33a29e8c1cb27a1446e2f19406a1c715b4178911b0c6d3b1e17f8ec6a08f0e74a1d904707850b16262840d280e438c16287950a7a190a9a1c40d268552467b88f5f0a15523e36685aaa91b0e141b34f3f8bce3cfaa45c4090bc61502a44c5e10c8542562059094a14f0e8405783e685830bec26285e3081a0b6c0a784a7280e0b02310c2df029e429a1d8c62105850ea61d8853307514ef62e193bc9fe341bc7f890d8a90f1704989548585fe477aa41c55f0c3552062b285c10c3551fe7b6879b0e763ceca3ec2fb226151ee28d8517064e4c42a3cc25705a9395e1538e56a8ef3e3476684a3094214ec2d186429e7f15e479f5307873a4c1aa3ac5cb01fa09ca88bc10f2492445aa39c56720e151c6041802aa7ef16a42d1859d05ba4c2e17d913b27ee4c2c30d546f8336021c0cf5425a84a24641748a9495df174c01c803705250a567ef8aee851f174c1478289052951b625b84bd15d94336866851aa8d716a425054698b52129aa33c38906c9519679d82bca8c7518c781408f811e05a2a31cff120dd424e7c69092a8c34e5c2008eee8e97053c3a5545f85fa1d323a5c4bb0e9551767a18f8aa2633e2c31f853d2261516e830900ea8b3102c19a8422a373131c7c346d7866a46e486c46b58d6a1b5a955c55d066a4aac8374ff98aba0cd41cd8eeb07ea3fe29f3c5e527cd515e2b98f8aa8ab147c3bf52ab9eae4daa2f4c24f0bd143fe28f8570a1db17949df50499e6e4ef2780c34703961432777c57b098e18ea547c5d10c052a2e77591bd21b129fe1ee8a77870e0d9a536c32f0881298e2b385a30b3641247f94a5b9e9e43b431f8f6d0b465012528d0ff22b5244e1c992aa8d7b29fc5458a7714a2298c52d89130d7a29b482c8f6d0f364dbc54784d10cae3c02531ca5112261af453684bd07d629dc82c87371eda3e3439e879b0e863d6477784d7151e298c24085d70cae17fc28e8a8b0ac250aa777c3eb097a3bba9b7c4bf151b178c3b14913951a29fc9b78a8f0d7a29b448982e914ee178c25f8f990ae62a2a9b7ca8d1516157c9ca8a7f0d7a29b42688a5b14ee10349b791aca097130c82549fb87de136a35eca8b14a229dc4fd9393151e179435e8a7f09760fd4818863aa8a709242e58774a8a302c42c380cf046d47062f291c0a89f103c2498478a89b195c82b46bd951615cc9c98a8e800f1a5c35e8006a89701dc04f54498b9a18c2a23c38d0076011c0628fb6a88b38fc668841d1c61510e1788ecaa88304fc78a543f8d1e040a9f2cf03066a46e2367d3e50d9d50f60338108801b00343508154a87710342618f5ca87312e490454378e92135aa1ac0d924a550ce05b8786a3af12ec8eb400986e20022090c059024143662e390d88a1b1784286539f8c224e7a781c5c71e050b3617882cca51706ac9454f099e1201cc02383dea85f010c360432b8c2a0caa96dc5c525b54b4e02692d29d9715b47654ed38aca50ba298c40b21a2186c29885330eee1cd4769543183f60a3283fd07f075d15a62b49398a85f0cd4a164b5981622d62a16c3eb25b950ae2ba83ef0b2115c62b88590a8530cbc28e905aa84f3e349cb514381b2450a79ec5611e793e9e16e8fa70c39509616d82dd1301508e58284bb161d50865a684bb167d507e16c826ea1730b6c85c541d86420cfa871cedf1eca) (ReplayFast.packedGroup 6 0xcfa5bcc4e509d201bc19f4b779e5a3be426683e295bf3f04302434189ca13a419f806f24c9073e1a081cf171a013c27284e915be52ec19f4b6d9fb23f7256fc09d009e153c2aa84e717f60f8c7968adf15c32db45ef83b717ad2b7e02790ab09ce3cb42dc847702de2dd42728adf15c22b745bb851f15c52dde02790ab09ca2fec27491b517ea2f8426a8be896eb2de45bb845308ae2dd25bbcbd308ba2dda5c6c1cf013a013c2a785550b72139c5cc8bfb07c62e4479683bb171e2e548558b9324a211dc2298adc839f013c5fd8175039d1aee27284e71f45073e02781cf21562e520e7c09d009e153c2aa84e7039e0f842668ef8839f2e445c986bb009e16e427385ad1e5a2e3c1db8b8d039e039c23d8b7108b62b845cf8be3174e18125cfc4e509d246d25c6c34116d62d7c0b28b89172a2e7c5bec62d095d0d0602780e1068210ec5be8b8d17451aee5c88b93013a153c2aa8049009a1aec5b883e11fce2e3a5d1c0e1068210ec5f54b8d82ea2e525bec04f01c20d0421d8b950d622dce25a855501c20d0421d809d0a9e139c1f18f2d16da2dca1a0c34100de042a5b9cfbb0b7212d42738f2d08ee139427584e917ca2f542298ae1067e01c41c78bed0a0e075c5d54b6d87760ef45e84b67a28e02425b0d1d902ad29de08c869d0e2e1242360c37d09211aee2dc8049009a11ea03ac0dd0231013e5c68075009e2db401b813f03460604035806900ae033c7a8407580ea2f2235ac097095d01d603a804f16da2e34358c13f1f891abe0d88bba810f139c274948c80eb2e340438bc51796013c5b6854f0aaa16e427384e9027e068c03580c300ea2d9c1f18b7d07760d940b78bc308fe2dcc22e8adc810f2f145e5804f16da13543588bc680eb013c5b68bc5179600dc0a686b1178e1ad404387270cfe1a4c3578b730092037c35d8f5b010201d45b380b922b91abe06e86af02311aee01b804901be05dc81e46b5809e2db42a4812f026a2dcc5db91f724aa0a0c111804f24ce2db2358c43306a3025c25640af8cee49da043cbc51796013c5b6837d09221abc04380df16e5021e5e5804f16da00dc2a7855509ce13a422686af08a62dcc5e1804906d602bc7ad404f971a013c5d78087176e0d440278baf010e2edc098817302f205f40c08b7d16e62d9c5e580db0d5e046434c868528650d461868bbe83a3153c0b98171046d013e043804f176d073e27584e9006a51c2043c087171907362b291ba810f3f1c5c681cf174e021c2a78232810f2e9c5d481cf175e077404386b1039a010c0e8802f02e62df40bc817d16e62d9c09590bd2865073e7e18b8c839b2f1405f80bd175e2d841068209177246245d14087974e2ea40e68b730256021c01780430d2a1b0433580f30d6a2d841a881cf17890d462dd80bf175e2e340fe8209041a051478241cf8d6a2d8434a81cd0d822dcc5d486bb0dee48741c8838507262f1c5e18bcd08b6073c283800b06a11b065b984e709d20db40e886c10bfa2f341ba8bc306ce11343b946c186da16ec2d984e70b5a2f1c1b9923f24e107460e88bc48d6b07345b9812b01b2153c35a8baf04661b045b3869502321abc0ca8bca8d8302ec340944a8d6b1a0435a86b916cd1ad635a822b177d1ad65d481cd16e61a5414f9284839b073435a8bbe8d7302d4a2546b582f22e320e8c37d24be17f45e341cd85ee153c11982f70a9e07343c98655032208e20e6cbcf03fa0bdc09d8ba900861aec01784e70bf207345e682b90bf607845e381330cd61ad45e286b9268a2f0c28381d105fe1af235cc4e709d20e148e183648d6b02e45c6817716cd021e0f0808717991abe22684e709d2115c22e8bc714ee2f0a0dbc04303c219aa043c5f9179d013e7de804f1751014615986b5036d013e0278135171a478c5e3404f810e014402781df00861abc104913916c209740168f2e8d5f010c5d19261034e1b02028d4d51719013e0ef84e509ce0db40e68b73053a3e8c0e68b7300a2013c1b68bcd24be0dd40698bc308060ecc1e78b670146001c34141cd89ca139c1b681cd1f462f320e6c36d17660dd49208bc2810f077ca608ba3034e1abc5d78087171a1ae492394d303991abe05b830d2971021e35794c11746021c5b380b522462d82a6ac29d29a70a645b98179177d448e106912304c62ee2043cb8d0d5e53045d181a70b76011c04b91230ce609741318b6d1772021c17a817d05a95306a608baf01760c3c5b0821317715306103820917722d8418480b529732e345df817d16cd49c68218bc2a48f077c14e81cc9783153c11c8fbd046d1bae3758f709183011c02582388f272304923854f09ce2f0427582f70466075c036806929821e4c5e084e70a9e0bdc11984eb03ae01b4034830d24e12f064608bc1248f1e4c27284e70b5a52e43004fbd89ce13ac0f881d696b72d6c025854f06023ef45ad4bc1812e153c9238bc129aa08d40be94d2a9ab139c27581d7299601a403681a31739534e32c8b9ea9a342f43c354cf895a2e525adc5bb16b5491e04b851d0cb2491aa66cfbb0c092bbe57787f6810f00dc27584e9010e03840154bc18a9e08cca658bc0a48f1e4c92354cb89ce13aca64c1f503ad491692282eb05be2a52922c98105c224628bcc493223941ae0378071057141a62e0904a8f27025c3c94eb5828a0ae40348fc097c7)))) (q (q (q (ReplayFast.packedGroup 6 0x3c01d80371336213441287950f363d94332803b006e266c41e88410f5e41643de4841807600dc4cd884f029a17440a78841088e120426c4841880e16f47f9931d103d20f642184db07ea227a412c00f007600dc4cd884d1081200e2e0904c8fcb200c41e87e510aa20923f2cb9f173a21cc8ed87e490ab003c01a803910e215cc2ae948710e62e1c2b682f305ae087c3f288518476484a420d45f001d20f641e800f1082179401d803713361e0c76688510ae6213431d4851801e17943c18ecd111222b425f8850909b213444084bb10f9214617e863e909b12fc2628892908300ec01b899b0f063b340078805102a15cc60d8806907b1e0c766800f1006179443882fd1e9920ae3c18ecd263e2032414c23710373ccc11847f7873641ca3f5c04120bd1f5e2d18762801f1fdc007884d0fee003c453803b006e266c44788b520b212dc2e887d7088e12047e747d78fee003c453860d007600dc4cd888f081a206c2f588b520b21cd47b6878d0fae20a402f80390b7a1fac2218aef0bfa3f0421f8ba9117d20a6124947311aa15a445f882189be3f523f5c4af0fee10942e88b8700c2018c316860321ba0ae2007c585060e4b849d493950cae400c00747e79f024162007c4b5007600dc4cd800f111a22cc4528865119e1f8e1f7855b9f0250ea007c05f00ca100c007889310aa227c1f784b50ab61fa45ce880710560be46dc455ba2c2198c7598842801f174400a84b5007600dc4cd8841104220a45ce800e802b156c2b1855f273222ea007c011001e004c00a87e30b8a1f9c43091d311111f9e2e291610f1a19943f3888110a20fbc8d684071ff51f9e865883c8fc71fac3f187e7177710348d6482980c2017c01b803900c6019416b82e905ce3bcc3d048218076208441988290abe474c2e285c10fbe1774418484185ba2eec41ec845107a21044258bc3881a157c8d64bbb8ace0e6c8c887830f1a3e343328ff5093e2204444840717752efe2af861e97770fd47fd4bb99aea09a46ce4bb78b7a11225d9c5bd088d213e25084a3081a0e6c42047f7909e1fda468c5c3275921ae90584a0909f018402f806511a24b849d48657109e100c43581a310e212b41f78dcc91a3018402f81a311a220e42568baf8cae4b8241cc037007620e2468c06100ca4e4c24e4875997a4e0c69e48399b8a4da465e47f790ea23443fb9381170e0bc441c88a69757068c65e483990721f5c01b8011001e053c0ae8cad0c5a32ba3fbc7f70fad2e9e2e790a88fef234443a88d50fee0bac86f87890d9a172c88348d190ea2e9c4688658975340946ee48d180c2017c2b488bf0346234445a805f007601944268405066a0fd46e14ba7974e21d45c688bf0ac6170c40d8b9d1072531412782dd21061f5c0a788a6974f437446a4b9f85e22e1a5cec2ed20152e4e1cb93f496cf01dc05a8b6728952e362e78b8b8ad64e6244bc885098a225a5c4c5c720a517562af8f728ad317542b44b878ada49ea5c1c38328392e06063869096f7056412c931c8d230e1496146738ce61a448804b799e6608da5bbc6110c2a0bd25b8c429087216fa5b5c4bb12192d4e2f288ee8d7f15948f046afa72a19621fcc5b908f60e1491f43438bca093c1624291863a0d320e7c6bf022d06ee349811c836f0dd47ce404f86fa0fe47df848c8087013c5bc804f03762d945cf8bfb00861394274834308762e52021cb9d17220dfc5b592a316be02f43578043026204cc5c394471725010e0db8b81044e2e0c0d38043173a079c018803b09ca13a4335868b05222dec0e7914a8523089c5c1804705222dc4a17829f04562e2a357d2a3036e152410f41cf88320d0a0dbc1cf16a606dc2d694cc839f06dc2d690ab0c0906de5ce8bfb1722487c92a825d05022dac3578b9302664a8c0178b8906fe15245af8221017a05948a981b7044e2e0a0ddc04f03762e340e74ab98d6a1112357c4e509d249ca1a0c12b2285073e27383b31e5a13942748b8f076e1aba0ddc1cf03760d021f0c383067d0d0602784e509d248c4272804f06820e3c273852d013a153c0ff8ab8868302742a7855509ca139c5bb83e106822f625bbc54f0aaa139c5bb41bb839e0274027854f0aaa1394273834703762e7c5fd83e117c20d0649c8341126d2e162d6860496e704aca1a46afa4622e420ddc347039e02742a7855507d20f840dd804f09ca13a48da84e71272139449b8b9d0683147c49d41bb809e0d0402781cf0aaa0d1c2a7809d07d20f840dd86af215605d42dc847702de2dd449846af96a62dcc0ba8bea83770d1c04e83e90aaa153c1f087b7009e00ec81e84e5126e16e404b893d0ac6170435780f31f7604fc06f847b12622e143ac872f0e3e1e2430d82d7037604144978ba38812108a5c2c4e5126e025c49e85c10ac615245c246af89ca24dc04b893d0b82158c3db804f007616e42dd85b30a9216b482081390d5e0b5c30d878b0eae2e1627c81b11e56087a357c097127a139449b85490d5e088a5a9c5b909ca13a42d68343067e0e342224ab983ea08d20e7c04f039e2e345bd8b53172a2fec5c880b9007e139427490ab24b22e4c5cf8b6b1ba204cc5ce802f02c22e24109820d170a35cc55c865e96a72dec27284e90b5a2d7c80681631f762e545c4843b16a64adc3024b9980b2068a5c6c04f16f32de48b884e509d2) (ReplayFast.packedGroup 6 0x14c221fc37d087d2bbe306909494b7050c8b149138986411a162c5e30589235625d8a5a919f170ca2d48978b82225a408cfbb10211ff626687fc885316d421447e187da1f82462c615214922fe1c98be6917b158ca4348bb8aa651ea45ac5c5294522ce2e39458915b15949f246d78aca1b5a444c5cb1111229e2b2933281ff04ac07f429186de0a42452c5d32161227e2e990a29133182496d48978c1242fa449c60d21a1223e2e98ee887e315d41f8488d8496507a444c24b233122169b98d9491030bf498b46c383c21b0a43ec4bb1db521ce17c90b890e315849b5486f801e0e540ff8fd081ff036407f48658256036422e8005249d10fe26a843e90ab178c98548518b96444a427c6591bc521362e68636908b103c422484b881e124c3fa48478b5e11ea422c04d0092124c23d4843a0da17dc82d483988b632723b8cd29076e34b2339c04d008e373c63b83b71b950f6e77591bd1e05069e0d3867287ab0f6c1ea85588527174c149443d8ba610f4772470f8e1e1dc241bc40d0dbd20ce00789129063050c5b89162800b1a1437c8004905703648a0482583e61d4a40fc31d06de0ce240cc14120e9205601680b50cc1204621b8143071a12749669289082a0cf2406c09b042249e2403c40f1fed201600785ff2052080484d47ff8162161c18082388ffb003c2c383610a362d6485381d51eea40fc092847e8ff33a3464883b71d2517c62f880ee8feb174422247f386ee0dfc75047f1805e00b46014429828610a48b147e9881a130c8e847e58aea1cf438683ed211d1f861cc8575077d1f7e2e890c48fbb008c013815c8f9f37041868daa866f0de419b47af816e02ec5ff47a9825e04623d2c3f507da29622eac6e11e763db43c784a50b4b14cc30f4509801e01cc7db81ff0c0113ce85c8fad267510fe099845709223fac3b9441b801e01247f740a381720edc051431185364a12138c5c320c24c9a130c547044503ee20684a480cb15b431840638c5a3692030ced31e724e5a02fc15f1a9d00ee1fa8eb88073092441040158ec63d0c9f8401188161b7a007c43f001e00ec00885dd173a00e400a8819119e22f441b85e5263e137c2e3824f0fc900560088b9d0ba610fc00785c3002a017c41993131029017e008800f173a404c21f805f0f063e347668acf263e3d343fc85a30b4a1e9491c880680bf170ca41906f05ba207a01cc01105e62e1a01bc041259500d62f282dd277d004e1888f8a802309843d4843f0f5e171c0078061006a00e403182b9002600443cc87970f2a1e743ab873d0d9a1b4c3338037103215b45cf8b87043e1fe416b823b05f60c5201bcedf001e018402f806300ca0bf401b87f5173e1e843ef90b90fd100de00785e50aba15cc21f85c709be182c01a803900760924153949d28a600dc20d80fb1bda13cc61c81b904d202ec90940378aba00dc01c803b1986335c13884f105ae1fb411d934a802710fc01b87f3119e20541538b870f9e18b407e8cdc802310fc0078037006a00440098039263e20643ee86110b9a025c2b68b9f170e1e9410f825b0ff20b5c31680fd05f6092c6768f71291608b41128811100a146c2df84670c05098621f87af0b8e003c030805f00c601942b1909f0f161e0c3af873d1d9a1f842b9931f0fba09844088efd0bc217547cf851f05ee506428491c3076a1ffa130c7fd213e1e2438d843f0b8e137c007860b066a3fc4a3192ab0a3a1ffc87388050bc610245d182610eed1f8621f800f0fe620542f282fd049244d444f47a98f521f843d7843f006e00ec19a8cef0fe21fcc07e87ce8fe310fc3d4906f0f063b3401b803b0f5e0cd46778ff1001e0184031931f05721f741338e588fc3003c3f0884b22c21e0c766931f0ff91fb62b985928f531ebc21f806100be00e401d87a90fea15b4a2481a3204a37742fb88388f531ebc3d488cf103210fc2e384df001e179417e82491e9a1f963ca932111491ea621f806100be00dc01d87a90ada51242fb85f90346398415387a50f9703f465e47a98b9a18443d4858109ce10fc20c80610022004c03180650a2a0ae4302849d08ce16fc5cf825a8f531ebc276843f00c2017c01b806300ca14b43d487f10f9603f45d547a9801e00d401c87a90fea15b45cf8b87043e1f7c16b823b05f61baa3d4c7e50fda0b6417287a88fdb1f9400785e1087e1ebc2e380370fda233c41b855d0a3e0bec12585410b561cbc279841b19f91fb600785770f5e018401a803900c60ae43f6851f102a15b4428821e8fdb00dc67e843f01fa399415387a48fcb1ebc030806305722e7c46788190a3e0a9c73247af8f5e2e343f647af801e00d401c8b8d117615cc3d788bd170e15b416b821f0476484c40647af801e20ac8b04569897651fca02443f801e018402f80370076018c03287af0fca266c412843f0ad2221444c8897108e103400787bd8f7a3fca21fc7e50f5e20c421f88ba908308ec7a3443f801e00ec01b899b007210fc2928889109623142bb87f7113d20c62e88039007620c485488bc9063003c2af8841263e1e5433191610fda2e748c88830908317445c5483d80822dca3f2c7af007200ec5d3886e8f5f1f943d78825801e00ec01b899b100a1ff4403839b20e615cc40a47af807600dc4cd800f0f5e2204422884d11260e6c206849f0f7b3db43cd945e8f5f)) (q (ReplayFast.packedGroup 6 0x1362801c25116d6437448b4b6b84a2243c1288bc311de400c48c874d0f2a198c3cc873d122a15cc806474d96d61d32806c55f213e187c48882d7233d400e1838251121a23bc12392272726241c485890f073a17ac2068755112e1cdc488870304a2177419789050ace50b25e1c2511786245447782f705fa2464913939527264b84483890d096a242c487840d1eee195c48b4f7787de15d42af91ad1eba0c2c7bb4bc385ee400c91393932026403417c82dd11e623d447f88f9178623da809cbaf2005403617c8900a01723cc47c88ff11ea23dc47e83ef0e15400e17c9002a00f0e2c202500385f6240a22fc40d08be50ea772c23f1dc91dd625d945f0bca1dd43ca4ffb8ac21cf438183a7285216427fbc5cb21f120ce0a280d1106509ee2e9827a94ef16049cf400f808e003a33ec0dd06fa29da27ec133026a32ca1a7c42d095902561b7831d076e02541a786f30cf908a6114838f09fa4a449fc4ff1828e127242ac24b05b2171442a4be985d2424c3c18be89fdf51fc1604feda73a136a7f5d1b10b1e1292729c5eb120537f66fe8e5304ce33a2162c14f05893f360108fcc9fcf06b40eb4fdf829e21aa7eec951098a2572513c5e50bc2178c5134fd9832e066c05884d294f729cc25b8a7a97b34c645ec4fd59fe62cca7dbc0c500e530b60778fb69813302461f826718593f4662d8d6b02be33ea586cf7116193f3e8f281a10336030c0394fcd803e096a7e3c2490bca4f020fac04b03ea01ca210c24b0816053c91d84209f7f48348db4fbd8b8e4f9a7ddca3b28ad3ee607785bf1f6f42440ae4f818b9a18d625586349ef7059465f4f7593362e0c4034f739ee612ec25f89c89ee7274c26289ca9ebf277c4ec84b713a1278e2e385cb13c53d6e1fa83eb12753d5e4b5892307da24d27a8c7a521d62a023d2c7a5149a0fbc5224f39942a0bfc57b43dd87ba2db2799d3b70bfd30ae0198031005a30aa797c14f27c53c5e2f282a09af3124c2554b6d9fbe2db265bcd9f1af2099c65b4f09829e30e2782c5bd04b6049423d4efd804e00a412d4ef3a52e4a6c0ae407180e201b424e4b6d96da0a5459c46a99dbe3d940a793090942150c3544eed85ca484a774c5330b3a127a773c3f520610b862e282e121d937d66fa8e4904ce337a772c73d0e1a0fbca15823d07820efc1ba94d09db7092c16c82bc8f0b136c3c2861e9da716fc220832f00851f8e26187e29d674b54a424ea180ce0ae2730c25902b20b3a72cca41141e0fd451c4ded92de25fc1fa892c9ba3102c1cd833521b22a2c6e1875909aa1c141d34dc3866a414486c47478e361d1a6bac2fd0bca0b741278d73910244ec694c783232133be2e5824b29151b1e03790b28d8b17745a245718ac20fd42b846b38ace46ac82c40ab8156091411a444b85f63d2c77090fc800702dc36386c50d6619fc2258003013d33b60fe81f904353376066933894ef04bc53b4cd785fa401ca2f480f8aea0fbc40745378a7614dc9eb4cc38a9a154c93c92b2995f03740ab4c9d89ca173c2df4c39911212ec845416781fa059a5f4c61f0c3a14bc2cd8f98910f12ec44341cfa8fe436a003c56b229d00060ee80070d06027c0008003039d23360a18437255d232e0588198918717944448f6d0976182c205849f0a7614fc32194530f2922e623584d29157174c300488989761e6c443d457110e18e48c78f8b0ade4ddc25d888728ae18e48c78f870c7e1d342f18888913716a415f4889942e1ff451448878aee5222210c7190d92172c07e8889234a108242ecb83232a0d1423b48499dda4aa2407c4d7273a16423f7c55f22324dba3e4c1f905711e7e16e82fb1e961e5476f86630c3a167c69b46a5805a00cc1cd856120fe1a92356c2fd0dbd0eae0168033073215841f683aa894b1dfc7af8f58821b3ca4086416b913605ac3e4432b806200cc2e484f882d71294465816b06560b6c8ee86bc865705ac16b82db0d7a0b943f784a5119615b45f488b9268a0bdc9a3814d04a2174c3cf8033008600b442493350aca06fc87d832b0dfe233445594768d5316a4161416b82d621242b088c282db056c015416b805a00cc017816d02d6221c35446a588164dc20b6c14f0d7a1ab442e816d239a23320b6c02d005e203c61c87950d4a05b261cc2fd0bca18fc455c4bb11551ab635688cd101e1794016803305fa4ff43cc88878e0643ec42446ad829e1af425288cb060a1ab4a1d88870cae1942356c02d005e1cec356816c97f7187c79b943a97eb15ac1768be9a68e071c99a44a59186212444d8be90d7a157c016803307360ebc37f87031f1a1e2c30f904d05ae16742e284a50fde05348854be997d20b8c3e44be99186157c016803310920e6c30f8f57075d2f9e17382dd13211c2e2f3834b0af2130c1ce840d0e160efa007c00f1f712d6e0078b5a97c3003ca634bdf801e4b3a5ecc00f1e112f5e007932a97ab003c7e64bd3801e4b7a5e8c00f25c92f3e00792d2979b003c9104bcb801e443a1aec00f06b92f260079128978f003c81f432b801e0caa5e2c00f20812eae007903c974f003c7f64ba3801e3f423b6c00f0ed92e7e0078f74973b003c7bd4b8d801e3c5a5c5c00f1dcd00ae007802a80e7003c0394b878b72502c021477589be1724124877496e714d429e945d0c312dc6096811696b312dc8e945318c12) (ReplayFast.packedGroup 6 0x3c546894bb7a72a1914324849923c6195c2fd85f70ba2184c2408b871bd638140fb93f925222edc2248f1f08220e8c01081c89c0b404c9d08645240a184c4f38b87042249e438a49e7971e279a6f5cb8709321744103820f0ab24a445db8449052610449748d1385aa0bd2664c3ef0f6d307e2a4822297db307c0b18d3893cf0a345b28cc913ce236c47288e111ba41a446f4ba587fe2fb45ee8ba5153d2bc66f5928e958f2d94689900a953f2a7c5788a9f07da2b1a61dc54904412f8e0a18f2922ae20c25c8c54d044120f62a3822081ff2e3c65e883d1b5e30ec13280fe971f32f49a48c228a2741f42894b659eae3d6c1f7891a86d30e1c1b44b5f8286418a04ac04317c62d945c88b8f012a2d7a289c61326a24e8470285129bef38d48e44df19b2e0c346df4d1987de262266ccd191c920a7c7064217842e156265ac54d043d0cb60158b9d065932ce5b38c4a99634e742ca45dba56a176c0e44bb9977232c46598263196933266648cd919c2099c6fb4def827a4a926e3c2671cb931ce6e78c73077a371a664ccd904ca098c66449e7937a279c4eb870b139d379e2e2948299b337bc66c82691c95328e95a9159201931a60228c68992f325c651812d196535de4d583ef281d20f641e8cbc9a4b0dec6f34c05805e00c40168c048fe70dc43f94d1b9aee37c25c3c5ad170d344e6898e511a4a0a7470a4d139c1e346c14c8d129c1f0a6c14f8e0e976f16c45db504186ca3ffe2748ffe9c6b36542c78ddc9c5f47e414b4d939b2636841878dae86cf0f7c1cf83669c5b4b441ef83a29be7161411b45999be61662280c32f0086084c10c8501252215626f9c0bf20810dee0f581e303d236046f9436f86f638bc1b78e3486f70dec1ba8e2c9bcf36046f3500d89d616fa6c0d1fb1b01379e0f281ed1bcd38161938362902b205433f92a89317141c4c54df19be2079c7324d7783ca07b47024c678082319a5fec04b03e201ca5dccbb904ca099c6bb483d87d22ff46868ddd107a3692684c303047120fe1fa83ef107d2dae5b5847a98cf00fc6334c97826204ac6834c39992e30e219cc377067103fe65c8c1f01fe40346844fb7808e3eda82dc0b317fa011c0395053809601ca78dcf1b274131f6913865898f30a74159483d86fe07b441e4c7183ee07f41464bfd98e202f405c8bfc98e3307c05a8c7281ff00bc6388c7318ce31e4098804101fe07b41bf90ac98df011c06080728b3344bc6378c7c8b2f16642978596871f0e3c1908b830a4a0d92641d0150b8244ca61dccd91876320c8068d1aa09b41346db50518b024dda826c30f1b55411e053830716f1339e6738cd8a08302dc639503f809a0e0c039503d8c2603aa634c03f18d140c69168442a04b036408d5013a10a0d8c1948448a01b01dc3a64d0b826604ac68540e98c2603a409341b7808a06da673c30d19cd400e90e922d0722111a7f0c6050936124c0934fbb8ad6173c27f4fa9897e12dc4b24f739c222e827afcf731ebd3d263b9911122b539a60a38e1b8186068a708c6130c221962704c6130c221964703cbf30c2212ba6f6c3771fc137ae13e88309b530edc92e91850521308661081631a7536262e9827f0b7d36066c08d8903d607747084d899b02381c0f08e1c9b03077c0f681e91c11325e0f081ed1b0130e66c481df1b51300e13282691bd52f0e0f6938496d7061c23b4a519c36397c2c78e6892ef102c61c43a9811a0ea2493c57f0c2a4ddc5e548fb82c2058c60146db8db632d2432c3bd10c91dae767901c8ecf0dc41da88648e9b2944048464f98762d9c641464d8c9a0604327470799020edc71b46fb99420eec1da8c968aa71614327405f80be30d227bc55317861c1c47c84f70f2a221c47b44f78e0e23fc0e388fb0aba16c45e181b10aa623e42db85bb0b7a0a1c37d84f70b3617842f184f511fa23d428e90e70c0a23cc24084c107de3eea27bc6fb038e1c1c47d88ff0aa62f0c7a687990f361cf433284f68e0f2f0c3a681b10aa6071c13f870712d625c43b587950ece24a23b5c7d11f523dc425f84c112ee255c3fe893a8ecf15947b286fb21b225244b09059280a255c2ce941513351c1e2a985b10e9a071c2db85bb0b7a0a1c1298255290a1e643cd87570e7a199427b89670f8e24948d1851d0c0a12049ff8937173e4fd227bc5b10aa615b42db85bb0b7a0a1c129825509ee1ec449187070a3a147c302892709024ffc5e5891a8e0f1ec42ae942b0e0e246a27bc55d0aa615cc2d88bc30362457c2db85bb0b7a0a1c13f84ab0ece25741cd907312a2124c4cd8605065e147427b47678b62468c1fa851d0c0a12042498fbb097e1d7625d894e8e5f195c86e470797a64fd22a9d0dd0cae37b4496897f038e25d42ae896f0fb6457c2db85bb0b7a0a1c13f81b104a609542d884ab12ca1cbc2a98b9f127e12e42ba87070b22147428f860512f612043f294368e0f12e41cd87690ece1c0438383ad16ce0f02397c55d14ee4e7c9fa897b0ade24fc28f875d0b22256c3b5899b0e5e0cbc27b474d84a22dac48b88ef178616f42dd82470b6e16c448790030cae246448a85e50e9a1e5c369900d2026147430282a5050e0a847a481cb1222147c9fd86bca02709445e188ef0e9a1e6439e91a3120940361288bc311de243c5b589172006195c48c874d0f361994240890d0976))) (q (q (ReplayFast.packedGroup 6 0x6941798050834b0f7c650900480a305cc03580b300d24bbc0ba816f046207442df841508ce421c77f81d7067a06941bd80511aee21941b7830d1bf901464328d2b1c063a4c67981310536099c02843cd879a124c6344ca18aaa153c1f14c9b993605721bdcd8106f516d626683de879b2ee424983cc8b07185486943cd994217bc68a8583079a0c1c16486590c2218ac04b935a8b0732842668d150592061423f85b50b72105c68e8583214e057268ec5ef0cb218ac16493dc9a2b4f546504be18c2a0b2c5f085be99431134650926f072245d4642ccbd184631d46868c850ee532862fb839122ea11346cc8cbd184631d46d28ddd026200fc64287731a1a11bc6e48ca106ea2052642c6990d0a1ae263fcc7f190a24fc25d8932990b12e4260896498ff25bc49a84c712b9219668e8c8519b6399472d904d1cc50dbe63f8ccf1a2a3904719836f10c932be03e8caea09b0dd4432503d8ba21802806c30d1d353d4e1458c1f0a96087a762cebb1d8a3912735ce9f1cd60c347224ea59d36399c1868e4298b73adc62d83a51d493c6e6d3830f1b6937c66f88da69d3b3d347a987ec94ff13a427385550a9e29fa714cacd1582131455a4d659d2a3a747144c5d9e363592629cc530b1e3172119c547046537866f08d970b1e373a7eecd97017e373a074c24501d13ea602481988ebb1d744b78fa912b51d767ee8fa90eb93ede8f1901d25de4594059900b1f6e2ffa805cf1b1a353ede01f912d0d06346c67e815f1f6e30f267ecccf0b1e33f27dbc02f02be04c45e18c5c9d0f45947e84215997a08546d94e239c463a1c2c78e7c89ef0a3427b8f1e9e3b4a6410e4f1b9a96163c6b641c5838a001a78cd1930b292ffe6318bff02be31b2755c021013538d606894b4994338d46ed46fb8df63aac6504e8383821412739c0b9017e3202032c06505e921ae205886a9ca3157c2b0892a9c973b3ca5a4271873609c271acdc9077a31d2710c0eb033138766b78cff02be317a70ac14315e135262a3821f1a924a62707c15b04ae00aa64dc09701dd2d662e28b5898af01a415c474d9936315c03b874c9b1736ac688829d1b1514c62e185308f9f1f3c6cd4c1382ca304a706c15f02c231226fcc5cd21d137b68fe82349bcb41346cd4dc7832603fa6e2c439183d363e75c8e430b1e3b0a5f8c14317e22bc2697c5bf0c0209d46b04cf78956377a64ece031b8e33ca062c0c50a111d366978cf70e9a315a12dc073253614b400d825b193934962948072812b02549704d1b99e6314c0af8d649947227c5af4bb98bee02b2000c12d00012ede77f8fe705252b1ea37815d03352a7e1868d8e91cb16ec616476b9d2639ec1848e5c868b0c34710421582c234f20d3cbd11e3d02569ca809511ca069c0a1914d0c923b3c80e813726a9069e9ca80951d9e48bc32b85fb0bee23940d386490c8a3b3c35b84d105a2184c10a8fbb0ed612a46fb8dcd04120a3454f8f511aee0b647398e8309e237e210ac345042a45124f3cf1f051a16ec10b4001853a0002472d395012a195c4728ecf1945239604a8ecf245e02543098a5b012a195c25680951d9e40740d38b8f0cae17bc2fd85f70c8a192430989e7274237b49588fbb176e4fe41468bb9175223924f3c6131d9e40745c784811a363eec5638bb727f2279a5dbc4d1176d346e1a282151e8a346a4f3c48109a2279a563c6130a9a4d3477f823903223bfc56383d50471346e1c6834521320cf48648ffe834f069c04a8ecf012e328e80e94ce98d3050c8a64513808231a210ac38d2661069e9ca8095034e17dc324864509a2184c038818b046e08e410792ed0ab2144c1d1802903ad069e2c281a70c26086493c80951d9e026a0d3c585012a3b3c9178095042a19542fb86570bf63b3c3098a5b203a328c2598d1b044a069a68dc4b30159328e04a8ecf203a195c25985f7040e02b210ac0950cae12cc10a4c99841e15621bdcd2506f637940f38e1c9857314c5b38c98842b085430980950bee17ec3248ecf245e328c6158a5b203a37dc10785591bda346c6e24deda0fa3c6a6e2cec9197a308c6d28dcd1a7a37146e48131008a37b2651cecf040e40746fb4215812a17dc3098214834f32f46bd8c231b4a34f46c2815f034d08561c68345067a001c1918214981f01a465148fb9e324d6a36dc6db11f6303c6534e058abe0b745fd4095812a195c2574d498a8e153c13d821e999b192411b4c1f906209f45af4ba59b66308c0b18d3c812b4ea404a93950c92191460f80950bee38d49ca8649012a0ffc2fd91c8886f33340b08d4881ff36846dc83091b5d02562fb80951f7610dc8f180070412081c1ff81c50932126c82d8fb709ca17ec2e88419207a03fa04ac095272a19243228ba5183f40740618236974b0ffc5d24bb7971e2d948e44ba5a72a192404a85fb09d717dc6fb432d843630ec5f140ad9b2a37742c78dcc812b126c24c85f70ba2184c8f19205272a2edc5d280ad041607dc5f182090a263edc27592331e3a0252056d3950c92191424d8499015a032c46080e9848601ca056c5f7176e2e9460f93950bee2edc5d2934d086e126424d85d10c264a3c4188f2901d2094c196935101590cb61228bfc815b191432488c123c60da41968deb1c0a02b49d54e05831608e26f5c1f11fcd2e9621b849b0c26081c5d28af09a27) (ReplayFast.packedGroup 6 0x4fbc2668d308f0325245528914834b031432c862b0c22124c2f783e70c5a17ec02882d709022c5c4bf8a931682053c9d284b50c5e1e042c380b1034a4d6c9778d3c8f0325fc87289ed26ae333c125830d249503163c080c50926014416b84811ac60bbc365c6cb2846271450f86cf854e335a365c6cb12d62cd44ed8a350816172c07e86ce8d97206c6ba89d5145e2f3c15382fd0d9535d625d8fdb09b21d0c766945f1e8e285a40dc96111d2206c47f4d638b9a43746bc806496e71aa417d8af0954b0bec4b088e9118623fa3c0c051168201442498b1712fe0314240840b0f020bbc87289ed1482172c367c6cf179d1e062498051162e25fc06285cd05ae2a4c21090dd13d9031616b805109260f340628b1528462c1450f851b8cd2517a062c2d700a2124c1e6851b095a031451a82fd06023a6a062c2d700a2124c1e6851b095a0314a108b7324063b0228dc4ad0a3618f4266803528463b0201ac4cd0b863b0425982fb006a1e021e6c4931c12296c0288b4f12fe12045ae8b17277a1e3433284d9096a13741f487831f1a0b5c22684ad16822a946ef9397203a459406183cd26311e063c08a2e9a93463c8738af30c5e3e1a698c4bb0816267452e85cb0af63f1c4fe4cf389b221f63328888818b437c3c18f8d1d9a3d1c43e80c51967517c517487d8b86102c43e93970bca285a5b9cb5d169a2c5459f89eb147e206e17e88c28f03206c3c08d7514691e0625d878090372a0425987808bd317a4520463d88ca2c5c56c942314ca2c141ce93f728fe127a232caa50c7a119431782fb0816206c52e463d954a170c6598a7915d6031486f857b16e618f2659c62f19661e045404aa5954a2d02659c40b0c5e2a943c08af328fe3d723c0c78115e31e544434aa58c5e102c57e881ba39e437a317c62f0976131c579462f969e12e457e40c59682031459a44b3950212cc549451b96ba2c545488b3f2842102ca3f849f0a8614ec3c88a3e8a1343b451a44b3897629e2232ca7905fe28ba062c4c115d5014602880970965014606284cd092e12540628cf300a2096e05883df009a03a2062caf1099e031457884b30c2233cc028820f05e60bc4a2485ef1e42478c2328aa51a91031602884b305e218b431791e3092a125c062825b10360914284425b80a22bc4259862d0c5e0bc4179861108d611946598497092a07fc122851b04b52bc624984b3289a12cc308849715e21734255805123c633cc1068ddf0c560bc46988d499b7a373432782fb0f4934c66958875045a4d6a695cb6518fe3ada68ece65025a34c2062c047018932ce7d981fd1a5d2a967ff8cf11f9a0e8a259c49300a212cc9c9865923c6377a327ccb30c9e0fbc5524d15895a33f632c8dde8a3708b4112851a99e74a040284cf1845a1562284c611092e17340778509002e0572661cfb51bbd32ce1fa864e994f1a5c3b94c9b83aa45f202fc05f19a132562679096991f053c4bb427b84f64a62642c773023203746534c838ee6001434c40519af20142628c1591c1d151630685448ac7158c641481981c620625f8c55f28552f3e1729108977304ac8bf4bab82564092295c5571985071629581c490cb15849bf455b896e156a421c5c522191abe30a8bce8c9f2bdc1f68acc8c8f1a4c3b941a587be06941f1804d17a5119e273836481530a9c528405180a202a497785fb0bfa363a054c0510bf6377a028c05122ca02a46ef433d808a00fc64a40a9815201448b28bb8815301441c8921c80a3124c054805117e62fc2028c0a90bee01445d8833c87cf184452d4051815201441c892eb245e0ffc02b80c7099a066406f846f175604dc21c8c1f0aa2155c1f3433d828644747928f52858f087c14b94028153124c233833d01520b1c24b81a31bbd0cf619e8467099a0b1c1d9844d07be0f3623783cc88cf0cf416380511d7238745b2434199e21abc6b1433d858e4bbc6ef42c780a20cf41a0864f058e39a426683df08de0682163c33d0c9e38441a084cd0bde01440be817907be013423392b1178a0b1c42186590c8e0f8c5e982f4908705f41ef804d1c2217bc0bc8bc510862194315821f203a01a48ac486597a63e52327d2ef06790d0619e8e69068111a671c830d1cb90d0619e8e350bee01441a0817b10ca11a49ca8c7e86830cf41a08e350bee01440d0846b0c9e3edc8058d1b17fe33f41db86af82be3142327cb651c721abc186864e8d5f32cc6474341867a38d42fb8051089a06040bc88650d5e19643238f7905ea09745b283408d5f2ebc028833d030217dc71a86af10cb3f447db88499a360eec5ff46af98fe11a2275c0d1080511a675b8e410b1e3afa19ec4eb067a1aba1a0ccf3068234aa19ec46909d601440588875067a195c63f85f71bc113ae23484cd032a0cf4275446980a2206c424886503323ea423481250c2217bc5d585bf058e18448af8d491bd92196236844d190921269c986589037065c236819c879b317c67f8c9f079a34ca20acc75197a343461183cd90921dca028c051079a05cc75243cd80a2377a1bdce2b1a2e0a6c70f433d818e52d2028c0510bee1254165833c86df18441788c9a867b05c40c48df68597031c2024051879a0144249923480a3124c1e68175272a0f3480e85f71c2201a42f781730cb218ac02885bb059603b49ad815d0042206a028d2ef02ea)) (q (ReplayFast.packedGroup 6 0xd9c5b68ec5164a2d3c5798b350bc620da1b3c1d1203a030c0c091e325de3b3c05485fd0bf601a42fa8a7f25fa0d9c87a86310c22109469741d1a03a030c8f18caf03a10da62de82d486cf3df42578d8f1b1907460e88147015240740358ecf00d2289c0ad85fb23c6030c2fa8f47046e08c45b685811daa3df41b78ed683a302a42fe85fb23c64bbc9ea8b6d1d8a25ac5928b4f04f62a0459a93ed0bc6190c20082c08153074418091e303a20c1c0544327a8e6276a054d01d25de07440bc8173030205f4054832726323c44a014327a03a52fc2fb8ecf0ba21064059916525de2db47be8611064e307c1b38f570e990d9e5b68780864f2db47be85d121d102a680e8ecf207a07440be818102e64bbc8b2901d1d9e174402b806b02f238441b483b314fe4c647ca901f064e0d9c71681d5173a2e7c2df8f2904aa2e445aa83f31fa225ac47c80a911c50fce3ae8d8d1c524d0411e83f31a351c2e44082a722cd0fce1f9858f17fe314c68e803f10290da69778e11203a3b3c035916516da29445aa836909ce421c60f901286d34594977848106d21c2c74388cd1c2a316c5b48ae115391c2e4ae8951126a3d5c385896894a32db432c8a51210e16049538327273d29461b48b4714a225ac619c2db15012946528830f186638ec6a681631ead2d1e73e8e231cee334c64541d1a5de0742000c0b70001289e30a8a270b760b520e8d01d28a20742513c5d101d63f3a0e8c1d1012a2ebc47dc96b164a2bcc5a682e907ca2fec59a41d183a22d1c8f18b6d1cd5074680e8ecf22ca478c32c81d105e23b2c314822083a3407432c91e30bee030c5a38a2703a218b45b687dd254e23ec13d8a51061a39020e8ce110fba4ba40e848fb9aca324c57941d1a03a3b3c2e880c322ca478c90081d111f5289e80e8b4700d2051c0358fcf1c22407476785d1018601a48f18147046248f4075455795062a145138a748aa315442ab83e29b0336045804d559aaa29ac2648a589aab3ce487684c9144935462d786009883355466f815f1881334e1db8af28c67175c3194c37986e334c0af8d5099b3157c88c4cc39672053c5424a27944e3e625a3c17f168e478c657d3d309a52d1e268809502fe12d42408b4723c6191411b4b479f562c9459a8af3168e179c1a5845e957316b42dc8ab8987730ec6c4821a98af16b42dd85b91da5101683586c718ae1012637c06f25e9311e1538cd8987f36c46dd83091b452dc65b88dd8986730fc623830f1865300603c807d180117ce426865887cb157c86740d381a60f92283c5f30b7d05ae016850702d52dc66f184d51ba52a7e6618dad153e36720faccaf23b244b20dec29b16e106be63781f5037a06ba6c6d49f169d360607e89ca9a0f1fdc5654343966e2c9c5418a37029e0d0a613c56b1d05305e09781351a0d23ee41e88fa8a0f305c2838c268c7b2d9431e4d798bc6179447a4d758bda16fa6b8c64f096530760ea82388a0f141c60e4d6783aa08d26b1c5e30bca2892253c57327c2129a6afccfd1a931734a494d3184960b649d84cfb8ae64f8a67ac40d0ad133ce3278b4e87cf0adc1f34cdb9baa376c26a8dcc99af3c6c6cb4ccf83d63e72661ccc306160c246c64cc39b3e0c3c6c8428f837e0a3a399c39d0e664ff2647d347031a4d12631d0591eda222262ac5c927992a9632c8e8494cb21cc51c488594d22a1240dcceb1caa099c6ff47819ae231840af8d008d9733a46af815f189918f67ad89288c5f32fc612815f1a7d12ce56983eb15f9119662a8cf502be359a1e6c8851b4909ee54082fb169d031613d821e8177365405d8c22806b031404b8034818b00d424984ad27263cf201ac0c5096600d417784930c2a296c1e6849700a2419c587896b13b60c049c98a3501fa0a9c5a782fd19a900d69c983cd00a200d459a8493161e25ac540814f08160b5c5a78d6305f617dc9b187951ee2352201ac3cd00a2124c58782d7169a12b49c98659169e00d423243cd879a0bc4259d393018a196425943cda7260f32259d1e319850f36249805109020f345328b1705f6508c6798b04879b18f41e6862f0c5a124c3088a5b018a12cc17991e305f61b2a259c63d079a18bc31685fb00a212cc53c82f3133a34c42668e63054e27f2365c49300a21e0440d8c8f296232f231ec3cd0c5e18b4249861114b6031402882f323c61b2a317cd63079b19642498051079a2c5c58a8a65160a0b5c2d243cd80a20b5c1e68b41167e29e42e190ed145d0f36249805105ae18bc2668493079a12ec2548ec08c5f18f43178b5d15222beca3f93c2910f3d943318886818b4e4c0624a1f8ace0fac3c248878c3e3ba430e487d8b8a270a356c5e50d591ebe0cf82c9033116969fb82fb0976221ca3f8795093e198c2d243e7856a01ca0e7cf670c3a1e0c7c681a59d9a1dea062c49300a20b5c24080c50cb217ec31683e7034a0bbc0e746cba1ca32f20e7c6cb21ca27b452082a719b5069606285f70926014416b81a512d62a045878b4f166a0bec205814f26c61e547b8918f21ce18bc0e741a5818a124c32c83e70c5a17ec0d282f30926014424087af2846299458284d905f621f23d7c2d700a2124c3c0881b05f6323c4ea824b01fa32f46678cdb19d2492c80e916525de060406187af05620a9c0b9817919f6212463192bf1949206e259899d14f2) (ReplayFast.packedGroup 6 0x22f45a1481596a23f4c1a146538ca62ca45428a39168a0be42e08e9f1d32113c80446538abe358c32985c114fa0bec74e8781847608da36fd3c700aa0bd473886df128e27cc67280fd1b0227744cc89df1d8e262236fce890ba217fc90a814502764f3c5b6427b8cb2015430185d30ba20bd4738827b0dbe3f4c5a84777a10a3eea36fc0550b9e1ddc36f8b29150a2c4c51c8b45081217ac12788968dbf1b7c53590ed14491dde2e185c116151b7e2b98d630abe4754262888521da28b2329c5731ac6157c844948323aa35543c5873d0fda08ec9ea45cf8b9e46ca2edc4d118fa194a043cb3709862bd202ac055175e021a289d0bb10e5021e043805509a2025447d450b8b9634c202ac05505d725bc4a8896b0ae625743fb892280ab015440a82eb010e2ca425a8b39159a10347f9873b1e76199c2858c8f07ba277c51c82f705ca3bd2285cb3914ca2a12280c615194502a62f185e116450156280808700aa0bac05484d3012e15b43088ecf0956296c43a85872671140602a80a91a291126178930c880321d431686da80ab0bac02a82d7010e12d49868c330ae60b6c5358a7527c21d9202ac055102a174424d82eb060218440548b5b01d63f621eec2f105a101562708815010e134c24c849b096a176c17b819528ae1e5c3ca86d31eca1d9402a90dd0b0e4fd41cb930913a6100451682350396527202ac087096a0bdca2b87951eca1e643af8195032615b426983b30ba2126417580a90bf617dc2c393f5078e0e841e9851500aa524c38a84331dfe1b6c104940280ab144c04b86110c5a37141ee86df10ea373464b82350b3208f410985010fe6163c0e58cc70892015428584071fa91d965358a4d1fea29d236fc62d07ba3652270c4e11649176e17580a927d6021c26984990936176a318c7950cd2198c31845db81621b7a2a6c5c525390c9e5df832715910bae3c082eb010e053425a854d16262ce486d87350e761b3479d8a65150a323c4ef8bcf14711536054854d0bb633f439cc5cd05e2524a2edc54d010e063405492171b79153617584aa8a8f0bec9158f8a85d7021c1758547164a2d3c2ed82db05ca15322edc18d096a190c2ed8a808c873fbc59a4547810e134c2a3818b031a1ce22edc15b191e15b4166944305e217ec2fb84310e2a47b432181f70bb51ce645b849909361b7a2a3c08709a6126424d818b031a151c44186df8b0e03a411b4547810e12d40c6818b0936126426985470ae6053436f93e30932126c20046df8ae605349f18f4714e9151e2f185730c761e547b28587046e0b04200c89501d10bae043814d08022c945a78b4d166a1d947b6854705c60bac2a6ca81191e276a2a3c79b0f1a2d345a78b250bc6021c25a863b0a5e187a200c087029a12d42a3840116522a145a88b390abe10342508f6d0f1a41c464789de8803021c20093b3191e4f1a200c087096a0534200854c8c63405459845478a8e2ca45a88b3905c61034250862f9eda1e345df454d8ae615322a3c5730a8e153658d8b270abe3e3a2a3c57327c610041718b368803178c2b993e30c76336459b4087a72a021a12dc4c315e5021e054808704b625443ae895d080212044b785e312d615cc60d87970e463e6c0898ef088031e0412dc0870152096c2008ef1026e12ac43a820d042910066f7825b102a173420084ab2925100640a80870b9a02a420044e1966a2a0413d873888030bc42b680970c220dbc9ad822d28dd0f763088097041a371443a425b87ba021c24c849b22ee096a1eec49b102a173404380a916da10041ee86112546025c710440196da13846ed8b6d253e10046f144e181961ada1eecddb086618ba043c4e1010e02a424083dd12de25444b5875d12ba15cc2f1863b0f2e1c8c7cd81130332378c4b580a90bee37840588e4a87bb138404380a90eee289c2e68ecf09561b7c31881430a8e153424e83dd1bb5289e05494b28eef02a42fd86590eee1554931862d144e2faa3bbc6590c2213840438ecf0152296c36fc4ab10ea376c04d8085144d13860a684e112de1ddc4a844e189c21b7c04380a91d9e378c63486b708011b7e04380a90dbe33da513d3f516d91b7e6c68ecf0bee12ac91780ac8803376c31684011b6913860548d15010f1b7c04380a91bc5021e27088150c2202a451385d10932126c5b680871c41289e0588b6c8dbf138405484810bf6289c4b789510eba25ac4ae85731be2178c2068c1b05ee1e5c3918f9b0226066405886df1269289e2fd881509c2174424d80a9144e376c0548a50944f138440a8b6d0bf618442e8849b0152294451391f11195021e2aa854f14fe021c8c64a27970e289c43a4a518c2210cc31686db24c6289e9518e20906f1d746f14815815219648d3478192de25440a6877792d615cc9f1895c89c313843bb85d10ada18c42128ee321ba025c3088fb88eef138405491a68e9b180415a8d2e89c302a427085fb06023d1c5b68df08c8718442e88f63012e15b4178944317c6229411084250862026c7dd8c0e89c3174432c86110152025c2b680ef09c218b46ed93db0b0e2db2270c56d012e18440ae93db010620f2200cf7b18490fce2198e8486cf3d348ef85e314490afe30f87831d9a2b3c15f8a851502477c4fc41d189c21ddc9a985e1165102a605485fb25c202a42fe85fb23c64bbc0e882f70302))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd4579943b08433db43c690c3268a276a0b3c33b02ce10845a480a7239a2bd4593834b166e10340438f5d0e6e1c343f08aca8843029c2be8b27166e10348e68af5010e3d7439b83431595059e19d80a7060a059c9a293b282cf0cec05391cd060a059c12884210b0a2d6c7c8933f113e12d40a6818b080e08e40e58bbf0f161e0c3af8f8d09422c6c5748f3f16651086053830502ce09442e8857d294e148c78382d502b6062c60e8b9c82cf174405391cd00aa10847c884b50abe2efc3c587830e1a3e3431881671396289456e82a704923d74421840701e612bc2224421814e4734182857d0a4612d42af8bbf0f161e0c7c6855702ce2b741a18ab482cf103424f943b0a7e26e40b38a1486770cec5418b37029e029c51b88730dc23db427943b18c361e0c7c6814f094612842a185a907610cee05393c7067629ac5408a750abe2fec9d48a588677029c9e39395096a0cec51a8b35049e0be485b433b814e4ea42af833b05f2108219dc0a727524e5425a85ab0abe12d430f878b0f061c347c68acf067616742cf92390c632b0458d8b3315d20d2c3f045ab8b0a157c30f87831f1a16ac0a7946b216d16ae2af861f0aaf1e2c5748343158113ce9d484f28a9b2c045818bfb15ad146e4e593af138513ce04384f28a17272c4e987e9137110865168a2517f6285219dc4b506764b5c58d814f24110cee2af833b0fd22ccc1a587e115810cee574814f2431021e0438b2685d70be486a426d83aa2f2a053c0a705d5059e2f58898814f059c59480a700aa142c59c840d0f2622dc178856d109a28e425585eb0bae09b44ef8251268e2e2c0ad81bf084109b651c8b3905ca0a9c9868a390492183456688b7029a05640ad9335267606c439a86cd104209b45a280f329362e74015833b088d142e0b38055014e2ce45668b29095e2d442068b4f0ac219645f78ebd05d242d4742878305da3e344ef8ff508aa226451c44f3964e2cdc9a18af4864f277451b8bcf1621059e0538167064e138617786fc889702e476c912c88432e7444f4327864e029c0b38b2513960bc451282490ada15cc98f82fd054e3bb43cb823b0da6088478b92a30602504a193c327293e2cd42068a350f7a2b221b3cb5b06024c747c991f7251e04fc7ec43278ae6059c05382f1064e445c1b3930f27c50d9e58189d3145a03f417282fd0602337a193c0a702ce0bc42b685d70c664c342b9814d266a4f8c44a89d3145a0b9417e82a706023b5c72491ed18a217e494581f906764ad20b3c0a702ce0afe180934483a33a0469184571d11059e9d981d102ce2c9c51289cb05fa15320b3d3b303a21964053830102cd07465a6949f166a146c51a41679ac64ecc2b984af02ce3a6c17e8a2c82cf13147cc8d068153174430185ff04022eb490a901b028a065c9518f34814f02a40538a8114ea2a14535857320e60e745c98a58815302a415f80a70ada059c255915e82cf2c4c59c82db0b9a330c594912b0f2618444ef80fd08424db40b38b4b0b024d6c656862d1955059e2e5824b05b6183c0e886a702cd0afe05380a909560b6c27082db22be0bec15f836705f615cc2f18f4d08961e540a78327160510262c083438ac21f92193c4090a1502a60548a85110a29ac2f18a810ae618ec3ca8f650ec90b060a7934281530b6c054406580ca4b62054c0a9165228e417c8cc3167210342798acc8153029c90b80a906ce0c9c1a18d630ae63d343cc87950ebe1cf47b282c1145a2ccc179824f2276467c598851f28aa3d8474e911515d10c9e19383679ac62c945128b1b1e9a3b844394327864e0d0e6c68642864f160482884e71ac6175c3088f4d0f321e547b282c1145a15b41798a77049e44ec560832717a60e842df8b9d037e1c52193cae916da1f92054c0a7242e358c1a180a9064e092c1b382c516690d9e12585ab0da615cc7a6844b0f2a053c76f8a2d16663b6c776949d0a8608ec0e58feb28062ba21a1cb2513962c6c2b9814f08950c9e6b180a9049616ac36983270a7a15cc76d8b35029e446a193cd630896053c5168eed293a29dc11d81cb280622ea15fc9cb0153274c7af8fee814f029c0548b51169e157c54282e305ee28e41278cc3057d02a605382f701522a045358a830ae6157c2f18f4b0f321e5439e8663116a26645df909f05ae467c53e40a9814e0bdc1a180a9164a0c9c8c785771e5e2cd2193c0a9164a015451a8855117a18c2054c2e3014e0bdc66c8366814f029c25a80a9150a2d441718a3919862ce477d887281530c9c0548a810ae64f1c2ab40a9864e02a405384b50ca62d348c782e30aee3e6459a4653864e029c32980a9096a15cc31d87950cc60b8c5df4327814e12d402a8327150229ac5418a8d0f2a198c45a89990dbe427c53e432780aa0c9c5a68a3505c643b42e285c10c63276c36f8b42864f015419386df0ca6358c25a85730c6218ea36fc5d30a4a1b1632c85fe8c630b8c31843279ac612d42b9863b0f2a198c9dd83270ca728dc17f8342814f029c02a93c70cb2194c5948a8516a228e417c8e711d3e3a6417a8453089e3a448048ef90b821b12329c659278e485c74f83431ac636342b9855f06ce42243ca859f1dbe198c69b8557910a155a13dc5c310f9029e02a93c70cb209ec82885810dbe174c2ff851d0a4e14941f380a7102a194c5a78a81146a) (q (ReplayFast.packedGroup 6 0x261208fc2db05d2267a052c0a900aa029425f84bb156612bc32c949f022f377c321803a814b02a402a82e50d9e12bc32c8f7d1bbe134c0bf817b02ea0ecc64f8d331ade01f406e80a50d061a5c08f81170afa122426c457d8e8a1d0c3318ecd21864dbc51f455b895e2a92054c0a900fd151e6f5931c8a3705d40c083dc8967015c5cc445f82be33e2192c3eb0ab50b1e2068fde852b0b6c5b940a981520a544e889ed13b20d9c4d8429581520b1c14a8b2d168212dc56990591f1a1d0c26d84b311a62dec180845e852b02a4163832511222dec180845f06022dec590829509a62b9c1f78575073a136c3a487450e1a3d941e09439013a05340ce81a10272049a1b3c4b707ea1f9a192c2e501520b1c5bd830106ce12dc19284dd8b0e230422f43258c9e0c921b3c30116f622a41b3829508bf0bc428d4367958a0fd417284db0e9e199c51982a7063208ec7a383258afa179a054c2c7064a3d7c05489cd139215cc0d289b51e8e08ec4d3856109b902a619280a913aa3d7c4d690591eda1e6ca2f898c81534dbc3cd86650f321cf42b983251ebe0b1c3088b5b0602117c3f18cfb20e61fdc26c814d072e1204241930d1346269405488c50c520d9a22fc3010ae6261c17e845f1e8e08eca0d89a888bf3d7c26989b71b7e0fbc8b68e94864b0b9422f8547293e0c922a3c45f05ca0b1c2b985970976151c5b64597858e117c17286cf0ae6288c50381a50ac20fd45088f470476194a2a3ca231082484a26ec3f50ca5117e17282c7097e1b3c22f844902b2053451793e30aee15ec4638a170ffe07542b6892688bf0b9425f86cf0b56117c0a68cfb0d4d117e9b7879b0cca12fc163859709b212043088301261a28141b3862d01510c963678a28858f0c9416389d114e62c84172814f0c650b1e192865f0ae60b1c4ca8f5f134e27247738640858f0b9426e82e50ae6092c22f854715660b1c3cc94851445197e4e68a6f163a527c1728b7289bb29a426e41a587de136c3a287431eca06922a3c4bb029e151a22fc2fb04960b942b98b6d0a8e3e2c0a787990f2a1e7443f887b15b63b7c3338edb0626117c18a46438d8e3f12319c6331455137636789f488bf14d42a182b11dc90c9622f832513da26844d88f5f13b20b6c1fa86a91f110c9622f832508be0b9432186d508be0b9432f8295096e1d1c1fa84dc8cbf0b942f3874707ea136c3a487451dbe1aa432f474785ca2b140a78633141d179e1ff84d30c9e3aea22fc45f0bcd1b5636a8f5f0bce27b44d089d905b61aa43a284db0e470fd44d846d588be1b54192ca7b1526295c19286df87ea3dfa36ac2e50daa12dc0a786a90c661d1472c84da8dab0b945628b4107ea1b7c14a84dd94660be415384dd06260b1c374853d1dbe3b6a26ec6d50e92137422b845521dd1b7e5628b4107ea136c3a487451dbe15f432fc2c70a7a4e32163c7030ac20fd49fa8397075a023439e856d28363fec11d82c68afb0ffc269857c88bf0b942f184bf0d9e117c32f840d21261d0c26d8f5113fa15cc5c990728cbf29e42cb8a4a88bf12fc17286cf0bc6092c22f82fb237e1b9c3a1831506260ac415784db09b21a9c05f8487113a228432f46a78b2e2822329ccb109b5190e5a0814f148218ce17c82a722d118c61f78a028bcf179c22f899d0b2e26422f3c9d50b2e26a22d5c85109061d1a2cbc4bf1dce4dba0ddc1bb0e4d16362c68a9907ea2b8a2c6c3ef220515f675b862d1cf915e611d85968aaf2a843598aea8a8b15142a6c3eb282d15161ff84af1d6d14fe8358604859b0b340c6911e864b3b347c694a114ad070635989ac800f07046138325000d129e20684a68a47148c26384c515c5148e57584c91639146e9fa91ed173d142e2f385eb147909b62bf861516f60c047a387ff1182083c13644f38bd600e21e1c57906961c343af83c327a23cfa242c51d210d118e2c0823688bf0b6c2628fee888b15ec19340658b9a0192210c2fb19dd0c9e0a7839d098e0c9a1f8d0dd138104ee2e9813a8763317c742816519fd0d662bf835920f5074e0e985290a2d04ee1f3860281d704ec075433b8bc613142068be8864f0b6ca3f94690a8d0b0617481ce814f029c439427b8a4a1ddc84641e1838e5292053cfad09860b0202ac0a7275201fc4a880a700aa0c9c49a833b04f607844b4427b860a09ea19dc93512ba25b4182833b0b8a4d14471433ba096248a193c07f126a25440538055067625a419381e18cae17342ff895d0a3a07843bf433b814e0c1c0538fab0cae0c9e03f895d12d6243c49a89511c0a25b203fc0a7175e01fa13dc6571f55021e824808683c33fa4a1d416791364d82043c14f076214cc251407f814e0cec18291cd02ce01fc5928b4d166a2c3c579842126f501fe053833b02ce4734193827b164e22c459b8b11226e021c57a8b490aea403c1ce85e706961cdc39a845f12261c343af8723090a0efc1f88f3f0efe118c2c681e126061514341807f013d09ee19d8167014e0c149a2855f014e473413d93b30c361e243c186cd1f1a146c222855f0a9a2f3c51287e9142911165818bcf14590c9e05391cd060a148c25a8445166e2c4457a900f0e6a1b349a28326888b029c1828523096a47342af934504f64ecc30c850b0a9a1e243c186cd1f1a2f3c516900f1429059e19d80a7239a0c140b38b25169a) (ReplayFast.packedGroup 6 0x1e4c10a86591d96043c088801f00ce026a051c0a5006a02642be80a516ee19642e680a323ee17b4207944f18ae110423d84cd251e0e0c1908f2d0282173c19f40a38f260264052884b018217e46ca8dcd014a1134056859919b6377465e8dd503d604cc0d781930322028a0d7c1af00823432051cdd5197a04cc66d819708ea028a2cccb0f0f96276a060c793013215f432c85cd0c0a36546d281e909fa3734052844d0182336c1e681950326319c0d7ccbd1baa343401785030d263212060c0a5067a011c0608081079a06540c78479179211f40a585bd071206ba19ec0a5089a1662051cdcd067a31d46e48cbd1baa028c01793368f2702642be87930f7b19642b685f28f27020c2be877f0cb11dde1be83711d59166627e85991b4a32f46e68d951baa31d40f4802f06fa1dda3c0c22d01d200649ed477f8c4e0dba3bbc03f2595193e2478dae8c4b08dc798823089fb13f43bb442b9aba058c62541a5819608b499c4099814a069421584ab081e513c403864f024a048c4cd84af0c5a0c845c19257038a526c81f8099005510ae052842b034a15f432c84ab0c221894207944f0926193c092899b157210043388fb8885706942be80a50956103c32c920f0c221894a278493100e193c09c8179024a266c55c81a305722e0c21580cf1fc2173c7f393c9071d1dde6d1813119750fde811906b07ed1d9623e850f270d1d3e17e85e51fae4702293c5271a491a9e15383268ca70c5415386e7143a27e49bc8a2c88cf27e417d8a38886f26fc1f789ec86730bac21b8ce702c2304a131cc03198a098c66a42eb9aae33840af8c42834b0294266857d0cb218b419c8467031a05d40d28f131e2a1b1c32941a588ce02940ba818d067215f432c862d099a12d4255811707fe1a9c0d282ea8dab1d1c36a874f07de26fc4db89b305fa25da233c339014a15f432c86250c521844266846703260604255811707fe103c24986cf08f61d9404b8f2920c6419403780670c0a026c99c80230a1e0d923b2c48f05d51b5636a89de8e9f27b44dd89d50d5e27123a3c9831a32263236ac9b91386274c32fc40b0d590c9e4ef89b913a626649f6832688cf0ce4052857d0cb2189430884cd0cbe47dc90685ed081e11ec08b83ff08ce065c95186cf97da0baa32fc57d014a196431684ab0d4e197a357c5e528c1069616d93b51342264c4ce81a5132d17b64a38111223a48a49b645db943a0bf458941c1812e070219cc4ab0afa19643128629067217b418080a50afa124c207819308f6196430884cd1ffe176a354cd7119e517b62be83390cb20c0432f448f9a72058465c4339814a13342be86590c5a2114249840f0832189422685ed1dae47b473086a723ee10ec8f59065021211ec302812925724c340ad8c5117ae0c6c90884ed05ca0ffc6238c3f01fe0df424787270e521a4c378811d0672347a353ce6113360b44338c493081e2dac0ad86ae8bdb02942be84930cb2103c31286290c2213347ff865f23ee11ec2edc5db0c0a519c6ba85ed1f9a143c9b245db8bf241942ed84e71e51197e052840f0c2218947ff84930c5a18a4266899b157210ac7dc8fcd0cbe18141c7926d25ee3c1232fc6250c523ad48358401067e026c4f08ea088cf49d422784e908cd047e172811e8ca7045c07f464fa3ee483423c464186fa19c2090c111021e447409045ed8bda18ce1c490408bcf13546d745db9ffe181483583648b5747b47e54117822e26aa2cbc99b1e5a201a2bed39301491536186934087ef11f4811847907124e1a052c0a507ed0b1e12782c6838315b441e8b910ab10296052854c822f35dc86b40a5814a134425a807f022e195c2be82e903821e142b3855f135907066bb858d038227522bec9cf13ae27ac3f189bc89b330dc26c830d1881156e0af8ce28aaf0c34365454da72a02922a3c0691d411516a5b9211034513666658c2f02be351a227c13f251d0fde97080a486cf2b0c1f58aea864b0bac1f48cdb0c5a36d426a8db085d737343168dae822f02945d7811680c7018c6ce426d889e4e2208bc11700aa0ffc17284af05d609b417a8e7b0b1a1534192426d80aa045c1758367096a12bc1ff80a5060a09b455e8b2b0b1a2b942b085751d723734329864502fe1e02136c055022e0bac1b384af07fe0c942a68dcd02ea2f74052861304da0a9c72e93c5028a4a3c68d4367895e0ffc1b38b1f0b1a2b9425c8eb686cf51b42a2832595da2bec1b38aa285d70154257811707fe0b9405290c30f061e347c686650a8e0bd473d8db31ea216349ca84b502ea05fc0bd84d9064a35646448d2109120fbc1fb82eb257d151e02a90c30f1a199408b80a5060a151c2c684db096a42ba2a3c0a500aa430c3c686650f063e342e2811705ca4e5425a84db064a0fbc1fa8a9b1406103412485eb11250c962ab8a1f28762b0a136ca0d14620c9450c4117814a02a618385da814b02a402a80a5022e27444f782e913de26c435989d8822f0294054805504da2cb432c84af022e2afa136c0a900aa029413684b70cb22d042578117158909b605482e50ab612bc32c8e851efa377c26981751e8e1ffc13685468ab702a417282f50ab502960548055014a3d7c2be859705d20cec4d490f10f063b34a2f89868b2f26bc4eb90591eda1e6ca2f898e8afb02940548f5f139e2724174866928be))) (q (q (ReplayFast.packedGroup 6 0x166625f84c110a515f620e81028ab72e5455c83508aaf2dfc5b1815f16dd15562c382348a7f006402c810a8a0712cc0bf8bc489fb1a643d44475a2222ee2217c42f2529117e62c845f1ad103b62db80ed27b511ce41e821b17223d140e440a3814636721b0cdb706c23302238c55f0f090f461e884ea88d30a746c1402580420094a1e809a88cf01a40369242889f014404a44419d562de208fc121186d029608f8eb501490b3623e818708f20134799880482db05b416840a5814a019c08f82cd19ee513c3ef8123242910dea528f2c87c30564338899a859b047c75a80a5099a047c0338437059a15b41f085cd21ea019401a85ff0402485405684ab081e266c1c79018886f019c8d343e1928e050490a87de823f047c03383e1014910562e690f507ef00d430143e18b9a409c30180350c690bd60c987ce823f047c05282f502463cac1f042f5823e10dc17a8067014a478c81542f5823e019c1fb82f5086e478c0ba931d07f316c430143f7814a133408f8067089a10dc067927502ea05fc0c081a3240a0fdc09f8ce51a46323473f8d5b0ee602e4a0443e180ce10520d7d4bd1dad047e03380a5088210dc08f803505ea06bc301816f02f2113a08fc437014a11040628067204e047c25683e12056180c0b781790b620b3a1f0d1650761047e08f843700ce029481383f91c9e0f84712444f8b620b52220c067014a409c256843703023a9221bc067014a105681394b287c305cc1f043f980ce493425681ba87ef0b4408f43e1861a39c21b7d2f3067900462f2801086c305846a0433d9b6e30a40b28cc0864f103c1c28476837733fc6b781611d0906860d08e3c8113480404441af806a40aa0d0ce37190238c46d48d4e825311c431940cb81964ce2090c12102c605946544121980e058460840fd9816058c68140c5a3ee513c09040018002354a060ce4d1aa6058c61e404f874a013a051cc1902c634d204cc40f08f5025e6d885e71b69019e2be809900ce025c05186590be618442a4844e8147025c033813f0212038c052924d081e02642be8b770cb217342498ed2812f02642be86590b9a524c03384b30afa026406280a5099a05d40bf817b0302196475a803521c6025c93a80e9025208341038c05265a13ac425844d0d962ffc68d80c1017227cc0d082af054e03f46568cf9194a0df406e87ea812f15f432c809900ce031405284cd02ea05fc0bd818105ae18ac75a85cd006a1814871809724ea13ac308920f0966212c22680890c4a08c4231808d0e263f9c90885bf1e1e1414203832f01463a4c69387f9192233a47138e8d0eee02dc64140a393e6028c1938469034310dc17e8746818b02642be80c50f79045e26a8640818b019c75a80a5006a15f432c85cd0c0a18ac93a920f096602644258117018a11f423c8361082e14b43218f952132309c5cf40c5a4ea483c2598b77024a048c0bb8bd503461c4c5ec8ca1019e11cc8fa82f10189045e0338eb5014a00d42be86590b9a1814315927516ee0b5c04c884b09d606bc1fb847d08f2139c1af876525fe101c2de81bb263a068417b817d046a08ec1068d1b17fe3f4499681170d523d441dd8653054e3c2450941a183424a8c68d81110d9506ee976836e835f49d490784b3024605bc0bc81a30e264cb406785572681061e2d78478830b05cc6288ed6830702e40a5c3bb22590336622855b1ab1028e07e87211fed00066828c6d1a9600046a240898c4a087a033c099014a019c04480a302962e948bc80cd23ee060c23e86910331060e06691f7099a3c340c1414b806a47dc1fc814b018e1a44980818398de042420b847a829747dc0cc84cd18de2ddc94740a3811202640528215006a019c04c808910ea033410a857d16ee196431580a30b0e4fd42aa9338814719642e680cd22ea466c29f4089813215f43de857d0cb2019c3bf808927ea0ffa033c067013215f43de4067814a15f403386590c22189c01a820d014610042f6809918ae47dc207847b1f62418c0a0944f099a110479685cf07c103063538466814702942be80350cb2189c3088099014617b4207884518ae030476940a380ce15f432c80a5006a18ac30880a303fa02b40a5818d08f21dfc2dc808919e1052e0528067014607f4056857d013219643138dcd1b7a043c266865905e204467a882fb0d51043ea37836e815b048c15c40a3814a15f403380350cb218ac31386110c0a028c0c681850592052c23c847d0b720e243c040a3814a019c01a820d013237346de80a3099a061c0c580991b4a029442580ad014a1134686829b197a10543a383ef1f0502b6052844d09fa36946ea8d0d0d820a6c0dd40a3813215f432c8627014a00d46de884b1b9a05343088cdb01464f3c0c183df194211cc8fa85831859028e2ed8cbd01fa1b52033c099014a019c0518b8f23ee2e948f48f1324923c54207944f0ba24064266810f0881028e05280350146026405280ad081e1744220832f008604448328b771e51044605685d1013202942078441014647dc23d944f099a043e1c7860481832f8461640ad814615f45bb86590b9a17b2051c0a5006a019c04c80a5109636546e68875089a375405185f91bba07ac2c7859919b6062c0c387f1197a319c6858d0d0c8e140a051c8750146336c0c683cc814721d419e81890799019e2be80990146) (ReplayFast.packedGroup 6 0x34461a805f1c7a0eec8a4912d1c8638c42558683083210c43468e3f0266452a225c16f1a9e037c09c8e43230645ec21d8e3f02f638c40bb8e4506f232040d186b1019238f461a83bb074a1354225466996c202820dbc1ed036d0f661ec9085190239cc1d9912c81df03bc9af406f80de487221ac0d9086a099ca1f408381c2020c9a2815c829739cc0a546558ee231aa2d4c0b518ed14ee0a78f091112168c2d48f6d2612150c29d93e88bb753248f9860483533bfc0d492ba872b0e5403982012861160e6968e5f053a3862065c2110195157631a8fbe88eb11d43b94513809240ca19dc4cf00a90b0616080a512850b062898a6109c2250c581855d16262c44555886d06760b0485a8b0115ae1e0c76687fd0bb62c322aec51314c22c4412885d315560c0c9d18585267e19544a1814d0b0612d42038b03235242d2289c47116262874587931f0f2a3b7c4a18873160511c69c98054888b29842058a7482cf133428984b50cd21b540b38af3088a25aa0b3c2fb27da059c4b393ed05f6059c17d94570f321cf43868471126a4fb47ab855d077e50641a3851d210e489236ac4b5099a144c3348b3516620beca2b87950cc61b5459b82dd0b82520a36ac4cd166a1f9c574895d05e60b6c56083ff023e0fb46d74669a7da19a459a82fb28ae1e643ca86630daa1f9e052895c8dab1cf44ae8b3505f60b6c36a82f3166e1b762af91908dab078459985e1145a093c89d919e8cd34fb417d866902cf3e2c3ca8f651dbe053c16d81668cd31b544b593ed126a0e7417d94570cd21e6236ac96b12da155c491466992463d5c7fd458d8bca23e2289c4cf096a133451c8af716720e7459c82bb12de330c28944d985ba403c467873b0a6a3cec7d244d185c619a2238c39b073a2a72220c6fd014910ae226805486cf2ad448f8367157e4b8405293a9060e4e5432b842b096a2af455d858d08e10d9e48f80a506ce0afc524436786ce2ad214ac4bb052910ae16d934514910d9e50385e5123e2acc25d814f0dba21ca185c5d1081e16fa119c36707ea0fbc54d4121862a1ba43738edf1d9a44c208fc0a5030205d4863817f023e0484185823327a50bae86e84ae846712cc26880a48243190c1198fc31e5604fc146820908560c240904233a41e08cc0648441046108ce10d81bf1051047e08f80a5030205d4907817f09b20bac119920108c642740eb42eb8c86431c7e18f2b027e0a341048c4102220baa26cc0a5030212cc0bf93d309a33f0c795813f0b0e0a3478f85b717a61b52223c279085a1dfa08fc0a5030205d40bf84d1023d0ce62de842d1e3d0c2e16d8f50823f184c259920f24ea174c08f830b0192459404d87131f82008c042813f233a3c7c4f3833f0b7a191422384ab03750c2e08f86130c8612cc8638b910436022c0df830b173a1f9c61d83391ea20b6c26c47e78c260a1a185c6130ba612ac3209341280e0c2c066411f8c2649d42e991e31f863cac09f8585051a3c7c0e382090daa16f408f9291088e12aca0383090199001605c83b700091f9648c82f912051d3e089874e8fc72f1c35347cfa54608ac110436f84ea3bda1b0c36f06c103b61cc8703235d010e02180ec885f010c21747cb80864012065c043019503ae02180ea8f7b010c8314501808614023a6c0430e991e4e0218d88851f010c1474781808638523bfc04323cd160e02185828eef010c99c47758086326210bc043042d1d96021935a8e8f010c5af4229808608a2390c04327b51c460218cdc8a57010c295410d808604322f8c0430be11bc6021880c87ab010c1ea46d580864fe2214c04308511aee02188308d6b010c52d46a78086227a348c04322a903be02180ee850f010c143467180864b32329c0432519191e02191f48bbf010c2ef46418086462a213c043084d18d60218f288ab3010c2ac45bf808616fa319c55f283118ae12882d48c4f157c2b3892887fb1c441fe45f385fa24022f6c59b27e1179e86481c70bf20a320b6d1ed02d916ee79f8b3c8b732a4c7b48a5c8a0f010c0a090770a0d16ce17d88ee834b010c0d2428980860a222d7cf5526b1069610881a48b5b3d2c7b885e511f913162b9857b1275129e26284a6864f0e4419345a585ba1692273c12d09cd139624a84e48a17178c285455b8b02359a0e9c58103a5155e7a78a630ec5153e30687748a9312e47bb4545848a411a29bc537278114e62e88fe08a6f14e429b44e98b8e3742119c2332651139e0ef8c7889cb061c79940678b8e370a021c067008613945c2404389d2010c2a4925a8087010c033c54f09d1010e27485ad0086034456f84e90086483c45f4043808616b403386051f8613a2033c04309d249d435d404389ca40d45be80670b66315c02144e589d21394273854480872ec402184e5129225c419a892880cf13a4033854fa3c6153c80e8069018648f411a43518cd61bc440f406780ce13a4358855700ce16e42d986b518ae04dc23c807f06a22f945f584d517b9155e274817f03022f02281c283014913a635a8b9480cf153c2ad806709d22e140b98171299608e2274c0670a06156c55c85b909ce13a47e0806b01860344650836508ee05bc03f8b75095616345ee406780ce2ae425585568a07156c0ba855b00ce16e42dd85b30b5a05ec28140678ab616ec2d693c50c06019c14982131e3d)) (q (ReplayFast.packedGroup 6 0x19cc7f243d78026166403f412182421bac35e42c7802620ec45482c711210ed600987fb103a14ec404438f8ae63c621b7ca3b0c7506ae2b281aa86db22541f788a285730d2c464410990723aa2009c05900ae068c1b687d3002637e43e887a706de0db43e9805900ae016c02e86570fb615cc15c87a1021208ec90982d906021eb2084c7c502120db43e9856d0026012c023805d044208d490e85871992364a1c6c56d0c220dee10e81a504450ae6009810906da1f4c02c801909ee042c42287b10f861fdc3e041098f4e0db43e98059009a012c02d82b90e5e43743ed85f90fa21f148648519263e1f1c3e687990a3e1cf48d187b080270dec3d682d706de0bdc1b687d300b2015c0258019008e012402d805d0f4e093c17987a102120ae41538c97071e1f6c1c685e50f2e1e543698edf21de169c15e90fd0a7a150c102814d033212d43e880130476500c3db83b51e163fac3e643b58f8244fc4228aef0f710e3e183836e871b1e9c3ed931f0fa10dee1b682f10fa50dbe1b78019002e12cc0ae93ea86df016402b81a306da1f4c99193eb029a1f0c1b78f6f0fb50dbe25a836f0f6e15ec9838f6d0f3618ec2f287a686df012c3ff436d86de1eb43e187d10abe0db43ed804b0ffe3da43db436f8f4e1f441b687db263e1e5433191610f461e6439e855f00ae005c45e87c70ad643240e3851d01364e2c3f6436d80b2015c0d192e1069b012c02385851a12016402b80470092016c02e8ef327550c765f8870f0fc109c625c8f5c825b0be412782dd10e6053c09641f58ba62f442df41e7a65e0c4a0d5c40b073642020d0c4bb0e6e1e643eb849e825b3e9c2ce85d4815b01545d7812d03420b0420785d712de1844249830b204e1f7c12382a50a0e266c05684cd126a0e3c2bd847b0e9e23e2056d0270fbe0804308830b0926103c23c8807015a0dbc5c141a192de173420c812d12d625742058f8100a217fc28e81a1099a079c49a41a192ba102c2e68419025a180c2ff81a1040202b40d584ab0bb106ae17980ac834311f41a388f90f8a0bf43569127126a1ff44b4412d8cae25bc09681a112d217840d5893503ea4c340a6895d1dde1e547b2930683eb06ac49a896b0cae25bc0d089690bc2243c17d8f4d0f2a3d940fa82c1278625720fac96b0cae25bc0d089690bc2243c17d8f4d0f321c3402a8167035624d42bb880712463d5c4ae8c7f068e0e6c1df41ab80aa04b43e286110b9a15b4a4993f509560e8418584930e2a06ac1ae41a192d6195c3e280550ffa31fc4ae896f126a16040d083431245079e35688f883431cdc3cc877a825b0bc4487862d05ae457c32b805502ce238c125895d12de0bec062884b0582102c2e5858d0a8104762498094822f159c1384111a30e44b2037c50f07ae45ca007c00f1b35017e13e85be801f003c722817f030208c402f844d0896345c0078e4502ea0604715817f1be601bc01494790ab64f541b58e3708b638fc71a81111c7901be2be800f1c8a06040bf8b7880bf003c72281751a9e05fc640844b1a2e037402f8e3f0f521a64342806f1c7a39cc3c3406f801e39140ba8d4f00be079c71f405f801e39140ba818102fe15f40a3831d00be0344383405f801e39140ba817f063a353c2258d170afa38f402f804d08d64af461a806f1c620e941b3406f88d60f644668683194e334202fc00f1c8a05fc71e8e730896345c0ba8d4f01ba06047158c81176a38dc0d083b506e20474641869919a206f44088e1e801f112c68b857d176a01bc71f8147022e353c06e805f1902011c061800f02fa2f7c0398e3d1c5638dc1c6845d1c624a84379869d037a1dcc1a68e4280bf045c6a7806f1c7e051c2258d170afa04b4226845d1c6e01341c38bdf257a3fc40598055096e12f472181f50866017a096c09d022e01bc71f812d063b0e441c68387034104b62258d17022e353c06e806f1c7e051c2be8bb5063a01cc97780b31c7a0eec89686831c861a5c08c8773025a0d366688e1f0ce2460a18ec1170896345c6a780dd009a015c71b83bd023a1a6437b8fc11c3d047634286f925524974148836d1869045e0378e3f022e334494f8e42822f05c464081171c7a0eec73981731c5601bc71f81470896345c2be812b01b21d9c71b804d070e2f7c95e8c3525521a0c3468697023206f42268e1f1d9e151c20c92c0822f05cc0b8806f1c7e051c2be80d107221c1a037c44b1a2e115c1a68d4f02e2320408b813f19a21dcc21f86991c7a1a1435c806f1869045e93a84b3069a353c2258d1708ae04bc020857d063a04740d18713246a1ac40598c35083238f40168116869b112c68b845703b638f40f3c44b1a2e03743d486950d1603440a6848124ea1ac41a68cd122b6401ca2241db88ae135433e411d80a605cc2258d1708ae04bc18e81db06f6047434e87170d6245bc24841db863a48d425a844b0e8237a40f381db1c8e382c02588331c7a1354a278054863b05cc0b88c810896345c2be8cd101b210fc71e80d1063a1c1e82982308def112c68b812d037a0464715845d030239121dace370e0e0ed40bf8e448afb483c6cd436d9c7a48b4718434da43a017a18eccd106da0e441c583851c7e38c4a228e3702660c741de8453069a1bdc34581010afa1b5612e80a4889705dc64081390346112c668816f1a9e05ec72280b30192) (ReplayFast.packedGroup 6 0x1d5c381871b21b20ebc97181cd036a01e41bf80bd1fc5003600680f7814a24b2006c15500c2172426f860d0736106c20586a5066a22b41ed8f0317121d443ac8f8d0e3e4cf44598ff700f203dc1f6845308aa0c7c33a824b049a1f6400643ed883601841f6815486a70d4c27143ed88160f6c5c485c907361afc1fa837d1e061d6438f81cd07da124439386ef0995055620d8ad3081601842e484df0c1a0e6c19a88ad07b63c0c5c486bf0ea21d641be84d51f1a1c7c99e88b3039a3fdc03c80f708961cb4350849108aa530c0aa444b817a19ec04841cd88160cd44598133083d01864e38061136213b44f181ab089627b2030c9b1138e277c03089bf09da278c19a839b0906274424784d5039a147487389e90a3e27b2247c9df138e26c47fc89ec88d3104c12c85be88971c8c4ef441b814a25321f8cd0102ca31821f5c0a512c10f9e26d94ab0e890f661f5877913ca135a1ebc4e520450ed64868907201e2422055c58701550b96172866c872b171c827841e871b006c9fa436d8b46127a1aec57309760fd4890434d8e7a1c0c2b083ad0b2a023411d8220815f02bc39443158402106a177cda31b4213546d342e196ce40ba15fd49f168212dc59641f583ea0afc55782c785e215b415ec4ab109907d650281f50f2a3b7c52381a710e624720facaad057a07d455842bf940a2ab415e8ab1263e1e54331855f216a247215ec2bd175e2aba15ecaad0c2e4e4c55380a9152e0b041ff83ef060e069c254840d0a923a4a15cc0a50eb907d698f8a04834f069c16b81f5069a2c2415e82b913810af60fa834d16122c1c15f8a5f05c2286a0fac941014a0bcc0d3c1f5034e3524583429f8a7a3b6a0d3c2bf14be0b0416e8617058e2c2432c81a683eb0afc52f81f5053e0b6416e83f1160d0a7e1a68b0903ea069e14f87831bf2069a0fac34d057e297c32c862905de0d3458482c1160a15cc15f8a5f03ea08ec11082bd011a0a7c37f8a1b0f2214d42a183ad15510a7e15f829e83eb0afc52f82fb062a07d4373434d85822ebc58382bf14be0b7416342ef85b6250215fc941057e0292175c24b05f60b64a47888c858f2c142af82bd27522b543c284bd27262bfa15ec3f515510ae658384ad12820ae452f934705da4d140b98fae8573069c0fa8782853f297c0fac8811435069e5838bbf160905b60b687de832f093c15e418587ea0e9c2578a6c82db103c2e890270a0e212a008c01103e905ae008839482bb00443f1413b802205b2090c0110275042e00888328213004429340fd80220612074c01107cd028e00880e880e700440d3405d80221ff202dc01110dd01660088bd080af0044389404d80224b12025c01117990126008835c808f00445e3403d80222e9a015c01117450076008876c803700445cf401980222e7200bc0110055004e039801180ae004432b8011007a415a008c0110026011c02694af007a0f7c44883d70022011c02694af007a0f7c42984b30ce5004e023804d295e00f41ef804910d2011c02694af007a0f7c00e801b002e0064430801300220f5c02580110145012e023804d295e00f41ef804b0bee14642598d8710bd004e023804d295e00f41ef8011002601fc1eb883f1d75012601e94af009a011c37d805911a6004c008807f00ba012202ccf590f2a3d9402c943b114501662648049807a0044a578013009a012c024807f07de016c75485fb0bee0d2c2c185191025015e009801100fe015c02c8047009a52bc01e83df002203f442983ef096631ca07ec047009a52bc01e83df01fa12dc25e885681fb004404a80a3808e0134a57803d07be12cc1ec405b807a52bc026804700920fbc084865480b3004c052805d008e0134a57803d07be016c02c880080bb011c02694af007a0f7c00883d7112212f4434405b80ae011c02694af007a0f7c008801300b2214c43488670bd600543f785c105c6216c5fa882280b300f4a57804d008e196437d4057808e0134a57803d07be004444588630df6015c25e8659008e0134a57803d07be218c02486550022012ca5382b9102e385c14f83071925015e0088054807b12cc01e8013014a0bac6ef803d8026029401e8251069a196417781ae807b0d3400980a5002201fc25a94af00b2015c026804b007a006400e80470092016c02e84b30cb241448af82f31de6065c17b838d038e0cfc296836d047608240ae905b076a1b3c09080fd02163b7414287f30832308461c80a302d6305c87b845b08d1048625a8011058e12d4090436d8022012c023855509a50d3602c805703460d32008c013008e01242598845002202941b685130f5e112c2fd8f8129650db60098c8f0149057600986db10ea2d5479a40118ad6211425994af0026013400c8017008e01242da815d032e066417b84b506da004445788d3114614ec41a436d8026216443488230a76215a008c2f70032005c009815d0a7e52bc008848f029e0db43278dcd16aa374a247c83b105e20b43fd86af104d0046008883b105e20b44bb88268023006400b801302ba14fca578011115220241b6848f1d6500462bb82c1116e004440545778032005c009815d0a7e52bc1da83ef0a76093c247886b10f115ae2598019002e011c024815d099e066215cc88b0572218a235c6bb1e3d112e42294990a7e16f478f43d9809a01246e58d0f1bae)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c0aa406181ea02442ba8b6502a20184240849301da06144a884c91eb252a43cc840912d10616260836f0b3640e2076c56112de256c25e83d90366203c4bd8347090901860a880f501ee02445b2806118fe25bc1cc856103660d1c0d0895b081e026407686a7030a1e2ca12861e830b103c2e885610e060612076c56111da47dc8b081ab01da1e2a0d9c3990aea0efc18e87090a3a1c04331887110060cbc7dd897483430d1c1a5897b03421e2c401908d12e906862e885750ac21cf42c8851d0d8901860a8841901220e642ba8b6500c213247ac94a90f321c3439e83bf0c660d1c28e81a1210e25a20d0c5610992178c1c78f590f321cf431981eb073215d438683c1016e0efc1a480450e060eac3ca866306de200c438848906a1018604881a112a213047738060834305442e8840f012203dc07a8f6b0732158463f895d030a1b7c3818ecd0f1617b43b1415181ee03d4048839916ca260403d84c102a206844b141ab895e110a0aad3f31f7503d69ca8b65012212d419d815101e9054e2b085af20dd05461cc85750ac2054207bc61701220e642ba8b650ac201ec07b848102a6135c0a8874882a72ebc63f40f7975e31fc30b807b175e02441cc857516ca158407b808f0f320546381870d05c20eb207bc61700f603dc38180f481ef185c03d85cd0c22158496e832f01ee25d419a894d12ca054428e851f12f6160430283430e6e41644ad902110320c2a0a8c5611fda50aa07bc3990c2e01ec2ba8ffb01eb1d2426d409181ea24f40488baf127d024607a893d16ca15842b9808f0f321e5c2b6873d0da6164428e80911272160453b851711e60e5c0e5949d11ba0bcc1a6409196ca15842b980f5127a023c3cc873d0b2214742ca823b0e0615b42e690ff126e13fc19780f705e2241c17d80f5127a2d9404787990e06158439e85730b2a08ec2c8851d0b9a15b487f893709fe0cbc07b82f1120e0b5c86488dd0a4208fc11e879d0cce1e5476f87b50f663b6c2a1820510ca024433c866f05620c4a07bc56d0752088207ac617095e03d41ff8d2b272603da07cc2790c0903de07a861716ca0ffc49a84af12623adc25b893281eb12d45b2893307ce24d2056d1610f06198c76680ae811f15cc98f808f11de0bec7a58d790b5a02b402e88f2815b4c7c04788ef05f603da047d31f015e3d9404780ad11e5023e98f80af0cc615cc04785ad05ee4d145bd88d709ba45842f9408fa63e017404740afa63e03d404780af0ed21c2407c85e111fa15cc180805d11ee23cc1ce84c7077e0f041a3809d210e118c28e857881f315cc7a5863b05ee2dec47b84c711e63d1c26e823b1ca2165207bd1b911ed02be05780f5a63e15cc2d98f8b11ee12ec47c40afa63e15cc0578c1b11ea0fa498f80af0eb603d477788f300ba02c43ff88fd1e0216d207ad31f0bc223f402e88f307de23e2057d31f11ed02b63bd88f6811f23d49ef88f680f702b44b6400d801a25d2018c957015e00c4485895905ba023c03d88f4815f00c45d7895a806300c44ab408f8abe34a203dc2f912b2256c5678fa50a7a080c03d8f850db901ee4ac855f23220a9404a82a711be174c4a886050a3a0be43c5807b0e7a25542b8836680f71e2c39e875712b2157c04a87bb0f7e3e1415282a705560ab42e788df12a6174c2e086050a3a164c2c8856309ea08fc1bb8fc880cf398409d403180622542030d31f11e900c61b388f505fa0d744a7400d92ca019c0fa803114ce00340308a2104920b1c58c856507360b9c15394810f161e243c787030d9a199c90d83a7162e163c18c40678062019c052891880cf03dc19a839b081601842e4808f0e6e1cd47b687570e361e3486c807b084609a4a4080671301023e07b800d00c24cf40a680a50fb21f540aa89810956438a033c2f10ada4112018c00d00c2019c278808f0e3200c4558892d00f7102c7fb4031811e1c6437f800d00ce13c403081b509de00c412585c90736106c20590fb1fee22cc0e6841f074e02f413483810fb219ac33b9277012201ec982408f8836018400682bb0496019c01884ef036a13c40478f8d1dd64d74057840b0736172426f860d0fb249144c086230f161e24381871b074e43ec0e6841f06fe135405e826d259502be0308067011e3e3499e815302a2092c2e484df0c1a102c33a935d1ca61f647c6933d1dd612d4205839b001a13c403081b309de00c42e484ed12b6217405781ab083e0dfc38e870321f602f493b867912fe1bb432e851f10e20d4a057c51d09021734302896f0956101426a8ea2811f2b3c7c68ab1125a18842a180f480cf019c2a1808f1f1a02bc558892d01eb102c9c740af811e019c2a1853500c2092c2e4841b1f1a137c306840b066a13a445390d90dae2a2c9ae8675072a1d6422a87050e3e0e9c0e680bd015e1b02047c0670406081429a8061049600342e487510d461b2412684f9065643641998331129a21dc0a782df04e609bc07c80f503da196c047866080cf019c205841a80cf018412585c909be183418f80670ce90c7e0308751049a43644a694011f5a1882126c6c904962ac449682df28e9019e0308acf0c4224b40308acf0c42003426f860d073615943b0894d066a13a486c86d71516019c3ac838108aa1c141d380bd0b120ee41fe4155866a15941cd85c905ce186c08b878b0f12) (ReplayFast.packedGroup 6 0x7c67280d90256020c0138e810016348c03c845b1cf2113401b804f1cfe1354744837d003e3394095802f00822ef43478f9d00fa393c21a81df03d207b46fd8e131c4a3a2c288806f04163b242ac407d8016348c020801f19ca00bc09580271d02013c73f837d0d1e3e7403c845b1cf211346db8fc3001e07ac0ee80de80f3009c740800b1a46007c67280d900f21a2434987a880f3002c691801f19ca04ac06c8082809f0ffc03e800b004e3a0469180931cf2116c1d9801f19ca013c6db80d10256010406380791cea47fc14840c7805e43da049c3b300a632340138e810016348c00f8ce501b20e141e581d10f521a6434292a9243a3122027c037004e3a0400f8ce50016348c243848b009e3d22029c0271d0200dc0298e8909aa39fc0638db700160744691801f19ca0364095802f00821ea434a86990d16024c7ce80791cea4ee48c086d5020101e61c580788127009c740800b1a46007c67280d90256122c027810080f307640c281450025014e0bf8db6806f10ac03d80271d02002c691801f19ca0364095804f00a600dc0ec807d091a1ca4345810304ba4b246db403780f6013c0138e810016348c00f8ce5025600bc01b405380f6013c0138e810016348c00f8ce5025600bc02092cb1c9e009c740800b1a46007c672812b030a39d49dc848d0e4e1ca4349868b17560aa48c0404f804e3a040058d23003e339406c812b00a60df41bc838106e6054c73f8e751d1639e41b0810b1c9e013c08d869b0db249b480882b2809f002c6918bbd053a044470940278016348c03c8e890126356c03e80271cfe007c67280d9025636dc06b80a502023d244a286890d1e117433f86931cf20e1c0278e4f037a0a747388e1302fa03dc0a58c8c81af002c69180791d1201f40138e7f003e339412e8bb908ea1a24347844d08ba1a4c73c9285070e013c72788ab053a035a049c0791d1201f40138e7f003e33940058d231b6e05c40b98c8d1ce202e43b38e79070e03b4052825d17721a2434786930622024a076c01f19ca002c69180271cfe01f403c8e891b6e05c464680b90ece39e41c381731ce203640958101128a1a3c14d8093809e393a03ccdb700f201f40058d23003e339406c812b02fe32340ba8d5b0f0e1a0c346808382021b5408140799b6e009c73f80b902fe3232027c00b1a46007c672812b005e010400e85fd001e3a2c05f837f199d00161b88004804f4bbc6db401f9b6e01e46db804f1ab6020c05980c3191a50240278d5b010602cc6db80c3191a009c740800b1a4603743d487871b6e020c0648c49003e013c6ad80b3019e003c0618c8d005a009c740837d01da0ecc1db8e79210a39d41d2806b06c60c6c60086830d021bd433b83370126120c03f40ed8016348c06e912d0d061a5c981914103d6077473c80df9d16035e7888e12810749ac6db404f9d0a03846db801f23063a040ba805509aa3a2200fcdb701ae007c01392350106312420c800b1a463a040978e75089a05d40b88e89191a01e405a84d50776013a041d44102e6020a06bcd5b01ae01f620c807c81af007c73a800b1a4603740138e8106f204bc22692fa804f0fcc01340798d6239fa013cbbd0d69007e742843b1b6e2ef48bd8027003e0394008924c8017002c6db402b8b9a12b2005c1a11d1200ac73f800b077605dc646400b977a035c0b78d5b01be002c740802b1cfe0df40d08e8909aa01e42268177191a02e489686830dda1cac742917b087a47ac21d84191cea123495681351cf2393c13c864681af002c740802b1cfe06847448ce50266035c0bb8c8d01720eec0b780a51ab63a1412e80db225a1a0c34690dd0962040a06bc00b1d0200ac73f81a11d12027e26a807a805700ac03ec4ab1d0900ae35881a100f210640b78d5b00163a0467283270266036c03e810100f61a340b78d5b03423a2490e8177189200ac646407da43a3832022d007277100ae03e86830d3e4aa425c8156801701e409280d707222f540b78d5b00f211bc226813903423a240bb8179191a39c40da800b19ca460c742400b991a01f406883911cf203cc015800f016e027c005868306ea1a34745810b02d607ec72780a5220237ea015ce7903fa016c6388bfd005647bc7278e8b1c26404414c898a801700bc646807d03b2011405080ed0d06002c33781311c9e08040f98e8b0d86384a06bc16f1ab601e42378e79089a06847448e7f06e205dc64680b91b5203b473a831b1d0a10c49a740798272049c0b78d5b0356312403c80df19ca383406b81a11d1205dc0bc8e61191a02d40d941b583423a241d983bd22a239e20d9c07b006212f425b86688357032409c81a2834305ec6db41859c9e07946fd8e4f177a077c0f481ed1c2638941148e8a82ab0a1483c415386e60de473c83211ce904ee0ac818d0275054615c8de2805707dc015411186424b9c27d8511206e156207bc1f1005503b61de8110812309f43de407b88e223e44b5896f0ae60244487807b0bca1e7a048c96b00f603b44b780f7268a024207bc0ed12de25ac03d809101da25bc4b5857311f2179417b8f4b0f2a198c03d8bf5227903b619d8f90812302b4471406181ea0184076808f02a203dc04887951eca198c83793c312c5054603080f70122252c7b5894081db03dc5b280910ac226044a692ab20de054c4ba878b0a3a)) (q (ReplayFast.packedGroup 6 0x50e9fd908703aa2f5a09cc2f309ed02f630e861f0b3a167c29a85d5058502e605e80b9027231dc05b8d97017a2e6c065858707fd04e605e8081156d02f69ca8c250b5202f46e7884f07fe0f249fa40b99fba02e410682110412020438a40b99b9e02e463b405f8ba6017a09bc5d304ea16fa04bc309012d046e04b864f0236058469d84d51a7d04d62fd846a80e7038403941338c7a01ea098c92100c22582095cc8718ca099c63d412793ee27e425d8a00823732fc26a8cba82332dc402a411181921dda081c7e505fa16ca07bc4cd100d03ce216850681db12e44fd40df814a00aa03bc30100ed031e0b9807780ee4f64168404d83f6013203bc0ed018e3e4403b81430292125c45282b880ef031c7c880770cb203cc07691c50436185406f8ced251617d40aa87c905a616fc1d881bf02b6011c3ae40df8cb2003c06f800a81db01dc2578f9100ee196476040c781ee471410d928b1dae031c8e2821b01ee4a2c16980ed1f2201dc32c8b710e820cf403d40f7820603dc7c880770cb23792081c21b23da4d1476b847303f64df207bcf9100ee19641fc80c681db3e4403b80ed01ee196430340f78436471407b928b018e3b5a07bcf911abe03ce03b84ae81db3e4403b80ed095e357a076c39325d5037e1878e6681b33c4c83280e3059d035e6dd94951b7d03360668aeb096e2b8a066c4bd09722c72063c17305a503062f288f681774ea448c40b385fe093c2f28d72805b178c20690930f06187c297853320e500ae01688e10056237c206807b014223b425d88db1fe63d943ca80b280571334015944f095602ea015c02b00ba239a015c0a111da235c2f28125022601ec47084bb01763e7c3cc87970ebe1b4c063834708de1dbc060851d11b2093c17f82a3054a181429c802a818f02ec40384aa818314340e587fe817701ec47480a111da030446c873911d602ec47040c191d2028447688e100f60bec1ae88da817712ec2ab88da816b023c7a191908167517c46b40a1a5c2195c054802d805a23a2049c92b00c225f2048c085003212aa043c5b10c01020e16e947c80fb16c4048407983de06a203bc615038101be214850080b7185423440598f020cb2029c5b111c9013e1928b70808b0ba4043403f80d21512009c4990936004a01bc137204e47c2017c3f90b62016c300402d80c2236a00fc5b1176500461318df48007016400885df051e011a000d2a3000200bc69e40018002007c5d28b9700060a0c83280e501c61dfc6ef4003805a0654001402d803e369401b8dd5026a000c0c78d0d01ba376c01f84570232373434c8c23005a2e046e482cb072608ac6ee80bb036d00fe68681db1bb500de000801f172e1e045d2401f82fa000e00f8003000200dc0f98bac806f000c11383cd005f00bc000401f806e000c113801e806f2e940618fc0803f030400f8163068a39b2001c001000600be09f8e1a800702940008ba51b0a0a0c6d28003053236f2001c001014a2e941458d7b050636940f2827d172e000c6868137061647c2001c25d01ba4a0a000c87502ee030c001901d08be05f40bf8ce91fa2000423e805509aa3f0493a8d1b265a0c349a080b12409000643a817701860004001901d08be32940bf8fd102fa33a47e0927503b64cb468d830d079e48149a0400390ea05dc00080c302be407422f8c0d000605f40bf80a51fa2097422b8475083a313c1c18fc103b6007c68d83cf2409000e43a80c3203a117c089817f1fa211f402a84d503461b1c68d400190ea305465681771a0a03cc0468875018600040af817d014a4a14365825d0d361b640298145265a0c342738d4b044e3512000c0f3011a21d40af80010186000c365802f1a0a0a6c7e0932c805f03cc046800102ee21d2001c17d10e90006079808d10ea057c5ff800302f2341401792a90002117c9778849006d00060af80f3011a21d400181791a0a00fc0af80f3011a21d4000800302f234140a28165019a1cfc6a18bff016a1dcc34c90011ada17e470e403f81e6023443a800302be0112017c12b02be000c079808d10ea00045ff80b5007e1a0c34b8773005e117c022c457006f06046b5402f81e6023443a8165019a057c01792ef1a363f0406793410bfa00dc9c28d6c800303cc046887500062ffc0af932d000205e4682804f0d06011480e845e809f03cc04686b917fd01160af829d1a8a02d401f808d01e600bc34b927f0ee620ac0228d6c80030234079887501a2346c0678069265a04c40018bff00ee02d401f815f005e06047e880a502f22124682800101421d9c5db868306822f0c2888d6c800703cc0468bff10ea057c3658003265a0a6c6828139009e014e079808d034621d2001c08d01e60594066887502be3f040468875016a033c0688547268209741408d4303c6000c1208c5d0bf235ba027c0cf0a9901161a0844d1e2100de43a81e903c64cb48b58d42803f30c4626830d1879002e6db803701662ef40278c8d017202d405b8e7f1892389400586f124ea0f42005c037009e323405b8e25016a312405c8e7f0166009c0058d23003e33940e882091f8601148088474809f4a8c013800b1a46007c672817f03a205c46ad8e0d1d0a3d2420c84aa806f00dc0138e8100de120c0278e7f09aa3a246db8053191a002c691801f19ca03640ba87a92812356a037c00b1a46) (ReplayFast.packedGroup 6 0x120401182d705e200c4014804707ea01242f18eae8093000c5d7875d00f61cc44b24047800600c403d8baf008d00a60038929005206c4001800700460bc40188baf010a01242ce840d12ca243417582a711ed0126003800300460bc401880850052084c103800d175e1d7403d8481009201dc0e28013125a248448282fb11121c9406a846107fe044c9fa83c7119501260018031010a2ebc03d807100f62ebc48689190a9e23ba014c003000e008c178803100220b5c2fb8baf00f615b48a780290092018c03b808500e22412042cbaf0bc6394a03bcbaf02c225d2038c24b0c1e20843cb936f1259018e003802305e200a40018031081a2482024c00300622ebc4bf8961122a25c42f18103081a3152014c003000e008c178803105ae01ec5d78029008f25fc4b08cf5122900a600684990022126c051856d043e487412e85fb004618b42e686110e8e001c03d83f51939008e5d7800700061d7400885fb0bee003424d84990ada2134218825d175e000c2b680a319ae08742698e2f2805003600880070ada008c15e8003047617ec30886b5027200ac2fb8baf0eba01ec2b682d705e2081c018914f02c600342f187630ae6484c3cc873d283623c2011c007002217ec30886b5027200ac0018ecf0bee2ebc3ae802319ae0b5c178803102c648bc6f04023975e000c26980110c2201c476785f70ada4fd42c3940307a61ddc28a939103ad004686e91dd00ca12ac008800721ba4774032920d0832008c86e802b02be37e40318cc1054e099c4a28d7f1a22081c17a4023a1ba47740328431084a126c5d780030022134c2e686110bfa16fc7dd928b0a8e419c7e6809b196a4fd2008c00700062ebc41b4007975e1734001856d0c22001c052915f05e6504409a9347095616f412a84330802400c3278055071a06a2003d0dd0149000e0238029175e008c00180a5000e16c42b686111dfa004445c804900ee06040ca8085082a4df431692ff02523c2c10680ab98462d9c63a4085804600a4008800700063bf47e6906b06ca0e8c53b407780922ebc0118003014a040c03b8eb51b7a18b46e04077809200a40238baf002222e40118003014a040c0038efd0b6215b4308841526fa18b497f81290a1e49a46de40498052011c5d780111172008c00180071f9a16c42b6861100924df409485cf0a52456438a4049800e16c487480110046000c77e8fcd005241ac2fc8365028640ec53b40118022001c2de85b10ada11ec01a8493009100465d7802300060294081804701be001c2d8856d024a048c8fb819308da05ec94c8011196e48542ff862d1b79004694c8f1d20ce0042023c0230006001c2de856d008e11dc23f8af9006a04f409280a31e39011e023944f0ada001c2d89125006a01262558636808f0d1c00180a5175e00a401180df000e16c42b681252532011c02484370a0901260818c7f00f600342628f8b0f321e543868f651dbe0ed476d81ab0a860efc1f781491291011e00180c500523dd4a528596805313340118003014a01ec00385b127ea3f3401484ab292600d40248f23224a06b41e281230156068c66d40298162161c26680f7289e0d5c0928123014637b2011cf6f0046001c12b8259000602941c68c7e8047001c2d88ee305e200a4011851b008e17ec24a84970602028c54f40478a36001c2d8825705e2000c05285bd06020b440338b6b03160d7c1aa85db0462481402380d9026603fa023c30105e20b441f082c68047001c2d88ee305e2000c06f80c5004601dc79591e302464492014c00704ae09641c64023997e36d413482651afa369c2fd81f90ea64492003d393000e105c3088022800f184418584ab0006037c052856d0c22213416b82f10b9a16fc2038047005225fc0ab892d00c2001c1c6402980f600a448281f505f6230c4784047895615b442682f105ae259448681a704960bec2e580c10a8100a625d8ff30ad23db47b289150f3602ba011c5cd0b7d000e179915f0ba615b43088021013200a40118003008e0c8c2df84ab0e2a09fc4cd402385e6457c2e9856d0c22008c04282230956103c249830b050e1e4c302926d003d02669a3815b02b900a686e865722be0bcc04c807b27ea00a42fd85f9219206cc0b380f88367174c3088a8513f229d452c86ad080e11142df827907fe06ca014d39f005206dc01481c727ea026403d82f322be3c7c1ff84ab1eea124c0b381b39ea206ca0dbc61105e6457c3c98339095500a630882f327ea02642e9856d04c24bc414680ef07fe499c1bd8691033a059c54087a501fd00860148021000503e62e9861109563dd424980f9061502669fa80988367103c00f8f751706047c5b5864e813318448af84ab0616103c179856d21ba0ffc0d98657273e29dc04c82b704f20a1c99a821d06f63cac32781031b7102668af84ab09260ffc17985d3232e1814a5b9211034606d41c480991b8e201a0dacfa30a5a070c97841b3a1ba195c0d4c1a91ea106ae499893f125e23cc7de8936835308cc354829502650686179927501463f0c09f84f6831f09d41fc4185927e25ec1a5895a82d71dfc78f4165a75225fa0b1c97f122a10844a4416185e60bc4052807b12220bec492835d12bd057e16b8df880c7018c6d54157814a00320a9c141205905160a2860282970bec37190fc8293258447f865f1275))) (q (q (ReplayFast.packedGroup 6 0x10e00189728073000c544402980062c52002c45b0009002600184ae800b001400484fc804b062c5ed40119236018449d400d800602a432c8003095e190c6ef400785fa28a2001c0070b9a1844006830101de0034008802905e6151c835800702e60094001856d0096010c10f9067007245dc08c4043801a00a4179800702e6009400880030e7e00e42028118807300a4003800d06023f2c0b9800300aa009400886110c5a17c466d838d18dd00a6021800d804a00440038baf0006184401c82f305e249f415c800d01be02940238de30be217ec5638029104a08c2023c03905e20bcc0068007004a1734087824305e61d4c0084039804a004400385cd000615b430890f50be200e49af82211f8603ac563403980062ebc00385ab002218442b690f50be20e345b68025268a02942a38eb520d6100c0274025800e2ebc00184d327ea0e7c01c82f1027500460038baf0006009400884d3031a4fd41cf8067007100460038025008e16ac02480e7071a000c02a8011254a37bc63780d7012e0bba024c04700222ebc00193cf16da012405283ff009f04cc6e740498022011ca378025000e13843ee8073158d011e01280438c22001c2e68301008608b4077883c8087001c180856d0c2217343b24025800e2ebc001856d0c220bcc17882b901be0294012820d040e00e40218189045a1c84070804680870bc40128039040e083417980a501be2ebc00182b90022010c117819f23ee011e6048b670255010e0038baf0ada184439080e10206206a01cc007175e1734001856d0c22134c2c38764804b001c5d780030ada184401284d307aa06349e94025800e0bc417980df175e000c15c80111be2009417b80a500621f740a685cd0ada18443b285bf0ade16042c3840706d6142c6e58185029624343998906804b0bc417980070c22014a008c01105e60bc40064011800e05d4008800d018e0044006800702e6056426e93a70b7a03f42d58171241e000c8f180250392173c76a937d04724be48b99324801b029400680de804b15b499a80068023001c0b985ab0ada43d40b8920f24ea138441491e31e5604fc2f38f1f00864df42c08fa2800f2ebc001856d000e49d490780550892004405282f3004600948f18f2b027e3c7c146825504a64df4104838d01a6134c5b681a908c900962b6800724ea483c00880a505e6008c308919d04420874295916524ce085c53b8f1f036a4df2011c2b71f86015c1104011800e15b400880df05e60684110920f24ea015c93382b7027100460038449001b2ebc0088965121a0bec00640118046000c018825d175e01540818eb5002224644818e572629008e0018031175e015417b800d002224b448c890320b20b6415381e6802322247b69059120a0b9438588f0801b259448688f705b21c2a003cbaf0006003412e82b90022009417b800709a6008c22480310bc618fc3cb87950da63d949fa8397007224344b088f705b215cca4e9115242500e600180310eaa01ea011c011175e000c00384d3001a009401181650ada25944ad82f700f61124496891920b20e6c1fa87370e760d3479d829e80472ebc1788919125a2ebc00184d312b62594206860d05ee01ec82c839b0e6e1cd439d8f3b1db614f448181650bd600e41fa8ffb12e9001e006825d000e000c5d78150800f112400180110062009417b802300f62ebc006825d0572001c05c8d3f1bae32fc06d84830912121c080868f0cf649dc61280470dd21b9c76f8ecd009243cc48c404980f62ebc001825d05720b64a3e8db5009e25343169030808f02e402382d91b6a0c4c10982671af9011e3d5891524a608f41578316804b008c0088baf001a001c1ee8025033a011c014c07b175e00a408180d68053000c0188baf04ba0ae45c080291b7a3a5c6758e8f0c5a11642288e6f05b209ac12f890d0a6e2462014cbaf020500961ee8011001a00940c88029175e011e0818dc080532ebc00184d304ba15b430893f50b0e4f4c8e183d3048a1ddc055862d269a3bfc03c8525052d00965d780031fb1008e5d78003001a09748fb8fd90ada008c426800d04ba173430884ab089210b41bd8635253216fa011c2f1001a09742e68611004615740324023975e000c011800d04ba47dc008862d1fb22ebc00184d304ba18440ca93f50b0e02ac1cf83a107a606942338025002e155407180e521c2075a011c01100f6001c0118cdb0c5a2dc2011c00d04ba47dc0cc80b107fd00360068011814a001c5d780030ada18448af82f321ba0044011840106f601540df80290236134c0c9838d27ea095404880f0805315b430883ff0b0e1c42011c01105e6000c2b6802323e21f3c0cc402380222ebc00184d305e6457c2b6861106f64fd40df84ab020a006a008cbaf00063f645d780030022134c86e861123e20644200858701964f4a008d0dd05e6001c001819b23e2100402a819d01024b1c08d400d8056457c255934705e601ec0038baf0b9a000c2b686112822003408180eb0022104c1c684d307fe06643e780d6802318448af90dd001a111c2e6800301d60bcc2b69411175e05ac1438255002206641c684d280230bcc2b692a304450036179856d28224d1c0018baf0eba01ec09c8105071a134c1ff81a91b9d001e00380110bf60034011802b22be10cc09c402380062ebc003875d00f6) (ReplayFast.packedGroup 6 0xa2006c01b005200842e18053001a2d0404c82fb0c3a1e0c7668acf281a3dc40418aeb231e017415f400d80520084029805b057e006c15d85c3008a003202dc40b0042014c00d80290b86182404c85a50c3a1e243c18f8d04e22bf402e85e9118d014e9d480290042026486f87831f1a014c0348a2e80a700a49d4801b11a24e549c984b5163a1364571401b8052026400d80290042170c0298a792752187452e94270f05014e00d8053029a00a42e1933f1f224dd402d8247096a187429887890f0616847c68021081609c49d4939313760084205827115de2b8c2f58a168037014c0a680290b86035430e800b0f121e0c7c680671d9a008400d84b5057e4d1c98e85b10b7a018c25d806480d701748c7406381aa00a42e18609168229044f6840b220a00d41fb918f08f217fc1ad85470629006e7668f8d268e02944bf931d04ae2dec30a8f9f231e16040318f4700361dd2031c02100c6517c034c40b04e2285a033c0210052170c53c8a93081609c48eb80bb14ba01745374053805200842e180530c3a1e0c766805b1682018ca4f806589822bac517805d292e231a031ccb31681016e014802127524e4c58e80cd2141014e01481170042170c029861d0f063e3486d84b509763e445694053805200842e1861d0f063e3491190db14de12ec9c98a92804f251c924802705a9008601485c300f601fc23880a5169e008454082e30a11013e2519219073a2b8a024c0990053032c024804f013600a403180d5052a014c052806705fa012e18093471b8205d474f4029a72600a2024c04f0092019425c80ca80934ea406b80628053019c03880690092018c04d830501964ea4032804f09860e74052943b0ba61a9c39b8f8d0e864154014805b06d210440ad80170b0a3e4401283c303aa012a024c0cb00e2013c17e8c63009101a6034806300e2014c17f80e3009e0b1404d4069a75201940298071002a029c02740278b6204341fc4023828e008c01384951d6a007415a80e900ae01a2013c147004e17ec2fe8fa1003a008c7e0916500d3030c04440279d9e068a011c02302fa01a42fd85fd004e00d48b28fc101a2033c9498ecf0302151c5fb8137084e10941fd406980d2008c0be81470bf617d42fe8359250e009c873801d093a2e342a380d1030215fc2a883e30e9a0e842ad801880d3008c0be85fb0bea009c01a81811f8201ac068929307be154482140239f82060406480cf01a20b5c0be883d17220f8c2fe8eb505ae033c064821b04ee20f4034806b0ba605f401182350a9601e414383290f960d8a05fc1f902a902f604c800a81670b8c05940bb813212ec44385a50f2a52b205ac099110e2bc2051c0a50029026605182e705d20b5c37e802a8043008404c40a385d2005201dc14f0e9600c679b80bc802b005406a80312752000a00ad2e1006201ec042801505f6026c051835d018900c603d800d806202ec00a80d50abe002405a892d00c2003401d40bb802a0b745df878d0cca4ea400880ed026100c647f80150176005417c824f05ba4ea449d8961272600c4a1d8bbb0e7614d4a3240bb92fe16944b040b1860e035200ac07b0162005405d40b1802a246448a80f5008d005605889150abe00544838f691219005605880150d7a1784486877d008d005600a89110ae6149448290e7017e00c200ac90d016212ec2e08b53002902fe3fb890c816f0c149a280a4813f0e6c31780fa804318541768020803f007c447404793e2011c04f8a570bca02dc52785c114a6293405f8a4a816f027c52b8047016e26442e28be705fa4a7452940bf8976005205bc1e1016e027c52b85e5008e1af405f90c90a3a294c2af9491222a3a7205fc09f05fa295a05bc905008e0ba404f8a57148a011c0e78a4a813f292c5298047149a157c48290b50f1a199407693a9148901d600480d51bbe2ce493a8b4101aa002456292eb007501660048dde800b00d40028ebc8083010493585ef019e0324704805880830104219926b019210e40678bf300b10106767926a807b033459a825b164900ce1038624800b00cc6ef809f0226039402080cf03fe0b34266817f02ea06049038e9b007a0e247588c9f000a3ae201ec0cf007a04842d882d5014a040a020c09f025e1134007804102163ae426a80bf1d8205fc0ba8c9f1ade502403a4041813e044c8158e6703024032019c09f0226113430385ff108e061c7688ddf02fe05d47e1812f00823b0c7538c9f1ade003c1c08033016e03740f5905c813f377c6998123089a05ec0b7817902ee19447e2809f0c563af47608d6f1d36327c75c84d503060eec34386e509960bf417d8126813f34cc091817b1f8a029475e8ec1013e3ae2073c603021617fa072d3a9099e32541eb40e380a6093c03340c78d4e103c04b409385d20b6c06340038006024a070c0031ca1037e0018d1281b7000c1a740d98006509206bc00328410356001865881a7000c4ff40cb80062d32063c00314e1031600189628183000c48040b980062562058c003122d02be001894a8157000c4bc40a9800624f2051c0031255026e001897c812f000c256409180062d42042c003130102060018a4280ef000c597407380062a52038c0031655019e0018a3e80cb000c57d406380062d72029c0031521013e0018b3e8097000c5ab404980062b42023c00314a9)) (q (ReplayFast.packedGroup 6 0xc00c800a8037002c00d801d8006006200dc07f001602942af82d70c3e1e0c5678f8d029a01d49118a2b26ce0bb45394013801602942af82d70c3e1e34355814d02d2023406a800d02e249d40198089003a00bc149400d8016004c16480030c2a03549a2800d02a6009a009c00b002600662c286130146174c183939503161d9410782368027002c93e80a30ba6004c06a860280274a7c0058035008200846ef400b8032004c00d81411e4a002c30a800301aa357c037828901e617fa005c013003605047928019014609e400f800b0c2616fc144842d1b65007e00d8013014609e40a08f25017e006400f80d50bf2184c8648289085e111c16d8099175200e200fc01b0026028c13c81411e4a00645d085bf01b6377a00dc0190026006c00580d5006e11046d580bd1bca0b6c18480d31b8208946c5401b8006028c2e98013003e18149d4801b240e00640048dcd1b660b6c3d2401f8c26047435a40118006028c2e986130c06004435a401ba72a000c05185d30032133c04a860300362a7a00cd275002604fc90780571e56006405f821a8033004c09f81a301863cac00c83071be50066009813f1e4a035430180410926194c04b8bf28027004c00c80090429006600980a50032000c12880d51bbe0d8404b83e100aa1a9c21281af16e100660098f730012007a009c013005605d49ec80290761004e015817302de05d405285d30032025ca278055268a024c014920f24ea154c00980d900ae12fc1f8402b801200ac052884b24ea06ec2f380210fea110c208833e8057025c0dd811f00534e5406a40198012002c00180190c26047c00fc0a30ba608540778b8e80334e5400540158ba6063c2df400f800e005418080150006003c00c80850ae6023c3cc873d003e03844208592803f007c00c80b9018a103400a8003010a4d14015808f0f2e178c305800f01520e7425284a70156053416a824704f600a200cc01f002a000c04c93450056379c3c180ad12b61e242e28609001e00644b2840d005a053416a824712064d4c27991cb12f625d42928bf8805b007c00a80030075003e007802d05ae00c400f801500064c740a69345005602b401dc95b12ca027c496400f802a000c00c82510b6214746b0806d010e419c007858b03e600c40e2802b0abe02b48b089750f16147c39e931b12f500c628e801f002a000c00c80b9010a178c04793450f2e00ac3698031202e021c060806d03f2419c17e949d21de38040078115047e06e2018c01f002a000c04280b905aa053467d80c4805b3b5c00a401f802a00640168019003e025c002807a803f007c00c80bc803f007c00a80c5010a01ec25d8019011e1e547b2802d015e025c9cb8ec1099a02a2016c615001205b200cc019002900a64108042804b18c45054021812a035200fc0030029006e32480d48033000c06a4011823a2a3a005c0d50015000e1818019268a0b5c2c28007275202949cd84710262000c00880e100c22eec1b340199e4e02949d483ff00320024099876a80334ea41ff80a50a8e3e44986818b00121adc0998c2a8027051c0a2400d81be16dc03e4007800e4e4c0038013001a00a400c82c1162e12ec02481cf110e2b643ca8f9f00d50066003840f00361a9c0108031004a006420786a7004200c4012802d0a3a124c00980f7238e0d1c8c7876f1e8201ec3cb91a08033004c014801f1ed200645798a1715420bfc46a40258926103c0148025231e471c2e7803b05c62a1c00c403b802600a40e78af300762972018c021081e1a9c249802901aa00c4174800b1c0e04da018c07b081e004c0148099017616940e791c714b900b606a87de804b00a40128a81016628d2012c013005212ec7cf84d11e9e011a010c40f0d4e004c0148a93148204b44bf401b800e02944bf80a50056124c00d80a5081e0084014401b802600a429785330ace006c4d68ad3013212ec86088870f061e547c6836d0c7500862e2807b002600a425d8f690c321e0c7668f9f231e471c49d4019802616e401440078052015400c8007060a004c9d4803d013202dc00f861f0f063e34027814d06d21a9c00980290142255c5ac893a803f189c01440198026001c9d4803d0052015400a82e9110e1d1426d8f51008a053c2ce80310941001e02a80130052001c59680990d662b4a003c05500260afc0148007013200b2003c05500260afc01480070169004e024801314f2007c029878b0ebe4ea4575805d163a00340d38f910b0a0fac353937502b6009400c81cb03aa16ea00fca2f16820bf45a0801314f2017458e8a2f0052007c4ea85c500b61e243c186d31d9a52747cb81cb0ffe148a00fc01314f2017402a82bf01aa012a009c01f00c6007c009805d163a28bc9d48aeb007a008402987090f161e0c5678197060e161429e854304720f0c04e90cd1679007e17c8a2e8027072c02e8b1d001a069c03193a915d6008400f875b1e7e2cf40e981d5007e004a00fca2f00ba00340d3806327522bac0e5824f163a17ac2e8802900421b443ad82a11ffa3cfc15289d5167a18142e781d50a3a2cec01f856302120cbc083801e80c72d04517824f00ba2c742f593cb00a5017602e800d034e103c35383ea80bb4e4c53c8a2f00522d04059896080b700a430d85671585008601480990cc60082029c029004343c4561401b87ca) (ReplayFast.packedGroup 4 0x3c003800300020294002800b01aa00242de800d1aa240a42148ddf1c3a0134149400d8506377c9e28e1c8007002400180a50ba616fc00080d517e5000e052800b04fa16dc000800501aa00540048ddf22ca3872000c0090b0a000493a93a9241e002c2278613014a174c00280110006140c09f827d0516017c31a8641085e181479581a3061632d420885dd262252dc061808b1936005a001c00b0c260004008864d0162000493a93a909d611c400180050019004610c8110801b346c36583f50f4a0be40124001801600140009395099e0034004801110ea08346668dde802302948f8828327560042006c6450c96154a000c00500120002002c0050c720354004800d1bbe05cc8f180231d49003600680050c72035402c400d800a18e406a80a50012174c00680e702ea05bc67f8ebd1a663b0421f8eb8800b002c00e800b0032035400280a500a2063c00d82f700262e846ef85df012d006e005801901aa001416b80a50ba60fdc1528f85177d00160028081029a0b5c05285d307ee0a9418986e91dbe4d9c03982c9018e3a6a002c08101220be403980a5018e001200cc00b0036006400f807305da029200fc01b003202440408077029a002c16b93670dc23db491b80748033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28591 : (runProg 6 (evenMask 217) (s28591,get4 s28591 0) p28591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h79 h86 h87 h91 h96 h102 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s28591 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4328 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z5430 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6730 u64 64),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7538 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4594 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1325,(R (R Z5568 u112 112) u120 120),Z1325,Z1325⟩,⟨Z2242,(R Z6981 u64 64),Z2242,Z2242⟩,⟨Z3384,(R Z7762 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z462,(R (R Z4811 u78 78) u91 91),Z462,Z462⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5754 u112 112),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2608,(R Z7171 u64 64),Z2608,Z2608⟩,Z3672⟩,⟨⟨(R u79 Z741 79),(R Z4903 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1838 4),(R Z6294 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7412 u16 16),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 (R Z1126 u85 85) 86),(R Z5472 u91 91),(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨(R Z2159 u46 46),(R Z6788 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3183 u46 46),(R Z7648 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z4635 u109 109) u120 120),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1363,(R (R Z5659 u102 102) u120 120),Z1363,Z1363⟩,⟨(R Z2318 u46 46),(R Z7035 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3446,Z7801,Z3446,Z3446⟩⟩,⟨⟨Z523,(R (R (R Z4841 u78 78) u102 102) u109 109),Z523,Z523⟩,⟨(R u65 Z1689 65),(R Z5795 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,(R Z7253 u46 46),Z2672,Z2672⟩,Z3715⟩,⟨⟨(R u79 Z757 79),Z5339,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u117 Z1913 117),(R (R Z6348 u16 16) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2920 57),(R Z7438 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4478 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1205 u22 22) u23 23),(R (R Z5505 u91 91) u120 120),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2183,Z6839,Z2183,Z2183⟩,⟨(R Z3235 u64 64),(R Z7682 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4692,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1471,Z1471⟩,⟨Z2409,(R (R Z7081 u16 16) u64 64),Z2409,Z2409⟩,⟨Z3505,(R (R Z7850 u46 46) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4860 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1762,(R (R Z5834 u109 109) u120 120),Z1762,Z1762⟩,⟨(R u53 Z2732 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3757⟩,⟨⟨(R u86 Z897 86),(R Z5374 u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2001,Z6594,Z2001,Z2001⟩,⟨(R u57 Z2951 57),(R (R Z7460 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4538 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1296,(R Z5544 u112 112),Z1296,Z1296⟩,⟨Z2212,(R Z6882 u64 64),Z2212,Z2212⟩,⟨Z3323,(R Z7723 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4791 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1507,Z5720,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7131,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3595⟩,⟨⟨Z658,(R (R (R Z4879 u78 78) u109 109) u120 120),Z658,Z658⟩,⟨Z1808,Z5998,Z1808,Z1808⟩,⟨(R u53 Z2756 53),(R Z7373 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3801⟩,⟨⟨(R u4 Z980 4),Z5403,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2026,Z6666,Z2026,Z2026⟩,⟨(R u57 Z3010 57),(R Z7486 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4340 u91 91) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1114 86),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2086 57),Z6745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7576,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4606 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1330,Z5575,Z1330,Z1330⟩,⟨Z2249,(R Z6997 u46 46),Z2249,Z2249⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z487 u78 78),(R Z4816 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1607 32),(R Z5767 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2634,(R Z7196 u16 16),Z2634,Z2634⟩,Z3682⟩,⟨⟨(R u79 Z745 79),(R (R Z5320 u91 91) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1854 68),(R Z6310 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2865,(R Z7421 u16 16),Z2865,Z2865⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1162 87),(R (R Z5477 u91 91) u120 120),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2166,(R (R Z6792 u16 16) u64 64),Z2166,Z2166⟩,⟨Z3198,Z7657,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z316 79),(R Z4648 u109 109),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1396,(R (R Z5664 u102 102) u109 109),Z1396,Z1396⟩,⟨(R (R (R Z2395 u102 102) u109 109) u112 112),Z7057,(R (R (R Z2395 u102 102) u109 109) u112 112),(R (R (R Z2395 u102 102) u109 109) u112 112)⟩,⟨Z3455,Z7820,Z3455,Z3455⟩⟩,⟨⟨Z546,(R (R (R Z4845 u78 78) u102 102) u120 120),Z546,Z546⟩,⟨(R u65 Z1700 65),(R Z5801 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2701 124),Z7275,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3726⟩,⟨⟨(R u65 Z840 65),(R (R Z5355 u102 102) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1946 u46 46),Z6418,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7442 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4493 u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5523 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z6847 u64 64),Z2187,Z2187⟩,⟨Z3247,Z7688,Z3247,Z3247⟩⟩,⟨⟨(R u68 Z371 68),(R Z4696 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1476,(R (R (R Z5689 u102 102) u112 112) u120 120),Z1476,Z1476⟩,⟨Z2418,Z7089,Z2418,Z2418⟩,Z3563⟩,⟨⟨(R u68 Z592 68),(R (R Z4864 u78 78) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1770,(R Z5845 u112 112),Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z7337,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3761⟩,⟨⟨Z914,(R Z5382 u109 109),Z914,Z914⟩,⟨Z2007,(R Z6614 u46 46),Z2007,Z2007⟩,⟨(R u57 Z2955 57),(R (R Z7470 u16 16) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4552,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1305,(R Z5551 u109 109),Z1305,Z1305⟩,⟨Z2219,Z6910,Z2219,Z2219⟩,⟨Z3341,Z7730,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4795 u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1516 32),(R (R Z5725 u109 109) u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4884 u78 78) u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1816,Z6090,Z1816,Z1816⟩,⟨(R u117 Z2784 117),(R Z7388 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3827⟩,⟨⟨(R u4 Z987 4),Z5411,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,Z6682,Z2030,Z2030⟩,⟨(R u57 Z3014 57),(R Z7511 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1118 86),(R Z5455 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2117 121),Z6768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7586,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z249 u22 22),Z4620,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1337,(R Z5582 u120 120),Z1337,Z1337⟩,⟨(R Z2267 u60 60),(R Z7005 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3418,(R Z7781 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z492 u78 78),(R Z4820 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5772 u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2649,(R (R Z7201 u16 16) u64 64),Z2649,Z2649⟩,Z3689⟩,⟨⟨(R u79 Z749 79),(R Z5328 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1862 68),(R Z6326 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),(R Z7425 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4398,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 (R Z1176 u85 85) 87),(R (R Z5486 u91 91) u109 109),(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2173,(R Z6825 u46 46),Z2173,Z2173⟩,⟨Z3205,(R Z7666 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4665 u112 112),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u32 Z1406 32),(R Z5671 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z7068 u16 16),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3489,(R (R Z7829 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z560 4),(R Z4850 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1718,(R (R Z5817 u109 109) u112 112),Z1718,Z1718⟩,⟨(R u53 Z2722 53),(R Z7288 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3733⟩,⟨⟨Z864,(R Z5362 u102 102),Z864,Z864⟩,⟨(R Z1950 u46 46),(R Z6478 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2934 121),(R Z7448 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4004 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4518,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1268 121),(R Z5527 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,(R Z6865 u46 46),Z2191,Z2191⟩,⟨(R Z3260 u123 123),Z7699,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4718 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1497 u85 85),(R (R Z5703 u102 102) u120 120),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u79 Z2447 79),(R Z7117 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3574⟩,⟨⟨Z618,(R (R Z4869 u78 78) u112 112),Z618,Z618⟩,⟨Z1789,(R Z5852 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2743 117),Z7343,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3775⟩,⟨⟨(R Z942 u23 23),Z5389,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2011,Z6630,Z2011,Z2011⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7477 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4574 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1311,Z5557,Z1311,Z1311⟩,⟨Z2226,(R Z6935 u16 16),Z2226,Z2226⟩,⟨Z3355,(R Z7740 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R (R Z4801 u78 78) u91 91) u102 102),Z436,Z436⟩,⟨(R u86 Z1535 86),(R Z5732 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2576,(R Z7154 u46 46),Z2576,Z2576⟩,Z3629⟩,⟨⟨(R u79 Z733 79),(R (R Z4890 u78 78) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1825 4),(R Z6174 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),(R Z7396 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3831⟩,⟨⟨(R u68 Z1002 68),(R (R Z5419 u91 91) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2040,(R (R Z6698 u46 46) u64 64),Z2040,Z2040⟩,⟨(R u124 Z3091 124),(R Z7518 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4362 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1122 86),(R Z5462 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2136,(R Z6782 u16 16),Z2136,Z2136⟩,⟨(R (R Z3179 u46 46) u64 64),Z7620,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z257 86),(R Z4628 u109 109),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1346,(R Z5654 u102 102),Z1346,Z1346⟩,⟨(R u124 Z2282 124),(R Z7023 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3427,(R Z7790 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z515 u15 15),(R Z4825 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5788,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2663 u123 123),Z7238,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3707⟩,⟨⟨(R u79 Z753 79),(R Z5333 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u53 Z1874 53),(R Z6338 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2885 u64 64),(R Z7432 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4418,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R (R Z5493 u91 91) u112 112),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2178,Z6831,Z2178,Z2178⟩,⟨Z3211,(R Z7674 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z341 4),Z4673,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5675 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2403,(R Z7076 u16 16),Z2403,Z2403⟩,⟨Z3498,(R (R Z7839 u46 46) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z577 68),(R Z4854 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1736,(R (R Z5822 u109 109) u112 112),Z1736,Z1736⟩,⟨(R u53 Z2727 53),(R Z7301 u16 16),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3739⟩,⟨⟨(R Z887 u22 22),(R Z5366 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1985,Z6538,Z1985,Z1985⟩,⟨(R u121 Z2942 121),(R Z7455 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4012 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4528 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1280 121),(R Z5535 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2197,(R Z6874 u46 46),Z2197,Z2197⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7708 u46 46),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4785 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1501 32),(R Z5713 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7122,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3586⟩,⟨⟨(R u79 Z637 79),(R Z4874 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1797,(R Z5865 u120 120),Z1797,Z1797⟩,⟨(R u117 (R Z2752 u85 85) 117),(R Z7358 u46 46),(R u117 (R Z2752 u85 85) 117),(R u117 (R Z2752 u85 85) 117)⟩,Z3782⟩,⟨⟨Z970,(R Z5396 u109 109),Z970,Z970⟩,⟨Z2021,Z6646,Z2021,Z2021⟩,⟨(R u121 Z2979 121),(R (R Z7482 u16 16) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4588,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1317,(R (R Z5562 u109 109) u120 120),Z1317,Z1317⟩,⟨(R Z2238 u123 123),(R Z6944 u16 16),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3375,(R Z7753 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z452,(R (R (R Z4806 u78 78) u91 91) u112 112),Z452,Z452⟩,⟨(R u32 Z1554 32),(R Z5743 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R Z7163 u46 46),Z2585,Z2585⟩,Z3645⟩,⟨⟨(R u79 Z737 79),(R Z4896 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1833 4),Z6222,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R Z7402 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3841⟩,⟨⟨(R u68 Z1010 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,(R Z6709 u64 64),Z2052,Z2052⟩,⟨(R u124 Z3096 124),(R Z7527 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4314 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4330 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),(R (R Z5443 u91 91) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6733 u16 16),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7553 u46 46),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4596 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1326,(R Z5570 u112 112),Z1326,Z1326⟩,⟨Z2243,Z6986,Z2243,Z2243⟩,⟨Z3385,(R Z7764 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z464,(R (R Z4812 u78 78) u91 91),Z464,Z464⟩,⟨(R u87 Z1594 87),(R (R Z5761 u109 109) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2610,(R Z7173 u16 16),Z2610,Z2610⟩,Z3675⟩,⟨⟨(R u79 Z742 79),(R Z5316 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1848 68),(R Z6298 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2846 117),(R Z7416 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R Z1127 u85 85) 86),(R (R Z5473 u91 91) u109 109),(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨(R Z2161 u46 46),(R (R Z6789 u16 16) u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7649,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4636 u109 109) u120 120),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1364,(R Z5661 u102 102),Z1364,Z1364⟩,⟨(R Z2319 u46 46),(R Z7038 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3451,(R Z7804 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1692 65),(R Z5797 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z7256 u64 64),Z2678,Z2678⟩,Z3719⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5352 u102 102),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6370,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2921 57),(R Z7439 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4482 u102 102) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 (R u86 Z1209 86) 87),(R Z5508 u91 91),(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2184,Z6842,Z2184,Z2184⟩,⟨Z3237,(R (R Z7684 u46 46) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z365 68),(R Z4693 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1472,(R (R (R Z5683 u102 102) u109 109) u120 120),Z1472,Z1472⟩,⟨Z2412,Z7084,Z2412,Z2412⟩,⟨Z3506,(R (R Z7851 u46 46) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4861 u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1763 u102 102),(R (R Z5839 u112 112) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2735 53),(R Z7316 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3758⟩,⟨⟨(R u86 Z901 86),(R Z5375 u112 112),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2003,Z6602,Z2003,Z2003⟩,⟨(R u57 Z2952 57),(R Z7462 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4540 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1299,Z5546,Z1299,Z1299⟩,⟨Z2215,(R Z6897 u46 46),Z2215,Z2215⟩,⟨Z3331,(R Z7727 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4792 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1510,(R Z5721 u120 120),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7133 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3596⟩,⟨⟨Z660,(R (R Z4881 u78 78) u109 109),Z660,Z660⟩,⟨Z1813,(R Z6014 u46 46),Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R Z7379 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3806⟩,⟨⟨(R u4 Z982 4),Z5407,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2027,(R Z6670 u64 64),Z2027,Z2027⟩,⟨(R u57 Z3011 57),(R (R Z7487 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4344 u91 91) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1115 86),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2089 57),(R Z6749 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z225 u85 85),(R Z4608 u120 120),(R Z225 u85 85),(R Z225 u85 85)⟩,⟨Z1331,(R Z5577 u120 120),Z1331,Z1331⟩,⟨Z2253,Z6998,Z2253,Z2253⟩,⟨Z3413,(R Z7768 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z488 u78 78),(R Z4817 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1608 32),(R Z5768 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2635,(R Z7197 u16 16),Z2635,Z2635⟩,Z3683⟩,⟨⟨(R u79 Z746 79),(R Z5322 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1857 68),(R Z6314 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2866,(R (R Z7422 u16 16) u64 64),Z2866,Z2866⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4390 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1163 87),(R Z5480 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2167,Z6798,Z2167,Z2167⟩,⟨Z3199,(R Z7659 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u87 Z317 87),(R Z4653 u112 112),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u32 Z1399 32),(R (R Z5665 u102 102) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),Z7058,(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3456,(R Z7822 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4847 u78 78) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1703 65),(R Z5812 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2707 124),(R Z7279 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3727⟩,⟨⟨(R u65 Z845 65),(R (R Z5356 u102 102) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1947,(R Z6434 u46 46),Z1947,Z1947⟩,⟨(R u57 Z2929 57),(R (R Z7443 u16 16) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4498 u102 102) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z5524 u102 102) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z6850,Z2188,Z2188⟩,⟨Z3257,Z7691,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z372 68),Z4701,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,(R (R Z5691 u102 102) u112 112),Z1479,Z1479⟩,⟨(R Z2426 u15 15),Z7108,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3564⟩,⟨⟨Z595,(R Z4866 u78 78),Z595,Z595⟩,⟨Z1782,(R Z5846 u112 112),Z1782,Z1782⟩,⟨(R u117 Z2739 117),(R Z7339 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3762⟩,⟨⟨Z917,(R Z5383 u112 112),Z917,Z917⟩,⟨Z2008,Z6618,Z2008,Z2008⟩,⟨(R u57 Z2956 57),(R Z7471 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4562 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1307,(R Z5552 u112 112),Z1307,Z1307⟩,⟨Z2220,Z6914,Z2220,Z2220⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z4797 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1519,(R (R Z5728 u109 109) u120 120),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7142,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3619⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1817,(R Z6110 u16 16),Z1817,Z1817⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7392 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3828⟩,⟨⟨(R u4 Z989 4),(R Z5413 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2032,(R Z6690 u46 46),Z2032,Z2032⟩,⟨(R u57 Z3015 57),Z7513,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4352 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1119 86),(R (R Z5456 u91 91) u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z250,(R (R Z4622 u109 109) u112 112),Z250,Z250⟩,⟨Z1338,(R Z5583 u120 120),Z1338,Z1338⟩,⟨(R u124 Z2271 124),Z7006,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3422,(R Z7783 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z493,(R Z4821 u78 78),Z493,Z493⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5773 u112 112),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2658,Z7221,Z2658,Z2658⟩,Z3690⟩,⟨⟨(R u79 Z750 79),Z5329,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1863 68),(R Z6330 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7428 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 (R Z1177 u85 85) 87),(R (R Z5487 u91 91) u109 109),(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2175,Z6826,Z2175,Z2175⟩,⟨Z3206,(R Z7669 u46 46),Z3206,Z3206⟩⟩,⟨⟨Z334,(R Z4666 u112 112),Z334,Z334⟩,⟨(R Z1418 u60 60),(R (R Z5672 u102 102) u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z7071 u16 16),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3491,(R Z7831 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4851 u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1724,(R (R Z5818 u109 109) u112 112),Z1724,Z1724⟩,⟨(R u53 Z2724 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩,⟨⟨Z873,Z5363,Z873,Z873⟩,⟨Z1977,(R Z6490 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2939 121),(R (R Z7449 u16 16) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4520,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1270 121),(R (R Z5528 u102 102) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6870 u46 46),Z2194,Z2194⟩,⟨Z3261,(R Z7701 u46 46),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z379 68),(R Z4720 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1498 u85 85),(R (R Z5704 u102 102) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2448 u109 109) u112 112),Z7118,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3575⟩,⟨⟨Z619,(R Z4870 u78 78),Z619,Z619⟩,⟨Z1790,Z5856,Z1790,Z1790⟩,⟨(R u117 Z2744 117),(R Z7349 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩,⟨⟨(R u87 Z950 87),(R (R Z5390 u109 109) u112 112),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2014,Z6634,Z2014,Z2014⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7478 u16 16) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4582,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1313,Z5558,Z1313,Z1313⟩,⟨Z2230,(R Z6940 u16 16),Z2230,Z2230⟩,⟨Z3357,(R Z7744 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z440,(R (R Z4802 u78 78) u91 91),Z440,Z440⟩,⟨(R u86 Z1544 86),(R (R Z5734 u112 112) u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2581,(R Z7159 u46 46),Z2581,Z2581⟩,Z3633⟩,⟨⟨(R u79 Z734 79),(R Z4892 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1827 4),Z6202,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z7399 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3833⟩,⟨⟨(R u68 Z1004 68),(R Z5421 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2042,(R (R Z6700 u46 46) u64 64),Z2042,Z2042⟩,⟨(R u124 Z3093 124),Z7520,(R u124 Z3093 124),(R u124 Z3093 124)⟩,(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4366 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 (R Z1123 u85 85) 86),(R (R Z5465 u91 91) u109 109),(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨Z2145,(R Z6783 u16 16),Z2145,Z2145⟩,⟨(R Z3180 u64 64),Z7640,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4629 u109 109),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1347,(R (R Z5655 u102 102) u109 109),Z1347,Z1347⟩,⟨(R u124 Z2284 124),(R Z7026 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3428,(R (R Z7793 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z517,(R (R Z4838 u78 78) u102 102),Z517,Z517⟩,⟨Z1659,(R (R Z5789 u109 109) u112 112),Z1659,Z1659⟩,⟨(R Z2665 u123 123),Z7242,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3710⟩,⟨⟨(R u79 Z754 79),Z5334,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u53 Z1879 53),(R Z6340 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4420,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R (R Z5499 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2180,Z6833,Z2180,Z2180⟩,⟨(R Z3232 u64 64),Z7675,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4678 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,(R (R Z5676 u102 102) u120 120),Z1447,Z1447⟩,⟨Z2404,(R Z7077 u16 16),Z2404,Z2404⟩,⟨Z3500,(R Z7841 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4855 u78 78) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1746,(R (R Z5824 u109 109) u120 120),Z1746,Z1746⟩,⟨(R u53 Z2728 53),(R Z7302 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩,⟨⟨(R Z890 u22 22),(R Z5369 u120 120),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1986,(R Z6566 u64 64),Z1986,Z1986⟩,⟨(R u121 Z2943 121),(R Z7456 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4532,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1282 u91 91),Z5537,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z6878 u46 46),Z2198,Z2198⟩,⟨Z3317,(R Z7714 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4787 u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1503 32),(R Z5717 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7124 u46 46),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R u79 Z639 79),(R Z4875 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1799,Z5868,Z1799,Z1799⟩,⟨Z2753,(R Z7361 u64 64),Z2753,Z2753⟩,Z3786⟩,⟨⟨(R u4 Z973 4),(R (R Z5399 u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2023,(R Z6650 u64 64),Z2023,Z2023⟩,⟨(R u121 Z2980 121),(R (R Z7483 u16 16) u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4589 u109 109),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1319,(R Z5565 u109 109),Z1319,Z1319⟩,⟨(R Z2239 u123 123),Z6956,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3376,(R Z7755 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z456,(R (R Z4807 u78 78) u91 91),Z456,Z456⟩,⟨(R u32 Z1557 32),(R Z5748 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2598,(R Z7167 u46 46),Z2598,Z2598⟩,Z3647⟩,⟨⟨(R u79 Z738 79),(R Z4897 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1834 4),(R Z6234 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),(R (R Z7407 u16 16) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3854⟩,⟨⟨(R u68 Z1012 68),(R Z5426 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2053,(R Z6710 u64 64),Z2053,Z2053⟩,⟨(R u124 Z3097 124),(R Z7530 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4334 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),(R (R Z5444 u91 91) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6734,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7562 u46 46),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u65 Z208 65),Z4598,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R Z5571 u112 112),Z1328,Z1328⟩,⟨Z2244,(R Z6988 u46 46),Z2244,Z2244⟩,⟨Z3386,(R (R Z7765 u46 46) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z476,(R (R Z4814 u78 78) u102 102),Z476,Z476⟩,⟨(R u79 Z1595 79),(R (R Z5764 u109 109) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2611,(R Z7184 u46 46),Z2611,Z2611⟩,Z3677⟩,⟨⟨(R u79 Z743 79),(R Z5318 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1851 68),(R Z6302 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7419 u16 16) u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1160 87),(R (R Z5474 u91 91) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2163,(R Z6790 u16 16),Z2163,Z2163⟩,⟨Z3196,(R Z7651 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4642 u109 109),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1394,(R Z5662 u102 102),Z1394,Z1394⟩,⟨(R Z2320 u46 46),(R Z7049 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3452,(R Z7812 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4843 u78 78) u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1694 65),(R (R Z5798 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),Z7259,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3722⟩,⟨⟨Z811,(R Z5353 u102 102),Z811,Z811⟩,⟨Z1937,(R Z6386 u46 46),Z1937,Z1937⟩,⟨(R u57 Z2922 57),(R (R Z7440 u16 16) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4486 u102 102) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R Z5521 u102 102),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2185,(R Z6844 u46 46),Z2185,Z2185⟩,⟨Z3245,(R Z7686 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z366 68),(R Z4694 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1473,(R (R Z5686 u102 102) u109 109),Z1473,Z1473⟩,⟨Z2413,Z7086,Z2413,Z2413⟩,⟨Z3545,(R Z7852 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z589 68),(R Z4862 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1764 u102 102),(R Z5842 u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2736 53),(R Z7328 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3759⟩,⟨⟨(R u86 Z903 86),(R Z5378 u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2004,Z6606,Z2004,Z2004⟩,⟨(R u57 Z2953 57),(R (R Z7464 u16 16) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4546,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1300,(R Z5547 u120 120),Z1300,Z1300⟩,⟨Z2216,Z6898,Z2216,Z2216⟩,⟨Z3337,(R Z7728 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1512 32),Z5723,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨Z669,(R (R Z4882 u78 78) u109 109),Z669,Z669⟩,⟨Z1814,(R Z6042 u16 16),Z1814,Z1814⟩,⟨(R u53 Z2759 53),(R Z7384 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩,⟨⟨(R u4 Z984 4),(R Z5408 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2028,(R Z6674 u46 46),Z2028,Z2028⟩,⟨(R u57 Z3012 57),Z7501,(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4346 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1116 86),(R (R Z5452 u91 91) u102 102),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2095 57),(R Z6760 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7578,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z228,Z4614,Z228,Z228⟩,⟨Z1335,Z5579,Z1335,Z1335⟩,⟨Z2264,(R Z7000 u64 64),Z2264,Z2264⟩,⟨Z3415,(R Z7778 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z490,(R (R Z4818 u78 78) u109 109),Z490,Z490⟩,⟨(R u32 Z1611 32),(R Z5769 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,(R (R Z7198 u16 16) u46 46),Z2639,Z2639⟩,Z3684⟩,⟨⟨(R u79 Z747 79),(R (R Z5323 u91 91) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1859 68),(R Z6318 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2871,(R Z7423 u16 16),Z2871,Z2871⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4392 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1164 87),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2169,Z6803,Z2169,Z2169⟩,⟨Z3200,Z7660,Z3200,Z3200⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4658 u112 112) u120 120),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u32 Z1400 32),(R (R Z5668 u102 102) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7064 u46 46),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3458,(R Z7823 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4848 u78 78) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1706,(R Z5813 u120 120),Z1706,Z1706⟩,⟨(R Z2715 u120 120),Z7280,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3729⟩,⟨⟨(R u65 Z851 65),(R (R Z5359 u102 102) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1948 u46 46),(R Z6446 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7444 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4510 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1244 57),(R (R Z5525 u102 102) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z6852 u46 46),Z2189,Z2189⟩,⟨(R Z3258 u123 123),(R Z7693 u46 46),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u68 Z373 68),Z4705,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u85 85),(R (R Z5692 u102 102) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u79 Z2445 79),Z7112,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3566⟩,⟨⟨Z599,(R Z4867 u78 78),Z599,Z599⟩,⟨Z1787,(R (R Z5848 u112 112) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2740 117),Z7340,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3763⟩,⟨⟨(R Z938 u23 23),(R Z5386 u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2009,Z6622,Z2009,Z2009⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7475 u16 16) u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4564 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1309,Z5554,Z1309,Z1309⟩,⟨Z2222,(R Z6928 u46 46),Z2222,Z2222⟩,⟨Z3352,(R Z7737 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4798 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u86 Z1531 86),(R Z5730 u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2560,(R Z7144 u64 64),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4887 u78 78) u112 112),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7393 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3829⟩,⟨⟨(R u4 Z990 4),(R Z5414 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2033,(R Z6694 u46 46),Z2033,Z2033⟩,⟨(R u124 Z3089 124),Z7514,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4354 u91 91) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1120 86),(R (R Z5457 u91 91) u112 112),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2123 121),(R Z6775 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7599,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4624 u109 109) u112 112),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1339,Z5586,Z1339,Z1339⟩,⟨(R u124 Z2276 124),(R Z7018 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3424,Z7784,Z3424,Z3424⟩⟩,⟨⟨Z503,(R (R Z4822 u78 78) u120 120),Z503,Z503⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5784 u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R Z2660 u123 123),(R Z7234 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3691⟩,⟨⟨(R u79 Z751 79),Z5331,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1864 68),(R (R Z6334 u16 16) u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R (R Z7430 u16 16) u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4408 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2176,(R Z6828 u64 64),Z2176,Z2176⟩,⟨Z3207,Z7671,Z3207,Z3207⟩⟩,⟨⟨(R u4 Z335 4),(R Z4670 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u124 Z1435 124),(R (R Z5673 u102 102) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2401,(R Z7072 u16 16),Z2401,Z2401⟩,⟨Z3493,Z7834,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4852 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1729,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1729,Z1729⟩,⟨(R u53 Z2725 53),(R Z7296 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩,⟨⟨Z879,Z5364,Z879,Z879⟩,⟨Z1982,(R Z6492 u64 64),Z1982,Z1982⟩,⟨(R u121 Z2940 121),(R Z7450 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4007 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4522 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1271 121),(R Z5530 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2195,Z6871,Z2195,Z2195⟩,⟨(R Z3263 u123 123),Z7702,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z384,Z4730,Z384,Z384⟩,⟨(R Z1499 u85 85),(R Z5709 u109 109),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2459,Z7119,Z2459,Z2459⟩,Z3577⟩,⟨⟨(R Z620 u15 15),(R Z4871 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1793,(R Z5859 u120 120),Z1793,Z1793⟩,⟨(R u117 Z2747 117),Z7353,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩,⟨⟨(R u87 Z956 87),(R (R Z5393 u109 109) u120 120),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2018,(R Z6638 u46 46),Z2018,Z2018⟩,⟨(R u121 Z2977 121),(R (R Z7479 u16 16) u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨Z175,Z4586,Z175,Z175⟩,⟨Z1315,(R (R Z5559 u109 109) u112 112),Z1315,Z1315⟩,⟨Z2233,(R (R Z6942 u16 16) u46 46),Z2233,Z2233⟩,⟨Z3359,(R Z7747 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z446,(R (R Z4804 u78 78) u91 91),Z446,Z446⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5736 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2582,Z7160,Z2582,Z2582⟩,Z3635⟩,⟨⟨(R u79 Z735 79),(R Z4893 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1828 4),Z6206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),(R Z7400 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3835⟩,⟨⟨(R u68 Z1006 68),(R Z5422 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2044,Z6702,Z2044,Z2044⟩,⟨(R u124 Z3094 124),Z7522,(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4368 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R Z1124 u85 85) 86),(R (R Z5466 u91 91) u112 112),(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨Z2151,(R Z6786 u16 16),Z2151,Z2151⟩,⟨(R (R Z3181 u46 46) u64 64),Z7641,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z281,(R (R Z4633 u109 109) u120 120),Z281,Z281⟩,⟨Z1349,(R (R Z5656 u102 102) u112 112),Z1349,Z1349⟩,⟨(R Z2290 u112 112),Z7028,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3430,Z7794,Z3430,Z3430⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4839 u78 78) u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u1 Z1663 1),(R (R Z5792 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7244 u46 46),Z2666,Z2666⟩,Z3712⟩,⟨⟨(R u79 Z755 79),(R Z5336 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u53 Z1885 53),(R Z6342 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),(R Z7434 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3886⟩⟩,⟨⟨⟨Z88,(R Z4470 u102 102),Z88,Z88⟩,⟨(R u32 Z1200 32),(R Z5502 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2181,(R Z6835 u46 46),Z2181,Z2181⟩,⟨(R Z3233 u64 64),(R Z7677 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,(R Z5678 u102 102),Z1469,Z1469⟩,⟨Z2406,(R (R Z7078 u16 16) u46 46),Z2406,Z2406⟩,⟨Z3501,(R (R Z7845 u46 46) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z581 68),(R Z4857 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1760 u102 102),(R (R Z5828 u109 109) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2729 53),(R (R Z7303 u16 16) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3750⟩,⟨⟨(R u86 Z891 86),Z5371,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1995,(R Z6568 u64 64),Z1995,Z1995⟩,⟨(R u121 Z2944 121),(R (R Z7457 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4533,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1288,(R Z5538 u120 120),Z1288,Z1288⟩,⟨Z2207,(R Z6879 u46 46),Z2207,Z2207⟩,⟨Z3321,(R Z7719 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4788 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1504 32),(R Z5718 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7127 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1802,(R Z5871 u120 120),Z1802,Z1802⟩,⟨(R u53 Z2754 53),Z7364,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3787⟩,⟨⟨(R u4 Z976 4),(R Z5401 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2024,(R Z6658 u46 46),Z2024,Z2024⟩,⟨(R u121 Z2981 121),(R (R Z7484 u16 16) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4590 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1320,(R Z5566 u112 112),Z1320,Z1320⟩,⟨(R Z2240 u123 123),Z6976,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3380,Z7756,Z3380,Z3380⟩⟩,⟨⟨Z459,(R (R Z4808 u78 78) u91 91),Z459,Z459⟩,⟨(R u32 Z1560 32),(R Z5749 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2602,(R Z7168 u46 46),Z2602,Z2602⟩,Z3651⟩,⟨⟨(R u79 Z739 79),(R (R Z4899 u78 78) u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1836 4),Z6262,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),(R Z7408 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3861⟩,⟨⟨(R u68 Z1013 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2055,(R Z6716 u16 16),Z2055,Z2055⟩,⟨(R u124 Z3098 124),(R Z7535 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R (R Z4322 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4338 u91 91) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1113 86),(R (R Z5445 u91 91) u102 102),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7567,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u65 Z212 65),Z4601,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1329,(R Z5573 u120 120),Z1329,Z1329⟩,⟨Z2247,Z6989,Z2247,Z2247⟩,⟨Z3390,Z7766,Z3390,Z3390⟩⟩,⟨⟨Z482,(R Z4815 u78 78),Z482,Z482⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5766 u109 109),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2623,(R Z7191 u16 16),Z2623,Z2623⟩,Z3680⟩,⟨⟨(R u79 Z744 79),(R (R Z5319 u91 91) u109 109),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1853 68),(R Z6306 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7420 u16 16),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1161 87),(R Z5476 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2164,(R Z6791 u16 16),Z2164,Z2164⟩,⟨Z3197,(R Z7656 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4646 u109 109),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u32 Z1395 32),(R Z5663 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2321,(R Z7053 u16 16),Z2321,Z2321⟩,⟨Z3454,(R (R Z7814 u46 46) u64 64),Z3454,Z3454⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4844 u78 78) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5800 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2700 124),(R Z7261 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3725⟩,⟨⟨(R u1 Z814 1),(R Z5354 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u46 46),(R Z6398 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2927 57),(R Z7441 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4490 u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,(R Z5522 u102 102),Z1235,Z1235⟩,⟨Z2186,Z6845,Z2186,Z2186⟩,⟨Z3246,(R Z7687 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z367 68),(R Z4695 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1474,(R (R Z5687 u102 102) u112 112),Z1474,Z1474⟩,⟨Z2415,Z7087,Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u68 Z590 68),(R Z4863 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1765,(R (R Z5843 u112 112) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7333,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3760⟩,⟨⟨(R u86 Z908 86),Z5381,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2005,Z6610,Z2005,Z2005⟩,⟨(R u57 Z2954 57),(R Z7468 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4548,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1302,Z5550,Z1302,Z1302⟩,⟨Z2217,(R Z6902 u16 16),Z2217,Z2217⟩,⟨Z3339,(R (R Z7729 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4794 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1513 32),Z5724,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7139,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4883 u78 78) u112 112),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R u53 Z2761 53),Z7385,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3826⟩,⟨⟨(R u4 Z986 4),Z5410,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2029,Z6678,Z2029,Z2029⟩,⟨(R u57 Z3013 57),Z7510,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4349 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1117 86),(R (R Z5453 u91 91) u102 102),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2112 121),(R Z6764 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7582,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z243,Z4618,Z243,Z243⟩,⟨Z1336,Z5580,Z1336,Z1336⟩,⟨(R Z2266 u60 60),Z7003,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3417,Z7779,Z3417,Z3417⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4819 u78 78) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1617 32),(R (R Z5770 u112 112) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2645,(R Z7199 u16 16),Z2645,Z2645⟩,Z3686⟩,⟨⟨(R u79 Z748 79),(R Z5325 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1860 68),(R Z6322 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R Z7424 u16 16),Z2878,Z2878⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1165 87),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2171,Z6819,Z2171,Z2171⟩,⟨Z3203,Z7665,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4660 u112 112) u120 120),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u32 Z1405 32),(R Z5670 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R Z7067 u64 64),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3488,Z7824,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z555 4),(R Z4849 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1712,Z5816,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z7282 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3732⟩,⟨⟨(R Z859 u85 85),(R Z5361 u102 102),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1949 u46 46),Z6462,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7447 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4002 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4514,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1248 57),(R Z5526 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2190,(R Z6859 u46 46),Z2190,Z2190⟩,⟨(R Z3259 u123 123),(R Z7696 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4714 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1496,(R (R Z5698 u102 102) u120 120),Z1496,Z1496⟩,⟨(R u79 Z2446 79),(R Z7114 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3569⟩,⟨⟨Z609,(R (R Z4868 u78 78) u109 109),Z609,Z609⟩,⟨Z1788,(R (R Z5849 u112 112) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z7342 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3764⟩,⟨⟨(R Z940 u23 23),Z5388,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2010,(R Z6626 u64 64),Z2010,Z2010⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7476 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4566,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1310,(R Z5555 u120 120),Z1310,Z1310⟩,⟨Z2224,(R Z6934 u16 16),Z2224,Z2224⟩,⟨Z3353,Z7738,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4799 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1533,(R Z5731 u109 109),Z1533,Z1533⟩,⟨Z2573,(R Z7148 u46 46),Z2573,Z2573⟩,Z3621⟩,⟨⟨(R u79 Z732 79),(R (R Z4888 u78 78) u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1822 4),(R Z6154 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R (R Z7394 u46 46) u64 64),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R u68 Z999 68),Z5417,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2038,(R (R Z6697 u46 46) u64 64),Z2038,Z2038⟩,⟨(R u124 Z3090 124),Z7516,(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4356 u91 91) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1121 86),(R (R Z5460 u91 91) u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2125 121),(R Z6780 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3158,Z7615,Z3158,Z3158⟩⟩,⟨⟨(R Z254 u22 22),(R Z4626 u109 109),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1340,(R Z5653 u102 102),Z1340,Z1340⟩,⟨(R u124 Z2278 124),(R Z7021 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3425,Z7788,Z3425,Z3425⟩⟩,⟨⟨(R Z514 u15 15),(R Z4824 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5785 u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R Z2661 u123 123),(R Z7237 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3696⟩,⟨⟨(R u79 Z752 79),(R Z5332 u109 109),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R (R Z6336 u16 16) u46 46),Z1871,Z1871⟩,⟨(R Z2884 u64 64),(R Z7431 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4414,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),(R (R Z5492 u91 91) u112 112),(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2177,Z6829,Z2177,Z2177⟩,⟨Z3209,(R Z7672 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z340 4),(R Z4672 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 Z1436 124),(R Z5674 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2402,(R Z7073 u16 16),Z2402,Z2402⟩,⟨Z3495,(R Z7837 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z574 68),(R Z4853 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1734,(R (R Z5821 u109 109) u112 112),Z1734,Z1734⟩,⟨(R u53 Z2726 53),(R Z7297 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩,⟨⟨(R Z885 u22 22),(R Z5365 u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1984,Z6502,Z1984,Z1984⟩,⟨(R u121 Z2941 121),(R (R Z7452 u16 16) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4524 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1279 121),(R Z5531 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6873 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3291 124),(R Z7704 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z387,(R (R Z4784 u78 78) u91 91),Z387,Z387⟩,⟨Z1500,(R Z5710 u112 112),Z1500,Z1500⟩,⟨(R (R Z2475 u46 46) u64 64),Z7120,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3585⟩,⟨⟨(R Z621 u15 15),(R (R Z4872 u78 78) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1796,(R Z5864 u120 120),Z1796,Z1796⟩,⟨(R u117 Z2749 117),Z7356,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩,⟨⟨(R Z967 u91 91),(R Z5395 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2020,Z6642,Z2020,Z2020⟩,⟨(R u121 Z2978 121),(R Z7480 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4587,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,(R Z5561 u109 109),Z1316,Z1316⟩,⟨(R Z2236 u123 123),(R Z6943 u16 16),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3373,Z7751,Z3373,Z3373⟩⟩,⟨⟨Z450,(R (R (R Z4805 u78 78) u91 91) u109 109),Z450,Z450⟩,⟨Z1553,(R Z5737 u112 112),Z1553,Z1553⟩,⟨Z2583,(R Z7162 u64 64),Z2583,Z2583⟩,Z3644⟩,⟨⟨(R u79 Z736 79),(R (R Z4894 u78 78) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1831 4),Z6214,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),(R Z7401 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3837⟩,⟨⟨(R u68 Z1008 68),(R (R Z5423 u91 91) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,(R Z6708 u64 64),Z2050,Z2050⟩,⟨(R u124 Z3095 124),Z7525,(R u124 Z3095 124),(R u124 Z3095 124)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4374 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 (R Z1125 u85 85) 86),(R (R Z5469 u91 91) u120 120),(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨(R Z2157 u46 46),(R Z6787 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7642 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4634 u109 109) u120 120),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1358,(R Z5657 u102 102),Z1358,Z1358⟩,⟨(R Z2316 u46 46),(R (R Z7033 u46 46) u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3445,(R Z7795 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4840 u78 78) u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1680,(R Z5794 u109 109),Z1680,Z1680⟩,⟨Z2667,Z7249,Z2667,Z2667⟩,Z3713⟩,⟨⟨(R u79 Z756 79),Z5338,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u117 Z1909 117),(R (R Z6346 u16 16) u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2918 57),(R Z7435 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4472 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1202 32),(R (R Z5504 u91 91) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2182,Z6836,Z2182,Z2182⟩,⟨(R Z3234 u64 64),(R Z7681 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4690,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,(R Z5679 u102 102),Z1470,Z1470⟩,⟨Z2407,(R Z7079 u16 16),Z2407,Z2407⟩,⟨Z3503,(R Z7849 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z583 68),(R Z4858 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1761 u102 102),(R (R Z5833 u109 109) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2731 53),(R Z7304 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3756⟩,⟨⟨(R u86 Z895 86),Z5372,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1998,Z6570,Z1998,Z1998⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7458 u16 16),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4536,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1294,(R Z5543 u109 109),Z1294,Z1294⟩,⟨Z2210,(R (R Z6880 u46 46) u64 64),Z2210,Z2210⟩,⟨Z3322,Z7720,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4790 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1506,Z5719,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7128,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨Z657,(R (R Z4877 u78 78) u109 109),Z657,Z657⟩,⟨Z1805,(R Z5970 u16 16),Z1805,Z1805⟩,⟨(R u53 Z2755 53),(R Z7366 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3789⟩,⟨⟨(R u4 Z978 4),(R Z5402 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2025,Z6662,Z2025,Z2025⟩,⟨(R u121 Z2982 121),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4591 u109 109),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1322,(R Z5567 u112 112),Z1322,Z1322⟩,⟨(R Z2241 u123 123),(R Z6978 u46 46),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3382,(R Z7758 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z461,(R (R (R Z4809 u78 78) u91 91) u120 120),Z461,Z461⟩,⟨Z1566,(R Z5753 u109 109),Z1566,Z1566⟩,⟨Z2607,(R (R Z7169 u46 46) u64 64),Z2607,Z2607⟩,Z3671⟩,⟨⟨(R u79 Z740 79),(R (R Z4900 u78 78) u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1837 4),(R Z6278 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2844 117),(R (R Z7410 u16 16) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3866⟩,⟨⟨(R u68 Z1015 68),(R Z5429 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z6727 u46 46),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7536,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩,(R Z4326 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28591 ok28591)
