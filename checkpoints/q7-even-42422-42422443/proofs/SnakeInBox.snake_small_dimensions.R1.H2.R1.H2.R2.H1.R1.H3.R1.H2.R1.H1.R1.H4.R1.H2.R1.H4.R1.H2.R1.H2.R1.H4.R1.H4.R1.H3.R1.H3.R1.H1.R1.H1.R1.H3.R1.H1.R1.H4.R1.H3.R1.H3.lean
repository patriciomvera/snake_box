import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s17176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8053506094) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 1153018271562596372) (lf 11879653543) (lf 11879653543)) (lf 1108003719927611542) (lf 3506547)) (node (node (lf 42334217805837) (lf 138546787582006) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 1153018272367902752) (lf 3825655861) (lf 3825655861)) (lf 1099005867796758692) (lf 138547525812302)) (node (node (lf 118208171532435) (lf 117656200626262) (lf 118208171532435) (lf 118208171532435)) (node (lf 466977) (lf 990900782423916606) (lf 466977) (lf 466977)) (lf 8523800679) (lf 112155286749212)) (node (node (lf 52229017165839) (lf 1153002877996924942) (lf 52229017165839) (lf 52229017165839)) (lf 120960239378628) (lf 3277089) (lf 7822230222052832739358))) (node (node (node (lf 1335443) (lf 8456699950) (lf 1335443) (lf 1335443)) (node (lf 96768634421388) (lf 7231817313704694988822) (lf 96768634421388) (lf 96768634421388)) (lf 104576584825607806998102042) (lf 3383707)) (node (node (lf 1140973581) (lf 954865382429720634) (lf 1140973581) (lf 1140973581)) (node (lf 104466155454618) (lf 120957017243680) (lf 104466155454618) (lf 104466155454618)) (lf 614443) (lf 810734797835190300)) (node (node (lf 5973155865) (lf 6789041407241773760524) (lf 5973155865) (lf 5973155865)) (node (lf 125908377247941) (lf 140750642462788) (lf 125908377247941) (lf 125908377247941)) (lf 2072701) (lf 102263037575196)) (node (node (lf 88521357582479) (lf 7010483402019495477262) (lf 88521357582479) (lf 88521357582479)) (lf 1712329) (lf 3227975) (lf 918821190637289502))) (node (node (node (lf 1171591) (lf 8412670159695316156468) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 828744801116946454) (lf 3959857203) (lf 3959857203)) (lf 12913148743045081579550) (lf 9060679708)) (node (node (lf 14026940557) (lf 1135009369001230394) (lf 14026940557) (lf 14026940557)) (node (lf 3557138461) (lf 140752253665318) (lf 3557138461) (lf 3557138461)) (lf 974931) (lf 963864884028997660)) (node (node (lf 50031738724379) (lf 693631314737446924) (lf 50031738724379) (lf 50031738724379)) (lf 5436416071) (lf 3383707) (lf 138546787237916)) (node (node (lf 10805829777) (lf 1153022669206519822) (lf 10805829777) (lf 10805829777)) (lf 12544308436063486623812) (lf 3424599) (lf 7822230229749414133804))) (node (node (node (lf 1384593) (lf 954875276826345526) (lf 1384593) (lf 1384593)) (node (lf 134702591025317) (lf 990883187821690906) (lf 134702591025317) (lf 134702591025317)) (lf 140752254009504) (lf 98964099989511)) (node (node (lf 46732801187861) (lf 8456454222) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705583) (lf 1153049059767681072) (lf 69823216705583) (lf 69823216705583)) (lf 8389566549) (lf 6845480988)) (node (node (lf 1946378261) (lf 828739303558807564) (lf 1946378261) (lf 1946378261)) (lf 14564335817) (lf 3277077) (lf 125351171489820)) (node (node (lf 56628540203047) (lf 5682272796012252938260) (lf 56628540203047) (lf 56628540203047)) (lf 52232775720983) (lf 3514795) (lf 7896161321232462676012)))) (node (node (node (node (lf 286731) (lf 102262634922030) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 828743701605318676) (lf 12416524453) (lf 12416524453)) (lf 66526426865689) (lf 3424633)) (node (node (lf 774698310208405636) (lf 918836584605384762) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279136297) (lf 990893083829141536) (lf 66524279136297) (lf 66524279136297)) (lf 13208400238163494748198) (lf 1026938369496236039)) (node (node (lf 963857191877664902) (lf 1135032458745249882) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4765294659) (lf 1153035866567475262) (lf 4765294659) (lf 4765294659)) (lf 7986798647) (lf 6040240156)) (node (node (lf 52228882915351) (lf 7010438366023221690382) (lf 52228882915351) (lf 52228882915351)) (lf 52232238784583) (lf 3260711) (lf 810734802801426462))) (node (node (node (lf 106501) (lf 1135006070465806388) (lf 106501) (lf 106501)) (node (lf 11611177100) (lf 6789122477532624715798) (lf 11611177100) (lf 11611177100)) (lf 139103053717709) (lf 3506559)) (node (node (lf 2214731789) (lf 963872582892437562) (lf 2214731789) (lf 2214731789)) (node (lf 483381) (lf 1153022670682914852) (lf 483381) (lf 483381)) (lf 7315693613) (lf 963857187447488540)) (node (node (lf 14563877015) (lf 5903624713299868942348) (lf 14563877015) (lf 14563877015)) (node (lf 8412670172895966150788) (lf 1153035867104346182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140754468896988) (lf 112156226453532)) (node (node (lf 105014032031895) (lf 720654012013346830) (lf 105014032031895) (lf 105014032031895)) (lf 6107619411) (lf 3457357) (lf 86869874950174))) (node (node (node (lf 204807) (lf 98964100300852) (lf 204807) (lf 204807)) (node (lf 12148170899) (lf 1153025968278323222) (lf 12148170899) (lf 12148170899)) (lf 17248788697) (lf 9060728860)) (node (node (lf 1543675923) (lf 9298113888429124780108) (lf 1543675923) (lf 1543675923)) (node (lf 4228341815) (lf 1153022671488221232) (lf 4228341815) (lf 4228341815)) (lf 2007251) (lf 94566053412892)) (node (node (lf 85231410240267290920763402) (lf 990879888347234316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5973286981) (lf 3260681) (lf 1026937269984591900)) (node (node (lf 12013854883) (lf 855762000834707470) (lf 12013854883) (lf 12013854883)) (lf 121510599237781) (lf 3277145) (lf 9297969755648862617644))) (node (node (node (lf 1646761) (lf 138546787237942) (lf 1646761) (lf 1646761)) (node (lf 1098979476296319140) (lf 990893083426488346) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 843875) (lf 98964502642695)) (node (node (lf 117110136283283) (lf 138546787582030) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216607263) (lf 1153029269094957112) (lf 69823216607263) (lf 69823216607263)) (lf 7852433461) (lf 98959670804508)) (node (node (lf 2214830093) (lf 990906276626694156) (lf 2214830093) (lf 2214830093)) (lf 6107553867) (lf 3227927) (lf 138546787434524)) (node (node (lf 11275657350) (lf 6789095454835348815892) (lf 11275657350) (lf 11275657350)) (lf 65427317907479) (lf 3457381) (lf 963864886311043116)))) (node (node (node (node (lf 1138821) (lf 138546787237934) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1153025968144105492) (lf 3154485291) (lf 3154485291)) (lf 14564384969) (lf 3219847)) (node (node (lf 43433863667727) (lf 102260621819962) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416614568) (lf 855771896439357472) (lf 12416614568) (lf 12416614568)) (lf 66527500754985) (lf 138546787434501)) (node (node (lf 2214797335) (lf 138546921832538) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 1044956072580546622) (lf 1613893) (lf 1613893)) (lf 13872496543863466164312) (lf 918836583665713180)) (node (node (lf 34636696838159) (lf 1153003977508569102) (lf 34636696838159) (lf 34636696838159)) (lf 12322848423588720623686) (lf 3473719) (lf 1134993975837900830))) (node (node (node (lf 1155205) (lf 9297996781644673400884) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 720658410059857942) (lf 34637770711055) (lf 34637770711055)) (lf 52232909938719) (lf 98964972404764)) (node (node (lf 5436088337) (lf 102261427224634) (lf 5436088337) (lf 5436088337)) (node (lf 3959857197) (lf 990888686185218086) (lf 3959857197) (lf 3959857197)) (lf 2105577) (lf 1134993975837704220)) (node (node (lf 12416458905) (lf 666609716973174796) (lf 12416458905) (lf 12416458905)) (node (lf 98530627489893313900199942) (lf 140750776680518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1720444884832141406) (lf 1135019264605519900)) (node (node (lf 855771900802187414) (lf 990883187016384526) (lf 855771900802187414) (lf 855771900802187414)) (lf 14295916739) (lf 3211601) (lf 86869875048478))) (node (node (node (lf 1253511) (lf 1026919679543509044) (lf 1253511) (lf 1253511)) (node (lf 3557187605) (lf 140747555454998) (lf 3557187605) (lf 3557187605)) (lf 17248788641) (lf 1026915281966759980)) (node (node (lf 10403094675) (lf 1135019264605732940) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 1153029268558086192) (lf 4228309039) (lf 4228309039)) (lf 1728691) (lf 3624255516)) (node (node (lf 86871821664394) (lf 990883186882166796) (lf 86871821664394) (lf 86871821664394)) (lf 7047159881) (lf 3162383) (lf 117653784674332)) (node (node (lf 88253503491431971867082756) (lf 1153030365788028942) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8117540287063797563540) (lf 3440987) (lf 918828887218683948))) (node (node (node (lf 2885787659) (lf 1135024762163740726) (lf 2885787659) (lf 2885787659)) (node (lf 1098979476296204436) (lf 855768597904474138) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 107598678076773038304280644) (lf 102263641718842)) (node (node (lf 954862087049461892) (lf 1026937271326900308) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564830) (lf 1153035866164822072) (lf 1564830) (lf 1564830)) (lf 16443547861) (lf 954862082686615580)) (node (node (lf 18144022454295) (lf 120955675066380) (lf 18144022454295) (lf 18144022454295)) (lf 59928820162573) (lf 3195163) (lf 138546921832476)) (node (node (lf 3825541159) (lf 693635712783958036) (lf 3825541159) (lf 3825541159)) (lf 119311441649815) (lf 3457383) (lf 1135001672419688492)))) (node (node (node (node (lf 1597575) (lf 1135032458745249838) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 140747421237268) (lf 24741897609229) (lf 24741897609229)) (lf 12765696389844703002698) (lf 3441021)) (node (node (lf 711647915559436422) (lf 1135009369000886330) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716906541208) (lf 882793494203629600) (lf 101716906541208) (lf 101716906541208)) (lf 128108407095464) (lf 8926511224)) (node (node (lf 3825410069) (lf 138546921832568) (lf 3825410069) (lf 3825410069)) (node (lf 112713432342723) (lf 7969930296323065118788) (lf 112713432342723) (lf 112713432342723)) (lf 1024123) (lf 1026922976333217820)) (node (node (lf 86441664369572614550798350) (lf 990876589946519566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12396576851988690042896) (lf 3227973) (lf 837756398149779486))) (node (node (node (lf 122887) (lf 918833288486420532) (lf 122887) (lf 122887)) (node (lf 11879686289) (lf 6789194535126662774806) (lf 11879686289) (lf 11879686289)) (lf 69825364418639) (lf 9060335644)) (node (node (lf 11879456911) (lf 9298185936127558189114) (lf 11879456911) (lf 11879456911)) (node (lf 1024053) (lf 8560118003799113007142) (lf 1024053) (lf 1024053)) (lf 1712305) (lf 837764092583575580)) (node (node (lf 1269787) (lf 5903651734897633214476) (lf 1269787) (lf 1269787)) (node (lf 109964519030918) (lf 140751447769168) (lf 109964519030918) (lf 109964519030918)) (lf 14093884496544902398014) (lf 6040436764)) (node (node (lf 1318945) (lf 1153018271159943182) (lf 1318945) (lf 1318945)) (lf 1744981) (lf 3375445) (lf 1134993975972691998))) (node (node (node (lf 1253509) (lf 102260621656118) (lf 1253509) (lf 1253509)) (node (lf 101716973740197) (lf 7969714100451206758426) (lf 101716973740197) (lf 101716973740197)) (lf 17248690337) (lf 1135001673158066220)) (node (node (lf 12013723795) (lf 116556688949326) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 120958090985520) (lf 8523341871) (lf 8523341871)) (lf 8121131109) (lf 116553870065692)) (node (node (lf 18143888236565) (lf 7305739392490930634764) (lf 18143888236565) (lf 18143888236565)) (lf 15638012103) (lf 3326223) (lf 125351037190172)) (node (node (lf 99517413531813) (lf 120955809284110) (lf 99517413531813) (lf 99517413531813)) (lf 9003002018649834291348) (lf 3162463) (lf 963864884029276204))) (node (node (node (lf 10403029131) (lf 1135032458745249846) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 140752253567002) (lf 34638307581975) (lf 34638307581975)) (lf 128108474179749) (lf 102263642062906)) (node (node (lf 84022336846697872777953286) (lf 1135023662652391508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228325425) (lf 140749837156408) (lf 4228325425) (lf 4228325425)) (lf 8523817079) (lf 98964099989532)) (node (node (lf 18144022421519) (lf 5534689832924518449166) (lf 18144022421519) (lf 18144022421519)) (lf 121510062301381) (lf 3522847) (lf 9297933719155262193694)) (node (node (lf 3825606697) (lf 7969714097152671875092) (lf 3825606697) (lf 3825606697)) (lf 1108004270019068102) (lf 3482023) (lf 5234933806))))) (node (node (node (node (node (lf 155655) (lf 138546787041326) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 7674674278363839266836) (lf 12416524455) (lf 12416524455)) (lf 1777753) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 8456699958) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772813353) (lf 7010591498306157215776) (lf 31339772813353) (lf 31339772813353)) (lf 134155788124324) (lf 1026937269984591879)) (node (node (lf 711652314142883974) (lf 9298185951520720978006) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 401441) (lf 891817186132803646) (lf 401441) (lf 401441)) (lf 8523800663) (lf 5234933788)) (node (node (lf 52231030448159) (lf 5682272792713718054926) (lf 52231030448159) (lf 52231030448159)) (lf 114362968211596) (lf 3195173) (lf 810734800385507358))) (node (node (node (lf 1597587) (lf 138546921832494) (lf 1597587) (lf 1597587)) (node (lf 11812577444) (lf 990876590483390486) (lf 11812577444) (lf 11812577444)) (lf 14832804045) (lf 3408255)) (node (node (lf 2214731791) (lf 9298113878533520130106) (lf 2214731791) (lf 2214731791)) (node (lf 12752216218) (lf 140752253616160) (lf 12752216218) (lf 12752216218)) (lf 13355992207900459745322) (lf 86865042718748)) (node (node (lf 10268893333) (lf 990869992742436876) (lf 10268893333) (lf 10268893333)) (node (lf 7822338331541218279556) (lf 7969930297422576746566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1711436586065756268) (lf 112155421147164)) (node (node (lf 105014166282391) (lf 7231844330904412749838) (lf 105014166282391) (lf 105014166282391)) (lf 1712273) (lf 3260743) (lf 918821193455861790))) (node (node (node (lf 1237127) (lf 954862085102796852) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 1153022669743390742) (lf 3959873587) (lf 3959873587)) (lf 12913288357382577569822) (lf 138547525812252)) (node (node (lf 11879587985) (lf 102263038083130) (lf 11879587985) (lf 11879587985)) (node (lf 8389042221) (lf 7969822198936891752496) (lf 8389042221) (lf 8389042221)) (lf 679987) (lf 94564040146972)) (node (node (lf 50029859659795) (lf 1153006176397639692) (lf 50029859659795) (lf 50029859659795)) (lf 5973286983) (lf 3178761) (lf 8456355868)) (node (node (lf 88521290481808) (lf 7305766415188206534670) (lf 88521290481808) (lf 88521290481808)) (lf 12544308436063486623764) (lf 3178841) (lf 810742496966901804))) (node (node (node (lf 1646737) (lf 112156226453558) (lf 1646737) (lf 1646737)) (node (lf 134702591025301) (lf 990888685379911706) (lf 134702591025301) (lf 134702591025301)) (lf 140751985574048) (lf 1135006071070359604)) (node (node (lf 83417800140907063963435012) (lf 1135032458745249870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705567) (lf 990896383974686776) (lf 69823216705567) (lf 69823216705567)) (lf 8389566517) (lf 8053440540)) (node (node (lf 1946378253) (lf 1153022669072302092) (lf 1946378253) (lf 1946378253)) (lf 15638143177) (lf 3326229) (lf 125352379449372)) (node (node (lf 88858040197222780681601030) (lf 5903633724897170210836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 48934106488855) (lf 3375461) (lf 954857685043019820)))) (node (node (node (node (lf 548875) (lf 1135009369000722478) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 1153022669609173012) (lf 15637749925) (lf 15637749925)) (lf 12691760790363645214744) (lf 3449251)) (node (node (lf 918813498284261508) (lf 9298077849736501100602) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279136281) (lf 828750298675085344) (lf 66524279136281) (lf 66524279136281)) (lf 1908841) (lf 138547525812314)) (node (node (lf 963857191810515078) (lf 138546787434586) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13356277955) (lf 972881979425620030) (lf 13356277955) (lf 13356277955)) (lf 7986667575) (lf 8053506076)) (node (node (lf 34636696870927) (lf 7231799294908138962958) (lf 34636696870927) (lf 34636696870927)) (lf 44535523106831) (lf 3457327) (lf 954849988058726430))) (node (node (node (lf 172037) (lf 98964502659124) (lf 172037) (lf 172037)) (node (lf 34637904994343) (lf 7010483406417541988374) (lf 34637904994343) (lf 34637904994343)) (lf 138553297895628) (lf 86870478536732)) (node (node (lf 3288473613) (lf 9298122885732774887482) (lf 3288473613) (lf 3288473613)) (node (lf 483373) (lf 1153025969217847332) (lf 483373) (lf 483373)) (lf 8389501005) (lf 86867458637852)) (node (node (lf 10805780629) (lf 6789068428839538032652) (lf 10805780629) (lf 10805780629)) (node (lf 8412670172896167501956) (lf 8560262136579375169606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 17181941980) (lf 1026932871938015260)) (node (node (lf 105014032031887) (lf 1153009475066789902) (lf 105014032031887) (lf 105014032031887)) (lf 6107586627) (lf 3490125) (lf 9298113863140357341214))) (node (node (node (lf 598023) (lf 1135006070466101300) (lf 598023) (lf 598023)) (node (lf 12550824099) (lf 891795195900248086) (lf 12550824099) (lf 12550824099)) (lf 14832836769) (lf 837756401169678366)) (node (node (lf 1812111379) (lf 954875279644983372) (lf 1812111379) (lf 1812111379)) (node (lf 4228341807) (lf 990896383437815856) (lf 4228341807) (lf 4228341807)) (lf 2007219) (lf 1135001672419213340)) (node (node (lf 102815008776339) (lf 720652912501719052) (lf 102815008776339) (lf 102815008776339)) (lf 7047028805) (lf 3195149) (lf 116556286296092)) (node (node (lf 97867676287139) (lf 1153025967741452302) (lf 97867676287139) (lf 97867676287139)) (lf 121510330671253) (lf 3342681) (lf 810742499382820908))) (node (node (node (lf 7379454317793767374980) (lf 8456355894) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1098979476296319124) (lf 828747000140202010) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1876069) (lf 138547525812278)) (node (node (lf 117110136316053) (lf 8456699982) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564858) (lf 1153030368606601272) (lf 1564858) (lf 1564858)) (lf 16980549861) (lf 837768490630152220)) (node (node (lf 1946329101) (lf 1153035863212032012) (lf 1946329101) (lf 1946329101)) (lf 1679437) (lf 3277079) (lf 8456552476)) (node (node (lf 11208507526) (lf 7010456383720266088468) (lf 11208507526) (lf 11208507526)) (lf 103367511432038939215151174) (lf 3506533) (lf 94566053789740)))) (node (node (node (node (lf 1204357) (lf 8456355886) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 990906277163565076) (lf 3959791659) (lf 3959791659)) (lf 14564384921) (lf 3375485)) (node (node (lf 81604190059559036492267526) (lf 1026922976333381690) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416614552) (lf 1153025968949411872) (lf 12416614552) (lf 12416614552)) (lf 66527500738601) (lf 138546787434503)) (node (node (lf 3825410071) (lf 1135032458745413732) (lf 3825410071) (lf 3825410071)) (node (lf 55531042086981) (lf 140752253861950) (lf 55531042086981) (lf 55531042086981)) (lf 13872496543863466164280) (lf 102259816349724)) (node (node (lf 52228882882575) (lf 5903651735997144842254) (lf 52228882882575) (lf 52228882882575)) (lf 12322848423588720623630) (lf 3309881) (lf 7527109338470707314718))) (node (node (node (lf 1220741) (lf 837768495193604148) (lf 1220741) (lf 1220741)) (node (lf 11142112670088899674150) (lf 1153009475603660822) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 69825364451407) (lf 98965106622492)) (node (node (lf 5436219409) (lf 102262635184186) (lf 5436219409) (lf 5436219409)) (node (lf 3959857181) (lf 8560081975002093977638) (lf 3959857181) (lf 3959857181)) (lf 1908945) (lf 86869874556956)) (node (node (lf 14563942553) (lf 1153002877862707212) (lf 14563942553) (lf 14563942553)) (node (lf 98531217821735768226848774) (lf 8560262142076933308496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1720444884832141374) (lf 112158642372636)) (node (node (lf 855771900802187406) (lf 1153012773601722382) (lf 855771900802187406) (lf 855771900802187406)) (lf 14295916691) (lf 3244369) (lf 9298185920734395400222))) (node (node (node (lf 1384583) (lf 1135006070466347060) (lf 1384583) (lf 1384583)) (node (lf 3825639445) (lf 6789122479731647971354) (lf 3825639445) (lf 3825639445)) (lf 17248755921) (lf 94566926303276)) (node (node (lf 12013707411) (lf 1135019264605880396) (lf 12013707411) (lf 12013707411)) (node (lf 4228309023) (lf 1153030368069730352) (lf 4228309023) (lf 4228309023)) (lf 135256306499762) (lf 102258474074140)) (node (node (lf 102265185853586) (lf 990888684440387596) (lf 102265185853586) (lf 102265185853586)) (lf 13490512069) (lf 3211535) (lf 117655797940252)) (node (node (lf 88255274414894044227608580) (lf 990906276760911886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9003002018649834406036) (lf 3473755) (lf 7822338316140471222316))) (node (node (node (lf 1812062219) (lf 8053801014) (lf 1812062219) (lf 1812062219)) (node (lf 34638441930791) (lf 1153025968546758682) (lf 34638441930791) (lf 34638441930791)) (lf 107598678076773038304280612) (lf 954865384644313146)) (node (node (lf 954862087250813060) (lf 9298185950421209350228) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 516153) (lf 1153040264211398712) (lf 516153) (lf 516153)) (lf 16443547829) (lf 98962086723612)) (node (node (lf 18144022454287) (lf 1044956069225103372) (lf 18144022454287) (lf 18144022454287)) (lf 12249124497688531386436) (lf 3244315) (lf 6641602572536254922782)) (node (node (lf 7046766631) (lf 1153006176934510612) (lf 7046766631) (lf 7046766631)) (lf 135804250415255) (lf 3359083) (lf 1135001672419835948)))) (node (node (node (node (lf 1204363) (lf 138546787434542) (lf 1204363) (lf 1204363)) (node (lf 3288702989) (lf 5903651740395191353366) (lf 3288702989) (lf 3288702989)) (lf 12765696389844703002650) (lf 3473789)) (node (node (lf 79174434898054) (lf 102263037739066) (lf 79174434898054) (lf 79174434898054)) (node (lf 1531963) (lf 7969930276531855818784) (lf 1531963) (lf 1531963)) (lf 893027) (lf 138547391611004)) (node (node (lf 5972893717) (lf 140749300326448) (lf 5972893717) (lf 5972893717)) (node (lf 117111747289283) (lf 8560226106682844512324) (lf 117111747289283) (lf 117111747289283)) (lf 1040507) (lf 102261426962460)) (node (node (lf 88521357615255) (lf 693632414249074702) (lf 88521357615255) (lf 88521357615255)) (lf 1513254010252492816) (lf 3260741) (lf 8412553054010376405022))) (node (node (node (lf 188423) (lf 98964100202548) (lf 188423) (lf 188423)) (node (lf 97318323159184) (lf 1153018271696814102) (lf 97318323159184) (lf 97318323159184)) (lf 52232641437727) (lf 117656804573212)) (node (node (lf 14026940559) (lf 102262635282490) (lf 14026940559) (lf 14026940559)) (node (lf 368669) (lf 1153022670817132582) (lf 368669) (lf 368669)) (lf 140753059315888) (lf 918828887084204060)) (node (node (lf 32437673631771) (lf 6789095450437302304780) (lf 32437673631771) (lf 32437673631771)) (node (lf 963880284776317062) (lf 140751984640088) (lf 963880284776317062) (lf 963880284776317062)) (lf 2105597) (lf 125351037091868)) (node (node (lf 2214846493) (lf 7010591488410552565774) (lf 2214846493) (lf 2214846493)) (lf 48933972369429) (lf 3424597) (lf 1135001672419229740))) (node (node (node (lf 1384581) (lf 102262634922038) (lf 1384581) (lf 1384581)) (node (lf 101716973740181) (lf 990879889286758426) (lf 101716973740181) (lf 101716973740181)) (lf 140752254075088) (lf 98964972404782)) (node (node (lf 14161207443) (lf 1135024762163740750) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 1044956071641022512) (lf 8523341855) (lf 8523341855)) (lf 8121131093) (lf 117653515911196)) (node (node (lf 18143888236557) (lf 7674674273965792755724) (lf 18143888236557) (lf 18143888236557)) (lf 14027399365) (lf 3178773) (lf 8053800988)) (node (node (lf 125906229469349) (lf 140752253468686) (lf 125906229469349) (lf 125906229469349)) (lf 1761367) (lf 3277151) (lf 94564040425516))) (node (node (node (lf 10403045515) (lf 8053899318) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855654) (lf 140747823890458) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 134705543946405) (lf 1135009369739460666)) (node (node (lf 84023517438318590189256710) (lf 1135023662786642004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228325409) (lf 882809986878046270) (lf 4228325409) (lf 4228325409)) (lf 8121147495) (lf 1135006070465789980)) (node (node (lf 34636831121431) (lf 5682263785514463297550) (lf 34636831121431) (lf 34636831121431)) (lf 114912724033677) (lf 3178785) (lf 810734797969588254)) (node (node (lf 7046832169) (lf 990879888884105236) (lf 7046832169) (lf 7046832169)) (lf 972895731106496662) (lf 3359091) (lf 116553870131246))))) (node (node (node (node (node (lf 548871) (lf 8456159278) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 7969822183543728963604) (lf 15637749927) (lf 15637749927)) (lf 66526426882133) (lf 3375481)) (node (node (lf 81000833945388945089052676) (lf 138546921832502) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136309) (lf 7674674284960909033504) (lf 66524279136309) (lf 66524279136309)) (lf 13208400238713586335814) (lf 116556286296071)) (node (node (lf 7895918115861830975622) (lf 1135024762163871830) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825606689) (lf 990906279982137406) (lf 3825606689) (lf 3825606689)) (lf 8523800631) (lf 116553870131228)) (node (node (lf 17044242358287) (lf 5903633721598635327502) (lf 17044242358287) (lf 17044242358287)) (lf 120960239378572) (lf 3227941) (lf 810734802398773278))) (node (node (node (lf 1597603) (lf 98961281433652) (lf 1597603) (lf 1597603)) (node (lf 96768634421388) (lf 693636812295585814) (lf 96768634421388) (lf 96768634421388)) (lf 16980353237) (lf 3441023)) (node (node (lf 3288473615) (lf 954865384040333370) (lf 3288473615) (lf 3288473615)) (node (lf 12550815898) (lf 140748226543648) (lf 12550815898) (lf 12550815898)) (lf 8389501029) (lf 837756396002066460)) (node (node (lf 10805780631) (lf 1152999579327774732) (lf 10805780631) (lf 10805780631)) (node (lf 8412634141899923931268) (lf 990906280519008326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140754468896988) (lf 954875276826345500)) (node (node (lf 105014166282383) (lf 7674566188674247294990) (lf 105014166282383) (lf 105014166282383)) (lf 5839167571) (lf 3342663) (lf 954849988058923038))) (node (node (node (lf 1368199) (lf 954862085505450036) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 990896381692985366) (lf 12550840499) (lf 12550840499)) (lf 12913288357382309134366) (lf 8455946245)) (node (node (lf 14027071633) (lf 1135009369135480890) (lf 14027071633) (lf 14027071633)) (node (lf 8388976669) (lf 828759094768107568) (lf 8388976669) (lf 8388976669)) (lf 111830139851395718072385586) (lf 1026915279751708700)) (node (node (lf 50029859659787) (lf 6789122472035066576908) (lf 50029859659787) (lf 50029859659787)) (lf 7047028807) (lf 3211529) (lf 963886874261880860)) (node (node (lf 2885984291) (lf 7674701296663068655630) (lf 2885984291) (lf 2885984291)) (lf 12544308434414017740820) (lf 3211609) (lf 8412526040109193527340))) (node (node (node (lf 1384601) (lf 1135019264605519926) (lf 1384601) (lf 1384601)) (node (lf 134702322458773) (lf 1153018271965249562) (lf 134702322458773) (lf 134702322458773)) (lf 1153042465383121056) (lf 1135006071204577332)) (node (node (lf 83418980732527781374738436) (lf 138546787434574) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216672815) (lf 855785090578890808) (lf 69823216672815) (lf 69823216672815)) (lf 7852564565) (lf 138546786975772)) (node (node (lf 18143888187405) (lf 990896381021896716) (lf 18143888187405) (lf 18143888187405)) (lf 5302231115) (lf 3162391) (lf 1135032458745249820)) (node (node (lf 92370185240710) (lf 6789077440436839301140) (lf 92370185240710) (lf 92370185240710)) (lf 52232641470487) (lf 3391845) (lf 954857687056285740)))) (node (node (node (node (lf 286739) (lf 102263037575214) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 990896381558767636) (lf 12416589993) (lf 12416589993)) (lf 12691900403601495359512) (lf 3473785)) (node (node (lf 918828891447050372) (lf 954865381221711930) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120639541) (lf 1153022670414479392) (lf 8120639541) (lf 8120639541)) (lf 66527500755045) (lf 125352379449351)) (node (node (lf 1253401) (lf 8456552538) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 1153040264614051902) (lf 14161600707) (lf 14161600707)) (lf 66528440295513) (lf 138546787041308)) (node (node (lf 52228882915343) (lf 990874390923231246) (lf 52228882915343) (lf 52228882915343)) (lf 52232238784527) (lf 3408183) (lf 86867458834462))) (node (node (node (lf 303109) (lf 7527109350565335220276) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 7231844335302459260950) (lf 26941189316623) (lf 26941189316623)) (lf 52232909938767) (lf 8925855772)) (node (node (lf 5435957261) (lf 963872583295090746) (lf 5435957261) (lf 5435957261)) (node (lf 483357) (lf 140752253648932) (lf 483357) (lf 483357)) (lf 8389500973) (lf 1026907583170199580)) (node (node (lf 12416393365) (lf 7969660049559096819724) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 120959567380550) (lf 1630279) (lf 1630279)) (lf 16980541660) (lf 112157031759900)) (node (node (lf 105014031999119) (lf 1153011674090078222) (lf 105014031999119) (lf 105014031999119)) (lf 6107586579) (lf 3457359) (lf 963857190132301854))) (node (node (node (lf 79791760605869320014184452) (lf 98964502954036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 120956346155030) (lf 12550824083) (lf 12550824083)) (lf 17248788689) (lf 94566925844524)) (node (node (lf 1812127763) (lf 9298122895628379537484) (lf 1812127763) (lf 1812127763)) (node (lf 4228341791) (lf 1153025970023153712) (lf 4228341791) (lf 4228341791)) (lf 2023635) (lf 94566456066076)) (node (node (lf 102815008776331) (lf 1153009474932572172) (lf 102815008776331) (lf 102815008776331)) (lf 5973352521) (lf 3244301) (lf 1135023662652096540)) (node (node (lf 1351717) (lf 1153029266276384782) (lf 1351717) (lf 1351717)) (lf 134704470204565) (lf 3359067) (lf 1135001672419295276))) (node (node (node (lf 1006739467) (lf 116554273030198) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1153022670011826202) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 59930430971941) (lf 8926511158)) (node (node (lf 810731505810817156) (lf 138546921832526) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819316894) (lf 990906279579484216) (lf 12819316894) (lf 12819316894)) (lf 16980549845) (lf 918833285130780700)) (node (node (lf 10477894764999764770828) (lf 990910674673270796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 44535388921869) (lf 3293463) (lf 138546787581980)) (node (node (lf 1384489) (lf 7969687075554907602964) (lf 1384489) (lf 1384489)) (lf 119311441748119) (lf 3359079) (lf 1135001672419590188)))) (node (node (node (node (lf 1138823) (lf 138546787336238) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 120956211937300) (lf 3959808043) (lf 3959808043)) (lf 977398781112287384) (lf 3391869)) (node (node (lf 81605370651179753903570950) (lf 102261427126330) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716906541208) (lf 7674728328156437577760) (lf 101716906541208) (lf 101716906541208)) (lf 15638241481) (lf 138547525812326)) (node (node (lf 5972893719) (lf 1135032458879664228) (lf 5972893719) (lf 5972893719)) (node (lf 97926090784102505085681668) (lf 140750239809598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13872496543863466033208) (lf 954865381221548060)) (node (node (lf 52231030431767) (lf 7010456380421731205134) (lf 52231030431767) (lf 52231030431767)) (lf 1712209) (lf 3350935) (lf 837756397344473118))) (node (node (node (lf 1351813) (lf 7822338320538517733428) (lf 1351813) (lf 1351813)) (node (lf 3288719405) (lf 990883187553255446) (lf 3288719405) (lf 3288719405)) (lf 52232909873183) (lf 9060139036)) (node (node (lf 9731956877) (lf 1135009369000984634) (lf 9731956877) (lf 9731956877)) (node (lf 434221) (lf 1153018272770555942) (lf 434221) (lf 434221)) (lf 2105553) (lf 94561087356956)) (node (node (lf 14564139161) (lf 990874390789013516) (lf 14564139161) (lf 14564139161)) (node (lf 118210990497987) (lf 120960238469200) (lf 118210990497987) (lf 118210990497987)) (lf 14093884496544902398014) (lf 116553870327836)) (node (node (lf 855771900802154638) (lf 7674638246268285353998) (lf 855771900802154638) (lf 855771900802154638)) (lf 14430134467) (lf 3260753) (lf 1134993975838294046))) (node (node (node (lf 1646727) (lf 98964503199796) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 7010483408616565243930) (lf 31339638464533) (lf 31339638464533)) (lf 14564335777) (lf 94566926450732)) (node (node (lf 14161191059) (lf 1135019264740130892) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 1153035865627951152) (lf 8523341879) (lf 8523341879)) (lf 2007157) (lf 112155286683676)) (node (node (lf 102265185853578) (lf 1153018271025725452) (lf 102265185853578) (lf 102265185853578)) (lf 14027399367) (lf 3244303) (lf 1135024762163740700)) (node (node (lf 99517413499043) (lf 1153035863346249742) (lf 99517413499043) (lf 99517413499043)) (lf 9002984002601856041108) (lf 3490139) (lf 7896125292435443646508))) (node (node (node (lf 5033287691) (lf 138546787336246) (lf 5033287691) (lf 5033287691)) (node (lf 34638441930775) (lf 990906277566218266) (lf 34638441930775) (lf 34638441930775)) (lf 107598678076771388835266596) (lf 963872583899070522)) (node (node (lf 1237015) (lf 1135023662652244052) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 120958627856440) (lf 516145) (lf 516145)) (lf 16443416757) (lf 1026919677798285340)) (node (node (lf 34636831121435) (lf 140752253452300) (lf 34636831121435) (lf 34636831121435)) (lf 12249124497688531386380) (lf 3277083) (lf 774706002561171486)) (node (node (lf 3825541157) (lf 6789122476433113088020) (lf 3825541157) (lf 3825541157)) (lf 118211661586583) (lf 3457387) (lf 1135001672554086444)))) (node (node (node (node (lf 1335435) (lf 8456552494) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 6789095455934860443670) (lf 3020201997) (lf 3020201997)) (lf 12765696389844702937114) (lf 3506557)) (node (node (lf 86871083442310) (lf 7896161328929044070458) (lf 86871083442310) (lf 86871083442310)) (node (lf 3959840795) (lf 936836689732173856) (lf 3959840795) (lf 3959840795)) (lf 893003) (lf 138547525828732)) (node (node (lf 3825475609) (lf 140749300523056) (lf 3825475609) (lf 3825475609)) (node (lf 117111747322053) (lf 8560262135479863541828) (lf 117111747322053) (lf 117111747322053)) (lf 1007707) (lf 102262634922012)) (node (node (lf 88521357615247) (lf 6493974567954688507918) (lf 88521357615247) (lf 88521357615247)) (lf 1513254010118275088) (lf 3342661) (lf 9297996769550045495326))) (node (node (node (lf 319495) (lf 1135006070466002996) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 7010591492808599076886) (lf 1466419) (lf 1466419)) (lf 69825364418591) (lf 125353386082332)) (node (node (lf 10805715085) (lf 1135009369001082938) (lf 10805715085) (lf 10805715085)) (node (lf 1024045) (lf 990896382766727206) (lf 1024045) (lf 1024045)) (lf 974965) (lf 94563234840604)) (node (node (lf 50029859676187) (lf 7969687071156861091852) (lf 50029859676187) (lf 50029859676187)) (node (lf 117661167575174) (lf 17181671518) (lf 117661167575174) (lf 117661167575174)) (lf 3416479) (lf 6845743132)) (node (node (lf 10625473221738958618640) (lf 990893082621181966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 48933972254741) (lf 3473749) (lf 7527082324569524437036))) (node (node (node (lf 1646725) (lf 1135009369000722486) (lf 1646725) (lf 1646725)) (node (lf 99517816152213) (lf 720660609083113498) (lf 99517816152213) (lf 99517816152213)) (lf 120960776274080) (lf 138547525812270)) (node (node (lf 12013756563) (lf 117656200593486) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 140752253747248) (lf 34638576148527) (lf 34638576148527)) (lf 8121131061) (lf 6040174620)) (node (node (lf 2214830107) (lf 7969822179145682452492) (lf 2214830107) (lf 2214830107)) (lf 14564270277) (lf 3195157) (lf 138546787336220)) (node (node (lf 125906229502117) (lf 140747018584078) (lf 125906229502117) (lf 125906229502117)) (lf 52232775721031) (lf 3318163) (lf 94566053691436))) (node (node (node (lf 84671925944459) (lf 138546787434550) (lf 84671925944459) (lf 84671925944459)) (node (lf 93696104730989123407855638) (lf 7674638256163890004000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 134155989721284) (lf 102263507894330)) (node (node (lf 118207768879251) (lf 117655797973078) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259873) (lf 1153029269497610302) (lf 4228259873) (lf 4228259873)) (lf 8121147479) (lf 98964502642716)) (node (node (lf 52229017165847) (lf 5903624714399380570126) (lf 52229017165847) (lf 52229017165847)) (lf 121510062301325) (lf 3211553) (lf 6862999530218191224862)) (node (node (lf 7046897705) (lf 720657310548230164) (lf 7046897705) (lf 7046897705)) (lf 1108004270019068054) (lf 3391859) (lf 6040240174))))) (node (node (node (node (node (lf 155659) (lf 102259816349742) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 990893083023835156) (lf 11879653541) (lf 11879653541)) (lf 66526426865737) (lf 3408249)) (node (node (lf 112711552835723) (lf 918836583800078394) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 7969822190140798730272) (lf 8120639543) (lf 8120639543)) (lf 13208400238713586335782) (lf 116557159055444)) (node (node (lf 963853893275631750) (lf 1135024762298269782) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 936853182406590526) (lf 1597507) (lf 1597507)) (lf 7986798679) (lf 117653515976732)) (node (node (lf 34636696870935) (lf 6789077437138304417806) (lf 34636696870935) (lf 34636696870935)) (lf 120960037978252) (lf 3227943) (lf 9297969747952281223198))) (node (node (node (lf 7158066364012550996100) (lf 98962086740020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11812577420) (lf 1153006177068728342) (lf 11812577420) (lf 11812577420)) (lf 16980353229) (lf 3473791)) (node (node (lf 5435957263) (lf 963872580879171642) (lf 5435957263) (lf 5435957263)) (node (lf 104466155454618) (lf 990888686051000356) (lf 104466155454618) (lf 104466155454618)) (lf 7315693645) (lf 86866653331484)) (node (node (lf 12416393367) (lf 5682263784414951669772) (lf 12416393367) (lf 12416393367)) (node (lf 8412670170696942895236) (lf 8560226107782356140102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17181942004) (lf 963882476215304220)) (node (node (lf 87421577519247) (lf 990879888481452046) (lf 87421577519247) (lf 87421577519247)) (lf 6107603027) (lf 3375437) (lf 1134993975838097438))) (node (node (node (lf 1630343) (lf 9298122882434240004148) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 855766398881218582) (lf 12148170915) (lf 12148170915)) (lf 14832836817) (lf 8455946247)) (node (node (lf 1204243) (lf 1135019264605536332) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8560118009296671146032) (lf 1564735) (lf 1564735)) (lf 2023669) (lf 94564845453340)) (node (node (lf 50031738740763) (lf 7969714092754625363980) (lf 50031738740763) (lf 50031738740763)) (lf 5436416069) (lf 3227913) (lf 116554273030172)) (node (node (lf 11208532131) (lf 990896381156114446) (lf 11208532131) (lf 11208532131)) (lf 121510330785941) (lf 3227993) (lf 810742498980167724))) (node (node (node (lf 1646745) (lf 8053702710) (lf 1646745) (lf 1646745)) (node (lf 828761849185206420) (lf 7010591495007622332442) (lf 828761849185206420) (lf 828761849185206420)) (lf 827491) (lf 98964502642693)) (node (node (lf 83418980840614172431630340) (lf 8456552526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823216672799) (lf 1153025970560024632) (lf 69823216672799) (lf 69823216672799)) (lf 7852564533) (lf 8456093724)) (node (node (lf 2214830101) (lf 1153025967607234572) (lf 2214830101) (lf 2214830101)) (lf 6107537483) (lf 3211543) (lf 125352782102556)) (node (node (lf 92370185240710) (lf 5903651739295679725588) (lf 92370185240710) (lf 92370185240710)) (lf 52232641372183) (lf 3424613) (lf 963864884297777196)))) (node (node (node (node (lf 548883) (lf 8053702702) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 855765299369590804) (lf 15637881001) (lf 15637881001)) (lf 14564384981) (lf 3187075)) (node (node (lf 918828891648401540) (lf 963872580610670650) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 94300641405253634983526424) (lf 990896382364074016) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 66527500755017) (lf 1135032459483644004)) (node (node (lf 1677910037) (lf 138546787582042) (lf 1677910037) (lf 1677910037)) (node (lf 115462010077379) (lf 120959030509630) (lf 115462010077379) (lf 115462010077379)) (lf 66527500640313) (lf 8456159260)) (node (node (lf 52231030431771) (lf 675618015739559950) (lf 52231030431771) (lf 52231030431771)) (lf 52232104501263) (lf 3424567) (lf 86869472100382))) (node (node (node (lf 565253) (lf 837768492777685044) (lf 565253) (lf 565253)) (node (lf 34637904994319) (lf 990879889018322966) (lf 34637904994319) (lf 34637904994319)) (lf 69825364451415) (lf 9060073500)) (node (node (lf 3288604689) (lf 1026922976333479994) (lf 3288604689) (lf 3288604689)) (node (lf 1024059) (lf 6789194543922755797030) (lf 1024059) (lf 1024059)) (lf 7315497005) (lf 86869471903772)) (node (node (lf 14563877013) (lf 990873291277369356) (lf 14563877013) (lf 14563877013)) (node (lf 56630687948871) (lf 140752253927494) (lf 56630687948871) (lf 56630687948871)) (lf 69826975096895) (lf 112158239719452)) (node (node (lf 720663361889681550) (lf 7305658328797149446158) (lf 720663361889681550) (lf 720663361889681550)) (lf 14430150867) (lf 3178833) (lf 1134993975838195742))) (node (node (node (lf 1187975) (lf 1026919679140855860) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 140752253534230) (lf 1482805) (lf 1482805)) (lf 14832771233) (lf 810742499852582956)) (node (node (lf 10134659219) (lf 1135019264605634636) (lf 10134659219) (lf 10134659219)) (node (lf 8523341883) (lf 990899681972748336) (lf 8523341883) (lf 8523341883)) (lf 2023603) (lf 98959536537628)) (node (node (lf 837756402512576650) (lf 7231862344203410636812) (lf 837756402512576650) (lf 837756402512576650)) (lf 7047094345) (lf 3326221) (lf 116556688949276)) (node (node (lf 55528894341157) (lf 990900779202691086) (lf 55528894341157) (lf 55528894341157)) (lf 9003002018649834406084) (lf 3391835) (lf 9297996777246626889772))) (node (node (node (lf 1812045835) (lf 1135023662652096566) (lf 1812045835) (lf 1812045835)) (node (lf 1098977826827436180) (lf 990896381961420826) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 57731139018789) (lf 918836587625283642)) (node (node (lf 954846693886673028) (lf 1135023662652145748) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819316894) (lf 936849883871707192) (lf 12819316894) (lf 12819316894)) (lf 16980549813) (lf 98961281417244)) (node (node (lf 1302559) (lf 1153040261258608652) (lf 1302559) (lf 1302559)) (lf 44535388872717) (lf 3326231) (lf 8456699932)) (node (node (lf 3288670247) (lf 990876590349172756) (lf 3288670247) (lf 3288670247)) (lf 135804250415303) (lf 3424615) (lf 9298185928430976794668)))) (node (node (node (node (lf 1204359) (lf 8456454190) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 140752253517844) (lf 1417261) (lf 1417261)) (lf 52232909905947) (lf 3416479)) (node (node (lf 81605370723245044590043142) (lf 102262635085882) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12416516248) (lf 7969876233336327274528) (lf 12416516248) (lf 12416516248)) (lf 15638241449) (lf 138547525812344)) (node (node (lf 2214797333) (lf 138546921832550) (lf 2214797333) (lf 2214797333)) (node (lf 97926681115941660810297348) (lf 1153049060707205182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13872496543862660726840) (lf 102260621656092)) (node (node (lf 52231030431759) (lf 7231817309306648477710) (lf 52231030431759) (lf 52231030431759)) (lf 12396576851988690042896) (lf 3547567) (lf 7822257243650597011486))) (node (node (node (lf 1613957) (lf 918833288083767348) (lf 1613957) (lf 1613957)) (node (lf 11879686313) (lf 1153012774138593302) (lf 11879686313) (lf 11879686313)) (lf 69825364451359) (lf 102263507337244)) (node (node (lf 10805715087) (lf 102263037837370) (lf 10805715087) (lf 10805715087)) (node (lf 434205) (lf 990893084231794726) (lf 434205) (lf 434205)) (lf 2105521) (lf 810742494416699420)) (node (node (lf 7969822190145161576596) (lf 1153003977374351372) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 963880284776317062) (lf 1044956073788506192) (lf 963880284776317062) (lf 963880284776317062)) (lf 1720444884831944766) (lf 117653516173340)) (node (node (lf 855771350710796430) (lf 990888684574605326) (lf 855771350710796430) (lf 855771350710796430)) (lf 14430134419) (lf 3342673) (lf 1134993975838441502))) (node (node (node (lf 1187973) (lf 1135006070600597556) (lf 1187973) (lf 1187973)) (node (lf 3557072917) (lf 7231844337501482516506) (lf 3557072917) (lf 3557072917)) (lf 17248755873) (lf 1135001673023848492)) (node (node (lf 10403111059) (lf 1135023662652096590) (lf 10403111059) (lf 10403111059)) (node (lf 4228243487) (lf 1153040263674527792) (lf 4228243487) (lf 4228243487)) (lf 8389599349) (lf 5234868252)) (node (node (lf 102264984453258) (lf 7231952416195958210572) (lf 102264984453258) (lf 102264984453258)) (lf 14564270279) (lf 3260687) (lf 117656200593436)) (node (node (lf 125905692565667) (lf 1153040261392826382) (lf 125905692565667) (lf 125905692565667)) (lf 9003002017000365523092) (lf 3539291) (lf 954857684640317484))) (node (node (node (lf 9597722763) (lf 8456454198) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 120956614590490) (lf 31339772698647) (lf 31339772698647)) (lf 134705812644037) (lf 102263641817146)) (node (node (lf 47832447049751) (lf 116556689096788) (lf 47832447049751) (lf 47832447049751)) (node (lf 516129) (lf 140752253812792) (lf 516129) (lf 516129)) (lf 2023543) (lf 98962892029980)) (node (node (lf 52229017165851) (lf 140746884366348) (lf 52229017165851) (lf 52229017165851)) (lf 12249124496039062568972) (lf 3391773) (lf 7822194193255813709854)) (node (node (lf 7046766629) (lf 7010483405318030360596) (lf 7046766629) (lf 7046766629)) (lf 135804116066455) (lf 3285391) (lf 102258474139694)))) (node (node (node (node (lf 1597579) (lf 138546787581998) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 7010456384819777716246) (lf 97318390243469) (lf 97318390243469)) (lf 12765696388194831515674) (lf 3359103)) (node (node (lf 86871016292486) (lf 954865381624414266) (lf 86871016292486) (lf 86871016292486)) (node (lf 12752216242) (lf 972865486751203360) (lf 12752216242) (lf 12752216242)) (lf 892971) (lf 774706000279355420)) (node (node (lf 5972959257) (lf 140749837197368) (lf 5972959257) (lf 5972959257)) (node (lf 125908377215173) (lf 140752253911108) (lf 125908377215173) (lf 125908377215173)) (lf 1007675) (lf 1135009369000722460)) (node (node (lf 105014166282395) (lf 6789122473134578204686) (lf 105014166282395) (lf 105014166282395)) (lf 1712333) (lf 3162439) (lf 837756400565698590))) (node (node (node (lf 581639) (lf 954862083089530932) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 990893083158052886) (lf 3691421747) (lf 3691421747)) (lf 69825364353055) (lf 9060532252)) (node (node (lf 11879456909) (lf 102263037935674) (lf 11879456909) (lf 11879456909)) (node (lf 1024029) (lf 1153025969352065062) (lf 1024029) (lf 1024029)) (lf 958547) (lf 954857684640038940)) (node (node (lf 50029725442067) (lf 990876589812301836) (lf 50029725442067) (lf 50029725442067)) (lf 4899528773) (lf 3514795) (lf 8053702684)) (node (node (lf 10805829785) (lf 828740403070435342) (lf 10805829785) (lf 10805829785)) (lf 64327403610133) (lf 3490133) (lf 810742496161595436))) (node (node (node (lf 1253521) (lf 102263037575222) (lf 1253521) (lf 1253521)) (node (lf 101716973625493) (lf 1153009475872096282) (lf 101716973625493) (lf 101716973625493)) (lf 140752254075040) (lf 954862082686615559)) (node (node (lf 1220629) (lf 138546787336270) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 140749300285488) (lf 69823216705591) (lf 69823216705591)) (lf 8389566565) (lf 125351036829724)) (node (node (lf 15944730714125) (lf 990893082486964236) (lf 15944730714125) (lf 15944730714125)) (lf 15638012101) (lf 3227925) (lf 8456454172)) (node (node (lf 8412526037914533249156) (lf 1153049057485979662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 65427317923927) (lf 3342687) (lf 1135001672419491884))) (node (node (node (lf 1155085) (lf 8456552502) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 792721501656055840) (lf 1515577) (lf 1515577)) (lf 134155989721252) (lf 102263642112058)) (node (node (lf 118208171548823) (lf 1135024762163773526) (lf 118208171548823) (lf 118208171548823)) (node (lf 466993) (lf 7674737351848366751806) (lf 466993) (lf 466993)) (lf 8121147447) (lf 102258474139676)) (node (node (lf 34636831121423) (lf 990873291411587086) (lf 34636831121423) (lf 34636831121423)) (lf 121509793800333) (lf 3244321) (lf 810734799580200990)) (node (node (lf 11342766245) (lf 1153009475469443092) (lf 11342766245) (lf 11342766245)) (lf 1108004270018969750) (lf 3473779) (lf 125351036895278))))))
set_option maxRecDepth 524288 in
private def p17176 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x103c27883ce97ab01ec04c4bd38b7e17aa5e8c4ab0a452f3e278832108f92f3626b8bcb89562ee45bf8522977702ec04e4bb987522ed61b38418969f0da420c4b45878218862dd85d08c3f035c0814617862611c2308c0b90139183e10884a28c170c2c19b4609880a1442301c3671689180601f8bb88bff082414a43d98a320f622a4c12b0a9117e6283861e8bef10cc5a7448788d2121a2f6c03b1769179628d8bba8a6b146c29a447188ce11c2071c02b01c51216234848483a300b40e84315805e0c5218bc02f062d020e0148082810b00a404240fb807603ea07cc03b01f1039e01580e6812700e404940958072025204bc039012d078e01e81e283a700b40e940e580560392198c03f06610cce01f83328aef185c2bb45e18c2e17922a2c6210a8916d631085ec8b3717dc2cd45898bee16222abc5f70aad168e2fb85b48b4317dc2d145998c0616622c3c6030b0d15a630185688abf180c2af45978c0616822bcc5970af116fe2f085be8b5717842d544a38bf2128a2f3c60b0c1116ee30585ba8bbf182c2f345958b2a177a2cec5950b39172e2ca85ca8b6f16542db45a58b2a16922b8c6110ae1176630785d8898b180426245fb8bfe13122a2c5fb098901362a2804c8a87150c0264b798626129c272837700fe08a40e684748a47146429145398a3614e220ec51d0839108628e84208833147420c441b8a3a106a20fc51d083d11ce233847288eb119c23a4b7180862de20ffc04703fd2da60198b6896d708145b841e780662daa022c04503cd07ae02281ea8673011c19c4337808e0cda19ec047067907a602281e8811b00c4046408b8062022a078c03301e103be01980ee81db00cc076409b8082026a04fc041013d2d660198b58820b010c08241078086041a085c043021504260218108813b010404e409980820262047c031011d040e021810281e700cc07941df806a077a192c03706490c8e01b8322865300dc1944327806e0c9a195c03706552ee6059834117710ed61da83b7004d2f2602383fa978f272c1168abe960f29940ad895496070ebc1ea4a5782b2059449f4a2d93922c1c1c58b029347268c516818514ad2f1652d8a2f030a269a5e1c015002e05425e0c4690a1207842434bbf86d22d125dec9ff129a057c52f4bbb875210bc20d45ad8bf216b211ac42f0a6108ce11a8211046517a62fc85e88a8f180c2a3804c97730e6c2c2c58500992ede093806a8b87170c2b2c60f0ac917f630b85fd098915fe0de857f0ad11576308855c976b032407d4b798252040a2a5cb790a952ece1d1806a9763212c219883c975f09f4312858f8c16163a3e4c2b705761f222e3c6030b8d2eb62bd85518c1e15425d5c5c70aff180c2bf4b5397562d4c47f4bab885e10e446f4ba9859e0b5442e45b18b622e9e308854a974b04cc061806a974703140354271809a09c42e445858b0a151a5c7c5c70b0b180c2d941558c0616120a9c1550036054a5a9c43311b50f665a284e1093a148a1e8c3d109920f62186c30d06160f3a2e0c60b0b8116462c885f18bf217c25a1c52709960a7a244c4690911187e19784848c2b173c30f45f581020c4c1bb45dd86be01aa2e6c2710099164e2ee85928a83103c5d143ff8df20ffc15f885287ff21245c783ff0c2a109c2128b430df220dc42185cd06ce15042d385e316b6213c253831306ee02045a987c6894717d42514615971e0ffc59e453d8a7a18525a1c51d084e109441b884306ce2d0a5c4c51d06ce12ac5c44ba3875e0ff25d0c4cb09a20f4a5c9c6210b992e3e29d8b9310a5187e28e8b8f083514de28d85368a6b141429a45cf8a32187c31185410a7a184c2e7841d0836127425f8522973f035c0a84b9d87620ecc01343ff90922154219883a87f70ffc26683fa8a67146c28282e50a652e6e28d852316fa17ce28d85010a6517562a085f3094514fe29f85d4973312ac5cbc4330a3612f429186130a82173430f8b4e897b10cc1b4851b097a12fc2988b5708312e5630b85ce97270afc37c4b5796ae173a5c8c02302a117be2f78624971f13042984b8d8a0610e429845a98bf216a25c5c4270a552e26311853d0b9e187c2a086130a4612fc20c4b878a3614ca5c2ca93142205944b34b7d96fa187a5c1c51b04222e0a2f7c60b0bdd1226197848897070b6411a85390b1608ca298c51b0a612e0621284ed0a492dfe2e68b7d8c42184a2c5c58b0bf2189a2a4c03101aa03b2138c5f70a9107fe1858338838f00d40ff81c703bd099e13384cb04e10796022820103c92dee2ae8b798c2215f206ac0d501a6134a5bbc245053d2dd626784d107f12dce019812d00d52dc61ac833a96df0d4c1aa83808677011419d4b6d808a080c0354b6b81a203b25b4c0d1025a03b219dc1e7004a0cea5b3c13103852d96023835900d52d8e1118089806202222c1c6110b052d860ff8045038e079a5afc045040207a22cfc60f0b3d2d761148223054a01e405f808a96b713ac29342e78a361414173853896b3033c0784b578a7a188a1bac36506e92d56122826e96a7119c18984e506ee11d403f81cd04512d462b486030aa92d3e28d83690a62130420c4b4d83ba2d2e19084829693146c2e7853d0c4614c2149c5510c1e16ba148c29300ca0a425a3c4dd051a14525a2c51d16870e9c20c4b418c42187a59fc4ed0a59) (q (ReplayFast.packedGroup 6 0x277a001c265130200fc4e8812707e2275c1ed803d13660ef4001865f000a11ac0e389ad04aa0a544e04003877a0f6c00180490096093c07385638ac6172c2054265862e00fc4e8812707e2275c06c803d13662d64132826309e626b44e08379139a166c4ef82050931166e287846f0d190de61858326862f00fc4e8812707e2275c1ed803d136601a41ac835506a62d8402289df139a26b4010846f000a0ef44c08c8708c5001600280490096102c18b859b0b91049e01e89b3007e27445b589df0d12275c093806700d20d4c08389cd019e26041de86850a1e0a5c4e041278d12275c01f89d1007a26cc5b589df0d06041c0928123024e26044e0850f0d0a0ef44e689db06160c8c1bc84628d07036401180cf130211ec2798327139a0ef434286830a1e11bc4e08261135911ee06c803d13660a544e0850f0d0a19841de8255139a26b423d83268d1300fc4e8812909030d5c20a40d9807e274406c83f582520fc41ab81e5820e008c19b4103807a26cc01f89d1008a00840e48305020d03660f289ab007a26cc01f89d10206008c01080d9008a0c1403483368207049401e89b3007e27440838103060a068c0e489cb008a080410189b905f227020f2c03f13a20794240830587ea0fdc26941e5807a26cc34481c903ca31a44e041e5860a07944dc46898402080c4dc83051381182e2be855d01c512064eb803d136600fc4e8860b139a2d845b589ad0902277c23786830d121014346433b80ce019419d46d1819e048c083424b84960a7a367c12f03cd16d605b8bd489db010c02081b6839f073c37286e70da20b5427685350c4616d436d86dd07522e54367813908420da436b44ed8b6a13b236ac2d50a6a0a1c35acc1d0c4916d636b86e70dc214040e786e50dba2e645cb8433187e1b5425284ad0b6a1b641cf84230dbe1ad457a840f08ba2f3c5a6820f02620a6261fc43317f52fde5fb860497d312942468be897ff0f541bf83d297df0ebc61f46cf854a09143674b7f85b630b25a5c50317fd17e623485f8967f2dfc20f42358a0608d2367c2b90d9d10a62148b3e96432c845f78b3a8dc713c45a545b599361b8a28fc2d5170d13b636d842f0db912160e786e488e316d424241cf8a7611c43698caf09d61b7c27686d917161b5418984a70dc632a423384ef0d9e132c64f86dd0a3a0e9c0e784750bc632842a241cf8c5a07340e78b5d0d6911c665784ef0d9e090428f84eb0dbe13b436c8b8b0daa0c4c25386e31952119c64f86dd074e15142f18cad08e132be29d8526995b12343704cab837e104c2314ca989f61b82653c4a30bf5317662e8b86994b17a42e94ca38b5617aa650c23f0da1327e64f86e50a762e0436c84db0dc5327e26b86e2993b0b543684c9b850e1b4264cc20f052d2fa631386250bd2179c2398513039a2fa264bc4cf04d1325626782a4992707741114c918a2617862f08606991f2d045c340fd8042006c07e8c66991b035464340db81b60364269400f801e001c1c58095066216962d28558991702dc0ce81c29913092c1524c87825603ba14ac12704060a5242fc029015a150a2cec021003a055a2b7c5a50add0b2e16c82cb05a2217a2a7c3150b3a153a006c0f9001a078a642c4c7099a0f4a641c135052d320606b8b7083eb07d4016803b0226173263fc3f1020d31f606880ee98f701e40454c7980da02540428c77974e154a629c0e318a603ea63ac3c901dd026603b80b5013131ce0bc811118de03342aa856901f5177601b85dc980310bc600484389ca139c26c884298e313d45ce83d494fb02940518a7c98df01cc04a499d8162029c4ce4c6d825a09ba635c06700d20a5a630c06118c131a6093829698cf0ed41fe4c658a0217cc2f7848498c7133c26883fc98c3017c14b460b86a6182a62fc5010be62f8c62ec5e70c49316662c852698b704bc0794c5989960a9262bc24d05493156092810898a715742b34c5180f20542627c07b02a131360c289a0986f129c61b4c4b86ce0dda624c0e10789311e27c853887b30f643118536988b035c0824c43850208fc13e4c4189f230b261fc4f509a530f6040837685d30ba429c4c3b89de149a61cc3a7083530de1898474986b07741374c3389fe135c618c2870a2930be5ab841c97c313cc5f04c2d8a462df429c461596921852615c123020530a612282a4984f077423f4c258a7e18a41734c238bde2f022c8c59104f5308612282a0983f173c29c4b4d89e22d3260ec5e70a29306e2a2861298330c2c1ea4c1789ae2f422ebc129021115e62bc85d6982b080c0f44c13875e0f4a608c131052d303e18d83ce981b09141354c0b824a040a1f5c3a507d530260ee8482893b12742914585848a134a1ccc5850731301e29f86290a71300627c8c00980b188c29e85229807129426f852297f313e45fc4c0189ae2ffe5a48419093a148c5fecb7d0a612fee1ec86230a612fe616d853897ef2d042984bf5880614425a2c4d9075210145a24bf3875e0f3a5f8c25b01d92fbe1de8a1897db2e5420c43eb880a0faa5f5c4d908e116d62da860497d309fc1344b4586262d125f3c209052d2f96093810297c713642468512813f01ec04f4617894e185a5a2cb450c052f860ee826897bf188c5ca860287b32e5429e83d897bb15942a14bdb89e211f25ecc4eb08f92f5e2118321075e) (ReplayFast.packedGroup 6 0x1fd415f8cff1a061dbc09c870f09c2187467887428c3b174429f85e70c3a3304601848b1a11342e1d38141083d3426025876690ef051c09d875e902f21dc16888169a0f057c4a44d0589160c4423e4d03857a0afc3664d01827233c267fc2b9057e1bf461487208b1306144ec41e383c616242b54cfd827230a267dc0cb01c5182e06581170c1533e602f81e497a70354078447597a611d23fac53b0fea33e415687709947328c6254cf98a762312304c4db0c1133de03c815699eb0504670460989fa18223d8c1410f6133ce132859b036133361238ccc86bb0d741914cf1874e0da420f42ab855a0aac365435f9812012c1af8322986b13cc61a4cef856e215a649c18115051fd629d8c9310ae08ee15b877080cb019402f823a83330aec3fa40918376024421a8198992714ec64987f505761dc2649c53b104624644428911074e12dc6148139192624544768369083e245c2e985f1199126fe4df8a8b1452064c4cf49bf937e29040c0898699db294c5458189145133ae0968c7c99d30adc3c34ce782c2294a667c3690841214e667885305022202667c287199d33965b3806118211de615d877899c70aec3f64cdd89ca0c4c66e8ce1874e337a544ca691512056c4af4b798bd216a45bc4cdf86ce107a330c16702d224aa114c66100f208a266ecca508e9336e15d82b70f952e4600f8b9099b30ad4366406380c6019c0e14cd794d22a240ac8a0690ab281c534815f12bd20ae41588550502220a238c4710a25030e06181c290570a34143882a99ab0e9c20f4cd3808601040da4cd18a3a0e9c2fe4ccf851a20a214bc29704d9325e16d84370a712fb611a83a9085e2fb4311408d80f20232082c4c7192d033e0678104998313fc6604267806a016c0198059052e099a666c1d503950e8e1d18c7a991300846444ccb856e0ad435f459183c21644664c48d1781008600e802102a12ece1d08bb2998f0a1427f85128d13045c344428f82260a3a36ac4f90da932ee1a68cba935706144d5457f819a15fa638c11118e1003e053800e81fb016407e4c2b819e30aa65ec34319791ea602187a8935b029c4d649d7814e275a372c1150dc9098e0968262815304440544c79814231e25f1c4fb17c532861058ca0802703a400949df86be277a53ec0a714f92676059899c890f140424345ed821e17b2369c1cf0da5331629d8b80998704ac63e40038072000a1e6c0b5079930262798c0883ff0d4c0ff49bf82f205f44df48dd84922372660c2870a25158e08d8562997f10cc20e4543869a02cc2a140c18182023a650c35f194132f61ee8389066132ee1c68396974702fc044429385260e5a480c0c106fa31ea470c4f108fd0dee060837a91bb091c01347ad89560d9c1b947a9824a2e8a1b2c36506e510ee21d87ad0f5210b43d8443b8876237421a8900887710ec21888e096a304ac0e149ab935603345a84cb98aa2159404a800701f115b605e808980f2022203ec08700f90a3e147856d01f132de03680a10109164e1848592996b0e242c94cb380ca01840e14cb1805e0d1c2e64cad86ae01aa4d6c07313590dee1bd808a995316040de454b8182152a638c15902e206f2009c01b002e004c0108c7096a32d4407c4ca188f2126264fc19d0131182e30581bc993711f40ef4c7f817a31d61bf808a98e702f40454c6d86160d4c1914c69815a0dbc042459386820cc22bfc11102e215fc07d456d8b2615b2622c0a106de0e3463c4c278336311260ec06d01420252083c0d7020d21ce03b80b50115069e0d3887296cb082c5b24bd5872e16cc2d785990aa20c540058094975701e45b14b7b81a21b625b5c013002e01aa008c011002a01aa130c0d501dd0966130825909a52d661a08389072d277e23c832493af0e340c08094939b02c4053899e935b0e2c04a49ab830a31ba4c0c1a10131249e0d58bd490e704a462246e78d4e1aac21986b2806300c405e806a8dcb0f8c07d46e1837a2eac20546df804a077a36ec111019a05c42bf80f88ac7158c07246db803e026a36cc12f18e91b5e107820908fd1a3602f806308291a260de8b7b01c9098e13182988d0b059c0ae89268d0713bc27581de8cc3088c11480bf0115197e0518c728c670f242cd4631821e032407c45cb806a00c411445c980de020a2cdc123019e03ba2a5c37d011511ee1488c6d052d11de1068296879b01dc04d43798ad603ea19dc1250346070a18bc12b01e50a5608a83e104e303ec2e1840a84cb034407840a982b602a2024c123009102a6054806f02e2020c2a581bc83cb006c04541c9822203ea0e3c6310c6601aa093c35b0649040e424828110e503661e48c5a809713cc61340038076000c4c8400584e2102a001c03d136600fc4e8804b008a00840e48003060a0cec0834003807e274401e89b30096011401080d913ae2d844d68005000613c414a89c10206277c1ac8498820713c42cd850f139a19841e68255130103660948c7e809700f44d98b61135a00fc4e8806900ca012c4eb83f103c9012e01e89b30406270410289df00ca0014287866104aa2604024c0cf01d90016001803d136600fc4e884f5000a0c140e481ea800b00f44d9803f13a20cec002803f03ca2742002c00300d2019c27a81028007036401f89d1024e0fc44eb831704ca260400189cd06160de4279847708f6))) (q (q (ReplayFast.packedGroup 6 0x17bc664486196ae21e23fdc7fb11a213bc27a886f04861fec46884f909de21945a488748ff7090c46884f909ea218c4368861171234543fd486d90c6234427a886c90c7090c46884f917f6218c12184f917fa34ea468c243185a2344121812309de13d416a8287188e18942f38b7e91a3340c12184f9024613bc16a8287188e18942f38be312162f7c4684d03848630b609184d5094a13e416a8c2c97db226428b88688f1b145c432478b8f1635543c68d530c462e5467e8c388f1b35543c68d030f1613bc3ce8d5705ce2fb26abc623172a30e409e871e9aab1e34121812309de13546a986250bce242c2468cc110e9354e3c6824309f214e427782db05aa1e425f6c78d1a062fb26a8c5391a9f0b6c16a86a28f1b135409182430f1613e45fd84a5185a0b6c16a878c9a9b145c3864d4b8a2e1e42681c2af0486145c2778d01855a1c32652c51710dd1e2e27a84ef0f161eac65286250bce21bc27a84ef0486048c1438b7f97c623d23c5c24309f2048c26a84a516fe30b416a878a994b2fe41214ca3857e1c925bfc24309f2048c26a84a516fd2fb6277885c8f1713d43c549138c32300a29ac2d50a692026157871c900331ec11342df90020b7c4044219894208623b0c0bf18f5090e091824316fa244c3b08bed05b214cc29b843310cd2fb640089130ec2141416a8d21101d244e3ad82bf04851d8612182bf0edd090e277891909de207c12182e51101090e277890f09ea23e412188c111d20e9c2198369185204e43b0888092070e9c18983c48fff13242638400848713bc44084ef103e13d447c812309aa14cc121850508ce188c668890e8ecb10cc29b47618842141460345f38626328c61b44f38a0a220216bcd0118510a7628c8467093a186c601412389e6048c16b82bf0ec5048e279812309ea0b5c15f874882471ffc16b84f309aa17cc27c87651a2a188c3b08759053a048c67e87188ecb0afc16b45f389e61d9416b429d85c213ec67f85f3053a188a3ffc4f30ffe0b5c69c88f3857e1b4a3b2c2bf0ecd0b5e27984ef122613d44798bed09de13cc27a88f312261d9448a82d7121213e468142d789e613bc16b881890f310cc29842d789e613bc48a891309f2345431285e709ea23cc26a82d7120610143fa887885af13bc279887909e613bc48a891309f2345431285e70f66135426484c70fea100c1fe8b77035230a2048c2d701212fb643c8d39117122fe660886e843308641bb48958c06329461b471b912a1c6a45dc36717d922c629e8c0291430da45f64895998a22c44508895117e10cc684853f0c5222ec6a4c4f90a6122f611f84e90bf91c6e45e82bf0e35351e2198b488a3f141428f458785b61c82006c5690b0e0032678c06d0125213656b8a01077a2b42419c12b03cd1f2e12682a68ac31584073423b8f9620cc15c823a90671f2c67888568f9735246a386fd1a7e20cc15d87cb06d618745ad8c5910a204e411484a7039a33744264d499a8e0adc11f8d3f09fe18743af8b5b09b61c843b38467074e1474262853f19c204e462c4d479a92351c3994d49856e20e46a3c61d171535161788b769a8710c45e54d4186920d343d64d3f8a2e34fc6628d36800309c400080049a7f34e428b82ad0e9d128e1b384a29a7b16a43d642ab855e0aaa65dc0a71975003e1a0800e81fb014407e4d1f8a06347a61bc4e5186d34ee2708bd08c2f139430b4be989be2fa22f0c48d0bc22f8a629c0c918a534e628b8d37055a1874698c2a91a6134de15682af0ee134c661d86fc9a4f30ec426451789fe0b7c28b8b869a1f0d4413845e18bc2349a295c53b0a55145e28b8d3509fe34c415482ad1a1d34c628b8d311a6b14ec61d4d319a6234ce15682a90de134c666285168daf0aa43794517855e0aac31285e70a2e0ab436b45178a2e34bc31285e70096122c1568cc109b61d3228bc2ab0c4a145c15685e70daf0a1c3b28be30ed1145e12184ff05be18942c7828704fa03d469785e70096122c156851708061b5c3aa83e318ca1da236bc1dd09ea0ebc36b810507f91b5e1d786d708f6133c1fe4d2f855a0aa437d4d2d86160c92695c29115f134a625584a50e552fd62788bcf0642122c5fa83ce84e30454138431d89ea0f3c1e9831d1a5114a62778528998f13746634d059a4210cc6824d2981d601aa693c4d9094e11ca1bac28704f9020604084af06e934961d7840f07f60ff42638d2383fe0f5261ec367095e30f2690c4330a71343e3778d0f0de5347e21c85389a3b27fc0ae816913e631ec4994d1b873e118266ac4db19a90a7614e81229a3304f46704cff874e126a5becb7d1805126e67f849b191e148a60dc4671836300a687c2df0866343a68bc20503d133fe28c85fd0c462e1a11ac5e516ae08d266ac3a519fd188603c8c7287870f0c3108418994f146c2348ca6893b0da42514487891a121a091cb950a7a127466a40cf8246033a68ac2d9170d2f7e5ef85389a27325c21b8bde96932d243014b45885e2d12688c20d1821343e29c8d0d96ae34262198bbe991f323c3094d0596ae2d3a681c437192e04f45ab8c3898630ef45744bdd837604f452f493997ba03ea241c16b127100de01b803509051fd627f8c308c170564305461d8fea0abc30e4cff880a182468283c08c3b1fd430e82bf0ebd187630e87f519e30ae415f86fc8c3b) (ReplayFast.packedGroup 6 0x460088b6b02ad1b165128179133517f636285fd056e1f122fec6c51a6a0afc3f7458d85a608fc28e83a901ee17f42c68c428bbf059c4a64473849a052c150427f89b2177c2f384730a26073413f82688b9b05ac4a2420f8416083c136449b85aa126a2e1c843109e13a4478454f841a0824110441b84d2091c02240f9805202ac2e64093822a10342e1805c801b31a41b7854e801310dc20d400783de00342aa8093000e002407c4097871a025a52cc20704d127e61b38b3f17a1128e28e84a293af14ec5ad46918a762e2a2fcc2d51a0917be0df81c100d512762fc85ef17190b8617282e083bb30a40ee849d045100ce0198690863b00cc18e49d580662eca3d4c0330f51237601988dc936f00cc63343b580660ed24d8c0331749240e0198b9c90b700cc5b6448980662d72013c033004d01ae019806a85c3078424442df85be0b94170885a8733129426c8c0307322e6a244c4890bde347a341c6830a4d0de601f83788433127c10c437589fe0dd228cc4df0a311ade27289028be7129c2f9433f894e3372071c10f01c5078e19f81e28d3702846784687824630322c2c1230b0909a6091826884df048c137426b824609aa336c12317d1146628c8c1a89c3138467f45918a02329a284c5090b21024609e80908cc7275c5d6864c8cb7066c61540e38192038a32bc21f17450de605889d48663064c08780c907ce0cc41bc4651857e19421c3c03306422e7404383868cab05cc4c6426d824609b2329c3e70afd194615c82bd0d6d0cc62ab85a1012a002c198464f825a2fc2326c181037918de1bd854b07a118b61b58307064517d6117822d1579172e4db89b10456271a1d9c3b302a10b0e00f802302ad099e091824904dd017608a80fa80b300cc0218bb68067099c01980590cc60af42e5864e8067016401982b90d35016e1d4841e80b333140198687006619b202bc15f14c900de0918b54806700dc4fc8032806f0ad4019c5cb0066015c13380370c9e195427c828d1a2a18942f38be30ca5015e133865b0c5a0b042e5864c8067172c0198a590066016402b805b00ba0b0a019c2af00660afc31b40378cae00dc32844af895e17d252cc2b90c9d27e602c805700b6017413382bb038d00ce1228032928f27e44a3815f14b12cc60c6818514612cb64d4818913091b6e1578d2e8d3329546268a2a8cfb27ec6838a5a8cdb19b434c823b0d3219b40198d3f048a19f201bc4eb006d0d561a98d2c817702ec1aa86db06712ca66a6876c95df0ae438f4309853e055a0e9c21703a5078e184833081f3078c07c49d586821732493c0b9124d27362ac85b7073527261a68397171e102a486c171120b033413848f79942089247ac20f16e523ce0878c5291cf0f2c66148bf817a2d4243ec125184d21de63b808290e32e9c2e4486b8262030a3fbc2d50fed21960d281c28ff702dc5a847b190ee1ec4359467f85721bf228dc51b11f519e63b7870f1a7e1c8233bc61d11f516d61b485b48ceb04940e146718ede1d9c246876a85fb2b7458982fd15450b0e16182c5038d19be1d48c00882b19bc02880550ce2331420a4671881e19cc33886770cf21fec33f8d0d10f119be33d86710cde103c33c86730cee1fec61f867e8cdf19bc02080470ce219d433b842d10361124431cb3513b20e2c596466f873e19bc33d481d93aa0e3c594466f8cfe19bc3388b990ced206e59c8b31071627723fdc4f90cfd00d601a8b64893708fc24d478b89162f6a349c38d18f11a460238cac8c1b0a44573460982e62722283c3a9199d122628384888b6b10d420e453184ba0f5a27ec12304de09ac1048c1089832e4c5a0841b098214e227ac3a9085e2d2a277c369197d1356078826518ad12766148245186a2f845a68cea853b301c20e429785b214e2121cd370e420afc46240338246016c01a803300b20a5a108c48d0bf1048e10884ef0246221415f812304221c3a091c2430422048c277829d0c1a181c2f8853d093a208c6648916853b090c14e84d519811276601812285af34e4435429d8246090c2468211121a048c121848d042213d447b8123093a090c246821111ce20742528c03053a184c10a8b9305ae1c6a1f5c4fd07d5146e4628d391109127610884ef0486048c2468916892706742da448790ca1c6a1ccc61b0c3217c42f3848704e62f8a108c399055e08421ccc4ef0486084428b8d00842313bc1cc8493102a0e642498211086613bc408449391e60e6612184f902460e6424982110866090c27c812309de345431385f1093a12a666488e4893b13bc4344493848613e468a86270be213bc43a8243024613bc204ccc91215101e431853287332df468a4259850e1c12108c24309f214c40918b7d0ff60dac3c5824309f2146c09184ef09aa132426388bf0c120b5414386d5188e100c2038409080a189c31285e717c63304249890512161a4c348839f074e0ff407f821115de2b940d681a3139a34141cc4211899213bc485812308ce131c12c84770446206c3f884a904221274472460989de200c45f824309f2048c27784d50992131c68a82d90c4a179c43e848d18ca1444304832d08060fe443848bf848613e427784f5117e14e416a886e917f090c09184ef09ea22fc24688f4917f18942f3824309de13d426a88be91a322d4436c51710e9219628b887c90c7)) (q (ReplayFast.packedGroup 6 0x29ea0bfc17f0e7125164fa894502be294a498cb351296059c4984007814a001a0c3c187144a2a423c7ca2b14aa065450d454f851a0a043c744978a9e088412f8298892b125c24a806a830f28940c3460986a20d3459b417f86060c04562417582fe05d4304417f94e205fc4cd4a25946e27945128183143d28ae0c4818f14550bde18182f7159929061818ade946f05d40b88a46871701b41c54a359206303c0134a31819209c236fcbad18dd0cae195832900d21b7a0c3ca5d030e28c2519c4cd079d1c1e28185050e0d0d161a28b228b2312b42c8451b8a3624623c6c88b0f1a234a4bdc71f12f61db2517c7bb0f9a2d443f84a2189ae310250cc4f917ee144a3cec79d0f6d1e6e66586f08f271e5c3cd83130f250aae53e82aa8e731ce453f48d191a21dba3cecd4b0f3927c650c897702ca2a924d9ca7b12ee057c50c497b9a9a1dc24a0c94113fa252c0af8a5c928325044f8815b126125060b28159128123463a787211a721c3a2c4ca4d0b1229da0bdc97b11a205ec0b88a6e91a3288c0ba8a4486c7243c468891086c30d8c1b084ba904b0a1c1468824934324644628d3f1109138628282d5047e13821e1c3a7078508de11b823900d517e628285f88b2312942fe42138426164235cc6b9141508be0c689a084572f1c115822f136526460ca8197132126be508896702be29ca02bc0571401260e3a1873f0e26145c38146c580e6198a35cc16512c5193e35c8a008a63193c29886c502fa260a326c0a30c99198e0588662931f30544d7464f8272263a04bc0a7012d034e069864e83cb02f40f24001822a0002336c4fb0cd9161e5228a6f03122c3a166c2cd0b0d220e53a838d12fd20861ab833885bf0fcc0da427384ea09cc51a42dd85be208446182dd1105208616f88208e730bfc545473794421cdc39c84390ea128863ab875f085a1d0a4fdca2113f605744f74a2182ce28824d7cb6103d6091c134497f92fe248c0af8998932f26bc4cb817702fa288a4d7ca5b145e062455049a5934a297c5198189154926964d2817102ee29420f2c1e5190d20764d78b24843b2b6c10e895290372ac454043218642207440d4a27814e02cc4dc40ab815602b456a49d193a204d413549d184d62f9c1374877977a274443b89f293a705a40b38932823b045c08e8a0a935f0e3c4e949a5944e05f453d493b9276056c0ac892a843b2a9c10e8ace928716140a946b982ca2552155c2ab0d720af438f487782ca250a057c0af10ed268e13c827715cd262e5248a3704e6290a342c9a515020c045644179934605e40b98171131519f6342867c8cab26bc5a68655178917d650b8aa302b229e22e5c5f50b9629045654ab1940205645324a75942625a40af8a74932f29dc0b88a4c92e7058c4b940078226001a4a4c94902ba265a557cc8304d529f615682bf05761f3a52bc6510d960ad437d403f96ba00fa520c231156128860b08a5a943b23741354a038496009a003c277000d279e0978c7c935f2d345114929940605944ad468594ae27bc0ad892e89071a14494848313cd24ee49d816513d1267615682bf0f39265e0b4893e929325240b18a5a92f728bc547818714b517d62fa85ca876701e41d948678702022a0f7c1ef02d2059c49741ef93f605ac4a4411992f604620efc28110cd00fe0138903061d00f664d84f103bd00e601f803d007226ba08cc11913c6044c4fa41e983da07a40f7498984ea09e455b469993121a624c2c0b1007604446588ca882f3265c0bc8a20930706044c140af815e267234cc699130a264c0c88a1a90ef21dc4ce49e582e205ec0be8a7092fb29040bb8a1c92f7045c4f24877816621da4bcc97912f500361a3800c8233046408b810f145102e602080b892f325f40b9817112f125f64f1818512f926264c2898902fe05ec4c1425d819a09724d6c9b9135a2b4a4f2c11d022227924dac041016a01aa4ceca7d133a26d2136c207041a09b24f0ca4314da06144e049a586060bfc546497b92f6279c0bc89e090ef02944d245a586822caa269c04706a601aa14ac0cd03120a521c5c8771839097613a828e83c70e2c4d685a503c507c6091825d09a507be0f88aaf03f607bc55c4aaf83e22abc0f98ac683e307c40fe81f915651b96594871e8adf0f8c372856f06651a160b486848f8b0a140f087c485170a2c13e81150a2924a60b081631251262650f8a5502f226524c2c989031605d40c3898493131a640b981711311001e116800693a3056c0ac8932931f14c4598817102ee263a198c38f066114c62988b31165914c64c98a1b03262972190c81b071a0e244e8405780ae2552164c24505921c7c2658cae8593091437f87210a0a0b2464782450dfe1c8428282c9047a0c8438a84e10e2d0c865b2824509a2132c2118c030e321b8c190853096cb09143888c170e392d7618d80268593091416486ff05a21b4a164c2c9059e1c3a5abc25b16d12d562748c4896a3308c29946e181a2314208fc11f0dc12cc60b98b30840b142c38741cb840a072a5a6c0f5178a05c40bc899896971ec43cf40b9817201aa59fc97114ee057c50a4b39943205645524b3582d605a44fe494f89ca13a442848f18dce10dc21f87388e6f10bc21987369087133c14f421d843a11bc2fe47ef87c2024a016c02f005a00a44a747c58a0a09ea0a0c14109dd) (ReplayFast.packedGroup 6 0x9941db8421036d06ce02f80bb04ca2d0c5c08cf3036608d41e1834b036a10865c58872878727c42c586b8836706cc43b85f5084e21ca132c0bb00be09940cf8c5905d5099605d805f05d62e2c62c82650ec21a1213cc279157509964078b8104c90d6625d833986b20ce21dbc3eb0b1626ca05dc0bb076e02ec02f80490f92017c05d80490bb6162c39c437b874208da184c42115ed02ee05d83090ada08e402f837b0fed0c2611a80bb08960fec0238309033e0f0c19a823908e6053450143c3846a02ec22583fb008e0f0c0df8636861308d405d844b061115b605d8235062e103c4198308817715b411a805f078602ec3e4c1390f911f6e545816714111f2608185da8adb08d402f83c3017606bc1e68482817702ec20784b908c510862c58b3c87870f0c21083b78336068c2ef437b846a06fc02f837b0ada1154403819f0c420a7c1db84cf100a10022b6c7e9033e210c3ed437b862e1fe42a080ed081e131c00d845b06f60f3a210c4210ff9092e3f4819f029a092c14f84cf0fb910861e181c1037e08d402f84210ada1f243f084550fd11f8611a83c3038206fc02f84bb054a133c2688651080200d4111456d8ada18841cf82230702328425d47c9879a1f22210c44b089e0fec25d803506b210845b146b98d722a322edca8d02ce282a222cd1b08c20e8e1d181ee8787017c34240f3888a0f0c2ed40bb809203cc3f08c5b195602ec1fd480f93a625340b589fe901b0ebc3ec8c1907f5201e50b816114f1056e0ad89468ff3132426683af17a508c63fc8806845708ac5668ab5046226e23e8c39f0fa11fae68b84ba8fa312ec47b8382800f293c5608af715ba001c4ed4637846e1942184c3090bbf0a8c11c43098fd20baa078c0f10bbd017e25b805e84e71a34415405f8a76017a0f3c98904e628fa02fc7fd0fd6017c0cd82350c42115c1fd84590612201202fc23506121fac03c805f03ce103c31b845c83cf0a443e8405f83ce1b3c02f8c7b073e117221cc439104520160ff83808fd708e418487eb08ae2014405c1a30545201611a87e9992a1fa23f5c23513f6012464a85408fd30ff426882a48cc329a40b1895e892b12545e743098a760c222e6c36f139100a6015802912550c2611a87e90fd61ff4215844918f6017c0f38d2505ba04040d4830883bf19842e641039056040c27c850503bd03c61d780f08fd714ec3f587fd844e19423f5c451046a1fa443981af0092112429d842b05ba0a9411c42dd875e132c6918b7485971a3416e82cb100a34fc40646e38dc6059c67347e988a2108c148853b0fa31f440bf44fb89f621fa3f3c33907f51f860248265035d1f761fd8047136d1f6e0cf819b076e0ff23ecc4c709920ff23ebc0a70a030e346374421803e0ce20efc50110f5000601d80008207040c415842103bd162e2c58102876f13441db83088fab1f5440e458b83be10cc41541df8b1620940ef47d587120e344e7434b820233da0b2c7d70faa2ccc1a58b1882b70594496815b13d905960b2815912790d263ec8a9b06922a523ecc34d068e2a5a3ebc34d0fad15062a080f085af0b5c44d47d7868e0d3c58e47d586920d4458d47d1857e0adc5d886768f930bac0db47bf85aa14145d7851e8ca319443e445cd8b9a27d2371c9e902ba27d235ac3a70bf11a3616786e284730adc11c430980f20c222efc04901b20ff22e0ca87140a05944ae40fd869a0012078c0f301e2316c07e440d869a10322c5c82510750fae5058a6d02be258a1e1c557183908d611a821084730ab415f8830846b0e1c11c8cdb07d62e045c5838704720aec1e182348a6f204c4514439901e202a162c2c5180617f21e1c537078508d63e187eb0fb61f8c3f384e909f2101414684390d6a08d229bc433114214da1e1c7d10fba1f5c3df87d906ce137420280e1085e0f0a29bc7e90faa1f8427c8b4887d714ec1084239998a14ec5a18c591716067c29b822704720faa29bcc7b07461a34231423385b22e1c2c582328a070afc67741038206209c143884889d70b6416a87fc884321842774235971a352447e4103851a040a108c38709d6140c15f8235120e06644768369085a0ea461481390842174c2f881dd122a23b448c8211122d08d65a98b7718520b1c09c85370c462e542778c29027208d446d45119a1e0dd2281c2bf1222205443a88df11fe0b8448544eb89d60afc67782b7108e20f441483a90bf113ae15f82b710950fae1328c7b0bbd0e1e15688ab070e226c45688a5116e10b45df85d10b82230c1f5832f0e350e1e45582ad070e140c28884eb111e22a4444c4331a1214fc443c6291a9113ae1c382ad1156140c28888a1112e14ec5c5842f074e221c5a28bb5112613ac2e845118a062274450888c8a07229c4488503113e14ec5c583a51166222426d8405171a18942dd85e707821444188831309162f6445748ab998a0e1a275c5bb0bce13ac66a486d96a221722efc5df1a391fde4ba816b142d1b8e16c87f68a0713e428188a8870f0afc5128387055a22ac44c83a90bf221721c3c86d1169075e3718bf503ae0e1a409cca511f1203e4018517103d0b5e47582d711b11fe6409880f0a2e1fe219ecb6f0679289615688c490db21b4487494597da23a2149c0a7052631ba49dc93b1289286e26b83a913f1177e0b585de93372c1c54047399672)))) (q (q (q (ReplayFast.packedGroup 6 0x6a45bb829080b3004c38380eb0e621d743aa8367085e0a7416a870c80271d5c3b887330ebe286c3b74005827200041dc800d0622004c1ed8005011a23c402c408d89f2141438540599a9e016439882790eb901666a7803d183e0d2439440058ee2191439986470ebe1acc387876f09560d9c27f828709ae0b4c29189f90c36186426185a90b1e179c1bb87ad04f60a2c66087f5015a0d3c0f980048027012c01b87070026188c6a84013806e2e5400985e50eb9004e29e8b950026305c06f404b8862042435940398eba13bc3a040378eae1dc4399875f179a1dba014c19514510036215800d00020c44014899d00be0afc4d082ad06c60d2c42e88c1050e00dc2d38605187a1f3c24388c117c622e4025848b0cde10e201bcb93168217dc44c402980020f2c0068029006e017c108824518522ddc137814b029a06a40ea880d004d00de3468245185207741358b9118d60c92014c00107960034014805f05220f0c371808d03bd00a600083cb042200dc343820918d6318402c8d2480430d7c194400d885605bc00083cb001a054c0b78174801b00340b782f10545003600083cb02de008409c83b908c6027c25884b703fe02bc00683db07f607ac17880d70c3e00e45bb815117ca0434081807903d21704210802901f900360b783cb078e04e41788b770522040c3ed4001800210ac1dc816507b60c0c3b887310eba1db41b384f9001a05bc38682d5050e1d0421984bd10f217e414e86d51432189426183510b1e179c162400d8eda13e4398875d06ce10ac1ed83b90d6210dc16d8c97053a1894311858f172a1cc41b3841909861ac40a2814302720034386430388560004181841f10120eac4c1843302d9107e215803d0756101c39484330e45101e26b84f917a2184c5a08d15039d0ece26b8bd10c262e4c30c85e70b1e186c2d483671732107c38184c3075a0b543ee43ab89ae13e41a4870105aa0a1c5108c5d0a261e2c694434989ae2f443098b411a910c0e000876f0e66135c5e886190bce00043b7842b05d31c3c660848b17b619c2006c00d02e20d220b2c00102ca07363b0877082cb00040b2416d855e1c5a0b2c16501d71cdc075803c82cb1cdc39c4109887a1aa421786aa81e330a433f40eb89ae3524311853d17a2037e1d5872880ff12b425586ba807b1cbc3ad8b990e7d004e397875b17721d4a000c03d00be0004155824318120afc15688b910ba230438d84070871000601e805f0856048c1088b0301d6037c00983af07720f6c0b780f10b0a13dc4c782bf039a0aec17486270c4617c42bb810916ee30246148ccd091204e40a681ab0352076412f802707f60cd411b8499044e02bc0b281e900fe05b418183011586000451c41cd922e066446a8919110a30241438489122a07342f042e99a2a147c40141098fe61f343f887bb145e3324245847d0bf900f601e858b1a8a1a3201ec2bf055a0adc17482db021213e401e88b5111610dc3c7403d807a10ac07882f1053d0ba61218d4510ad03c612280f0858b0dd448287f48213243c09e87c8812304f404884f9021216d429f862905d21f82048c13d11d2207c2da85790121042646f88c7102204f41b38c2f05d100f601e842a819f0afc3bc403d878e0b14231803d0766162c08480ce876730a417885de807b008425884b7044e08a440083b30dc201841ea81230079033e4a080cf05de061a162c2ab08c60b146148650858b0b141e3c43b057e2d4a162c7e9011a04e4328893108e60f1c4a182c709ee1fdc29c8623172a14f416285e519c51fde15f81988fd312c45ed47e197f2207a2f2c41d0bca0d9c466417992f20ef40bc4487890e245a337c86d11890eae399866f0e4d0d261698374801b0d2420c8a9f15322a741d58563001a27f44a58c2b10e614c23eec7f506ea350413847c99232234c21b8367083a14fc31482e785ce2202078c4cb099e03c458147c5827a2d2a3c7c13d04f11e361578710886310f43ab84310ebd10f621b843d0ea11d863ae873111761d5239cc7710e661d5c3af8bcb09c6137c37e876718120af43664705859e1e6237fc7050a2e1c5211dc23b0e1d1ae616786fe89071a8415c86b082eb0bb40ba438b830e0e2c3c789e5143d05d6241887302e908be0c1878e82eb08bc0ba818f0306065c4c94175845e05d452e818b135108be35c8739045e295239cc1770302265235cc17515211a3615f8ce88c6f34cc38a45f58c3a1d3a084c8730a62042467c810a85cb08fc172438b82ee28aa110c0a1071502ee27c80ba843b088410e428b89fe0a2a172c2e50f891636285858c8adf0d0c2b745db8e5e0c4c3b145a5834230aa2c5c99d0d620abc352456d86de0e722a7c2d50e091496105826889f7017c0e140ef802e0144077447396ee054a13cc367053909d64c5827504f110864948a8487a7240c1e943c38a9e1dec1438784876f2afc4d18a4886971e3446a4309893212ea139c34f069a1692132c4f918ba145202fc29100bd08d662c8527168606a43ec41b396b6126205dc4ff09f5017e0d98309033608d402f80bb04ca2d0c16182730a4a1ffc41087d884e7017c05d826516860c240d9819d170209ca184c05f061206cc02f80bb170209941a581a1168609ce227827315f22b9c4e08af10d1a0e3416b42738b1609cc58a434b80be02ec5c081b3062e) (ReplayFast.packedGroup 6 0x109402c40398012017c69a80008013000429d8009007201fc040871680ff000400480390a76109c2128c3b00fe1a94048c2a90d4101fe03f81471a6210dc31b8c390a7e18a4154809e80ff1c843888715059a10dc301853f0c52311c38e40398a7600e4048807f0f31024629d803901220b6c0dd82ef1525024645b82b31a4d00e629d8427084a00e40488c3b055a14ec06f83a70efa040c2e880ae820716ec5aa8b5b0f25037e3cb82b30f0102be684879481230ab43cf403982a614ec5ee4009800214ec21384251a6a004c048800900721bcc15a86c2807314ec0098039015e1abc44486a6815f14ec00980391a6a02bc37682b50d7502be21b86030a7e18a46128bf90e15027e5fc86f8807334d43cd400980020024213853b00260adc69a803880130004048809f084e02bc00487a311121e82004c3a71a6a10dc004853f0c520adc5fc8836815f0244213853b002634d405780df05821e14444877e81bf14ec3b980e101be180c2e885bb0d6e2d6c2fe40df88661dd2057c367074e14ec0098d35086e00242e9853f0b5218a405784af16b60adc5fc884e815f0e9c004853f0c5210dc15b8bf90f8d027e00084270a76004c69a8425013e1f4c1608834813f0004213853b002634d4212809f107e0b043f1409f8002109c29d80131a6a109404f8781056a1dda04fc3671a6a10dc09e841d0a7e18a404f82c117f21f9204fc2bb0f8102462138d35084a016429d80131a6a336a040cc3b0dad01fe61d82a90f0501663a7803d84761dba01cc2bb0f85004e6448c5904521a0c030820710010006009803d0eba00041cf803900be00f40098001072a244446788df10ea243c1b1890b0a3e0a1c31386250b52179c5f1890903ba02043f64039807a004c3ae803d0026000422680590f5e00e446f4059807a004c488403d802600041cf82bf0ebe1ca43ad87090956135c602851e807310fc0814013800211341ca809100261dc41cf874108560da421983b9039a0f6c3b68d49154a2cec31386230b5a2e541c98391007205cc0518343023d004e0488001072a0e7c21583b900b204fc01e84f90026027c21988f10e4601fc06f80ae813f13e430a8139013d04fe21587330e861dbc25584d717a2186c30c85a90bce0d9418882e880b31cdc02c87370eae0ea439983670e7210641888d3d0ba50246000839f0121042621b80fd88661e9a048c2bf00020e54048821113422ea44a2843306d203f431386250c4616b42c78b9507222d3c0a0832d0986217446083fb01ea0dd207ec4331a42311c279409188560ee415f813f012205bc02f8211048a2fbc1ed84f701fa189431185e7172a33f427788c711d223944348cdf05aa0a1c25f84c3075a04242894091827e0afc000844d01221edc3d384331a922a943118b9502ba13ba048c437012104fe15f8001028a017c0cc813f1851051615f8001089a1ee40dd88ed086a2a9209fc9010972089a081c1bb154903ae18887ac800303ac000875d0ebe05b408186131682073c299870882070af460186c30eb20ae40ee86f2800303ac000810308461d343b8876d11121d02081c0eb0002040c09f8145029610cc4c1414b97f60f6428286b8828b00040758103027e0514219873f0e061384377873d07320af439d81dd0d7905160468bfa827f108c09f82af0e2904fe211813e828713d427184df0de21d2415e81dd0d7d04fe39a8b97057a0ae425286bf0de207743a441038002108c07585f508c503c637f874a81d703ac15f80f102060d8c3d7890f09f221d416a8b870c4e17c440a887500be0aec3f681dd08122422081c2bf01e203ac0dd82db02de237c21f82f1152103c615f80eb0422000421180f1020604fc0a284f910f2226469f8868827f0ab4460410387b6040c0a584f901fa189c31286230be2163c5ca8143050e0b540a684331a1213bc25e8b4f04ca286409f84c30a210536408805f05761f7c0ee84a911c5052e47c88e90d6a2202081c7b702061e9c29f8433110d03c62118437027a03c429f862917f20b9a0a2c623172a0ab44518d091131050e4348d0910dd040e3d58d090f4d03f643c851f10d103c62da8c3911ad002609e800881d7000421182bf0cee118a01bc13d0f110006000842a801b0b6464e4001801a000433c86e500271e340b68b991305001638085170e5d000600083cb07720034002801307b600dc04680eb0e621d743b6870d02860b5414383670a6a0a7431286230b1e179c5ca8bb5097e130c1d686d5198209f41a8890d0ac627f2075c037011a00f404f88f101fa01fc08180df89ae105c203870109361bb204fc349013d00de07887708027004c3b080eb00270c443ab87710e661d7c3b78037002610b4255836709ae148c30d86190b52179c3d6837700de1c3c05684d719820af41a780830b620e6a04fcc2901bd016602c872711421c8a02ccb99171214d4381400580020f2c0068139000a016404f808d01fa1cc43ae870d06ce0b5414e814388661d02084c2650f7e123c13840fd877200f403f80fd02070ae437940fd815e037e15c86ec815f0f6c0b783b280ff135c20387010e5a0b541cc8b9b0e56077403f409f827201641ed816f07720c443b887330ebe1dbc38784ab06ce135c1438bd113f2186c30c83ad0b52179c3d683770fea33041a780ad023e158c13889e313ea)) (q (ReplayFast.packedGroup 6 0x28ea002c00b1476010c2018001024a00140cd861e800b006c0058a3b0086100c000844f004225540028c2b001e06844dc400594ca255456a834d15be002c51d81250806280408d80cb0ac60ee41df884d077600144dc80b70342070a002c0cb00de0e340c6869304423074079836b06da0dc42aa855318da165c2af857115a633ec0a4800506650086532800b1476010c2018001089e2b541a68adf130226e4513838d00e606344e680948037002c51d8043080600042278ad5069a2b7c01989811372289c1c6805714ca01cc0c68293012a0dac2aa8c730b8e006c02d8c870772008420581211591016e0b08a0080af035c03c819b02a100ce0058a3b0086100c000812500660684615861f00ad00ce0058a3b0086100c00089551372003c02b802f81ae066c605400f801628ec021840300022b7c2278ad5071a0d34615859b0cb605bc1e58a6515a20dbc149400b80162a0456e800f15aa111c0178001002a152c0b48954805f002c56e800f15aa111c56b8adf07c2000409f863a801f00cc56b834d005e26e402d800b1502059456e8001008e03bc56983b907c6003c1384033805e26e402d800b15022b745bd83c9025e2b7c532838d0cbe0f6c1f3848115a500be02d800b150202c40b28add008201d443980b5000203641bf8b7b025e30a45688adf14ca00bc1c389850ca607b40198ad2805f002c56e807500b621cc1bf8ad1005e010400080d902461b6406a80c7025e02d4540811102ca0f6c20883ef01f62dac569856b03da0de203ac04100b6002c56e895500ee01d44cd40778082016c0058a8101620e54088816515ba06f42be8ba700ee31a40428ad106d60f2c6368ad315be118c3298b7b14c901de0058add00de299403acb7b0001016e0058a8101622b740888165123a246c50080c900b6255432781bd0d1215ec2be85810aa215945d3855d0b46072431880e3074a142c11f84e90a8a17ec2dc807513720104000840307820d1c2b64075996e1a6c036836d06e2183c041405b940203240058a810162059448e891b00ee2b5c56f805b18e2182c0ac857b0afe194c36e86890aa20f941f48ad3047e13a41ab85450b720f044c281ed05062b2409a89b50299016e0058add15be2a04532809307b60f9c569805b013221cc0d58423159a0bec56481350901016e0058adf01260fa41f280c9150202c40888165123a246c4dc838d01ce06f434486630af615f403a85510bb232e42ae809701c608fc45e84e9098a188c29f853300b6110a073c00b02ce2a02049c00b150202c408881650bda15942bd8167037901de00583950806118a005c0e715aa002c53280cd15ba112c56f8ad703120f841a6827100ba0ee42b3856b174e15c42ab809314022134087895518fe0dfc03b8c6d1359043e06680ab00de057c2e48149056223ca049cadd08962b5c56f83e100162994066818900ba15ac2ab80e715aa0d3413883b9025603bc08789550156024c05b814d8a0226e2049c34d022a00ec1f0805d0aca217c0f6856b0b46024c1ce836f15a2134c2ee8ad315c20e24248856e821f2b742258ad7001629940668adf07c2039c56a834d031209c41dc8c87003601742b585a318e60dac65d83cd1371034600f886680172b7424989b901a2002c56880e715aa112c4738adf15ae28040c983e1069a28c2068c3b915ba330c500800b15a2039c56a844b15be2b5c1f0834d092626e45138193066217b4569856b18da168c1b58cba80170c44068800b109a112c56e400b81a2280408780e715aa05b40b9800b193e25540558add08962b7c0a68ad68017039c56a817302da0d1c4dc8a27072e16cc2d785990aa20c54005809503262b7a0b9c49313720e3456f40d195be330c1dc80e715aa05b41a380d11372289c0c9838d17a905b61b5836f0c422552068c0d1033a313a0b2c165147605f456f416583720594021800115b90596094816f15be05dc30f8a6481cf113c56e408f819207d412a8560804302f45b38add004204c40478c7d08461882047c44f15aa112c56b834d15be017c12f825b14ca0a5451d81a30b360a8421282230555008609880bd1402059453280cb15ba2b7c227844b03862b5456b816f00be046c1a6824f0042039c14a855b147615440d089b9144e1402010c3b9109a31d41bf801f0042023a0b2cadd193e26e405e8adf12022b541c68a2700f231fc310836b14022d9c225819b15ae213451d811b029b0f844e441438e9e1d140a187468297017c228844b07f630ec10840db81b62dc20a3c00108bd03c610080f0828b14ec0a0cb8b002504fe0218bc88217036c08541378002117208fc19f1851040e36982af090903c65b0841a81bf1c1c1028756815f02bc4cc89d902ee269a057c0af02e6060453b40af9542063452d407f8f621c843e288b68073061c117838a80132c2c57d83bd141d00161208212800300140048001084a00e43af870900fe1c2429d87471a6a1bcc3ad828505222bcc20282350ea1027e69a805e80ff1c5c28b875a800b0004213803900fe109446880f1011a00146a3898281031be469f86e8800b0014388407f800214ec000803900fe00042128009007234d41488081168631640d4846309aa2404113813706f5020669a84250f360e9c040809f0e162224381409f8bf20ad435e40818dd217e4377407f9a6a) (ReplayFast.packedGroup 6 0x2b8a0b6c14f02da0124148817b00be0f0c544416d82da053a0b8c16312e905b609580b709f5059626683af04c1057e0b1896c82b7058c49a414f829e056c0b1892e82b705840a7c9ef02d624fa0a2c0b7034219d2094c95312ca0be44af40a181420e342e6412786b6049c4708322824309241344019840e006205ac3af0169046e572819313750446094815d02ce27aa038c40300e102b606687ee807b00f43b340718fea1c3a02cc44f000100f63af8037829e00f401b86910a0501361cf8308806f016402688a5006e05140ad405980b20c4c1d3803709ce01c42e985d10bd216ec61b8257078901c6038805906ce0e9c01b860319c202b4088805f00790446189809116aa2de42de40ad82de04f400d405980b200da026c04d006e02b423781110b72046c4658733074e2d5208dc1110b7202b401b816d04ae1ada088c11102da00da088c03708ce147402680ad02ca0d9c23685d5006e05945c98cf5042a040a056c15f094205c45c980ad1196342c39940ad82e2057c250849f006e09040388217009a139c0b68b9308ce14741d38313067e30dc2f9889519ea151409085eb07be14342d585bf06e6046c05681110819057e0af8171806e178c0b28c3702db0acc3a7416585661cca0afc03705661ccc233851d06ce129c2ea4071806e336c66c404d806e0134038815b857223ea038c04d006e05143a782b31149013601b804d00b30adc399404d806e185c2f585bf06260e9c5aa8058806f20e4422804d0c2e178c5c98036809b20e4422804d0ba600de67086fd00be00da026c46b108a253c253831306ce199c33485e90b5230dc1b98c4b03ee02b41a7815f00e208640ad858302aa01342a6811b010616e402f8b931a321e220afc4a708ce128a08dc3a706261adc08d83c082b7071410c81d08217042c2eb8c2b1909056666281448127024c3858093051a1ba20a2cd35021f0564087805f0de21d2c146853b1a55043e08781450f35043e0a282bb021d05660a780e7086e10cc3d2805f0e69053e3a782b71089053626d84dd09b221020a5c137062e00020a3c05f056e0ab43be413f8efa145c3bd4137998a316a09ac0490a8104a652a816113ed048627284750781044643885c4821f1f0415b86be820f041c41a82b70e49041e6518d351191039e3a381071a6a039a083c747056e20fa079cb770c1903be14d816f05c604ec0a98a7281cf0afc47740e5881e1d3c207854f0e9613e42018b8701ca18943a685e7168e34d437840e5881e1d2c26b840304b2099206dc34d06a22c9a048c6b30206024435880db0c262d0429986a2812334d43508091056a1a7a048c1450d4a34d404840e3889a114422480c881b7148415e8c030d3e1ab406d81dd0b15036e2908482802300440a340d98022075a064c011026d00060088000818f00441e9409f80221252035c0110bdd01560088a3480a7004411b40518022287201fc011007d013e00888f4808f004418e404380222752020c01111b900c60088030804f00441da4019802226c200bc011004d0056035801180220afc06340118022031c00a82ad0cf50056008868b0d021a74335865d019210cc2828695052e2e0c34b80d90cb100460638051009e005c00a80190082010c02a809f0022070c0a78047198a109c077808b0646014c32584150ce605e40ad4053855a031a023c017013e0054008814f009e01440e180c7198a03bc4fd4011818e017c091852d0082013c0288053013e01540088043035e031c02380430295027e063809f01b6005c00a81511851036e02780150a762e2c0458bc300a6014414c8017018e03b402781c30082010c49d853107850366312858f0c4e17c466482e50d1e077433240d594822a92064c65d0d2a078433540c7818e0b1c064864300a2013c02980550c6a03545ad8c3b0c7a19040e38093047e040c284863e81ab032429d8642818f0354028804f002e005406381c302ae13b206ac0c90c8614ec5a140c7818e334c31540c78082010c0b780d5018e1a62064c6390c9218d428f86250bce0364064863a81b304fc320840318650356028804f0385032631f86350c920b8431740c782de2f0a05acc8518260f441fc84f106a902c63ea8862815710fc21a8910812f33b44be817d02e229aa049c28705020ffa042c6db010a08e438f408584720ae415786ea80ef0fec3ec81ff17e501d65468a6d02ee2be2037cbc1198e1bda02dc5d30c4e17da02bc0db07e6175a019c4c71465008617f8002803723c4373875f086a1d0a007c05f0205002e2758816800b028c36f864c80072b740058a3b00062b5c2258633150228040b3800f00062b5c2258a81001628ec3198a01022e111c56a80b102ca2b7c0de857b0b02167c2d18005081e10441f88ad30712164c65a8b590c5a2b42007c3db000b000c56b844b088e2b540058a3b0c66280400289b9034e206c39b8ade800b2a0456f800b147604a4002810714c9001608b81590d89000e0058a3b0086100c000844f15be00141ed83dd15a61b440058a3b10fa299456a834d15be04942018a010056046c065800f12aa02f44c080031372289c1c6818d18de15542af854703da016c269884d01c9003e015800b147621f45328adf15aa0494055815f001e05bc0e081a1000626e41c68c6f188a1554568854703da134a007c00b18aa))) (q (q (ReplayFast.packedGroup 6 0x30841214037858e2a8c17e82fb08ee2bda009c53b1716013c69a80130102331401b807f13ae14ec062809300de04ec059825715520cac574815909f200f2062cd35052102ce0628a0a810333140b28d350a76020418b8112807b247c128825719a22aa4303832b18621452009c04f006e34d403f853b00be02cc27c82bb056e00f400987bd1a261dca01ec03700fe34d402780b309f200f46898146809f331401b8d3500fe043c083863706ce02cc27c804f028d00f669a82b7055a20b201bcd3500fe275c6628037007a0adc428407f8a7630ec03f80d10f860adc36140d185760ad4037407f8a5614ec61d80811702039c09f814101de0bbc03f80e11a4e0424068407f85de054c4f9807f01fa28420b2c0590a5504fe4eb853b027e34d402f86f30eb23314073870905020ad43618b8b18b21ca4114829106260cac57440ef81de1bca09fcd35027e0aa402e413f9a6a017c38b40ef85521c5a068c05f07fe04fc07780d11629042616782db0ef903f616d8704815703f405588df021223b207ec7af01fa1ee20acc5db0e95053e0718002829728f4541817d15c904f61658b84825f00bc6408010821b06240c6898c81ab30ac06b8c5103dd0206212814a80c3020435f404f827a0b6c21b829c802b043412280cd01aa12ec1b0814f025e00540308c8301aa1a1200ac015009e14920a7c245019a035425d820f155d035606a8245021a053c5bd82a4829f033423040d5821a091413580d5190504360ac80cd848a0a945bb84b5019a35140cf8010819b09144e8812f0086033406ac20d14b1033612289d108a60a9406680cf881e279a066c4551876084439b80d4818b30ec148400d82060034168870e81670adc1ff40ad99222faa033c0cf0121017602f806e8077053c0928451126e04cc0a7845112de0334098803b029e113c2288003037e019c0b2812b015a256c4b0834d07c20a5402e856b0b461684062836b1976184449040ad829e11444bb814f089e11444b58165019a00ec0a78451000606fc095810d126600ac0568611124900ee0a78133007611444b7403b82e602cc0a78165024a04c4095810d069a114449b893312c625dc01d80cd005607e41f0893882e7053c0b9845112d505ce227814f837e04cc4b68165012205cc4b4812b0272053c49780cb0056049449a813112be05940868971015b029c1a6803b071a0f8405689ab051224e20b9c45912e905960b28173031225c20b9c165024a24d20b2c12502ca114449b4165831211444bb40c5877224ac1de895718da0c8c4ac83071979018e1c68389138500c6018816500be070c06280631966030c0d984ba8063017c0318cb30062030c3fe416580be018c65980310186114429587fc828726640c98a22800f05cc0ba8151034a050c0d18c2902de088c225845702f22d84003414382e60a9426581430a4e1144296414382ea05440d1824b02e630a402f82a50996089c267854902f6016c11181790e6e059426584d117fe0dfc2288b21028505ee0b98c29054a132c11384cf0a9213440bd8ba107aa31cc00f845100b2088c4ef84ba82f705d40a881a3049605cc614805f0e6e05ec2158b3c82f705d40b98c29054a132c11384cf0a92088c0bc805f08a2059402d4179826217fa0bac2f102a105ce0a8816d833e0bc20a8c227017a0a8c5bb829f00f2327c5d5824d16c2054402f810302da08aa0b8c31b08460f5a0b6c2270546327c05e8bab16ee01e414f824d02a2017c0818b6108a2172a0b5c73702fd059650a825315e9057e29b851a8237046c51e414382861d320adc35d06460d6c22d415980021192040c6cd010210a43654081884605642fe86bd0d9213e43638bcf091602040ad84d71a92127431286c10bce0ebc5fa4159810205640adc4330d790566364846b08460e7c66283810d960c442c88d490c4e17a45f5848d0d8d02060408cc50eb9020615e86c280df016c04086ea80b7040c37786f30dfa056437d805b17321bb202dc6f30dde1bf40ac86fb0866016c5cb85f1094a1bd41ff88891a921bc43128bcf0bce122c03741598dfa0b6437786f30eca188c5ca8d0902b104de09c850680df01bc37441138a5204dc23240ad831202b2047c113011d053e011897e829b13240b240db8686036a09dc14d0b8501662238058825b008c4414129825a125a090c275076d03ee5738b0d0a1e2c5a07cca7302c22842078c96702d62842068c437105d00d618580d0805b115c5894023879a2524016814f004600d453181a514de04ac23b82f314d1034e2078076806b008c01681a505ea29ba016c14f0ff62522011c9490046053c05b812b10c9008e0a78949016e04ac27d802d004603c4094402d829e252405b80230406034c5b3826300be097c23d402382e2053c0b68123129202dc0958c210b4a056c01d80cd006a096c12f8b6708b2115c0b7838702be0f6c08a80fb193215ac2b28609120a0ee4643847f08f611dc6358023064e07b410e802d0a8603e44b44035829e05b44a485a5184205c40908457006a04ea094c163025104ee1fd8386824305bc09e813b185621640f38586806b057c330816d029e252409580b7049e048401a897303fa143c0a2815b019a09741478173157904860a7894902da048c1348121020a134464385a5061a0f3c1a983fd066d05ce0f38a4504ee) (ReplayFast.packedGroup 6 0x20405980a5025e27040c98a4281ab001c02f80670522020405980d9137a064c51f809501aa335a06cc00700be0a440408099014a215205fc2b902f502ce05980e3000e0a440408af48167001c148808115f1029604c80e4800f351405980bf01c6088c0ec800716ee30a40d480a519061a1c4f380d3033205aa05fc4b70165001e07f80bf000d02ce00a80ff016602fe43580c302561a1a059c007002900e601c81b100cd0256092803081232c540c589dc8067103c5f9803307a2048c09a406780c2019c073817d028e0b540bc828718be04ea033c067012a077407e82b70121020603080b2801f018405f80eb001e0b1c084813f021e0a1c081805f03ba03fc070808109b2047a05fc2bb0205003e5bb800e81430ec40b840958312051a047c18d0fad020e0ce81b2800b0604002406d871e0fd4575405b8b92020c536806d124e270201ec021012601c401e8a1116ee016c12980f280e3308404a403d8042024c01e8ae706022a4c5bb8832807b00840498b57053d008601080a1017e00f4549815d02ce0c045398a1116262b9c675842318f500f6050802100e204cc0958131024a2c3450880f915ce29243108c9f0cae2c4c1be837f007a2aac5848afd069a0ef4047407180c200c45bb80708143259c078816902c62a4c5398b130256330c32d88e716f6322c1dc8a4915fa2c344e5844f162a045458483e1014102ee10d806101750086010806116ee024c038c187055a2c540aa843302fd008601082f7152604c4018806f00420bdc549813100620aa415a807102a20362010c02115cd03be506816114dd0396493822681b70c8406d40df962a27740c88a5080d701ac208819881b708ac11840d980c205ca05dc22702e502d60ec8224815b01ec5cf40a581fe020606680c880c30afc15e810301021b0c36486cd09ae13e468a86230a7a2f4403088890d79020615f82b9014a016c0818c2916ee077409c82c70102023468a86230a7a300c3ac80ad057e0ae4052805b020602040468d150c4614f460181dd08661cea040c0b5014a0ae415f805b0096020205ac2bf012202d415f82bd0d861b2436684f905b610dc1ec8c971712018205ac2bf0572029402d801b16ee0b1c614813903ba02d4083875b09f202b205acb77058e30a409c81dd0b9e02d43098c030ec6311c3b340b596ee0b1c61481390982066a056c539183e188c4588758814b0afc049409f8b1204340a14093834e0abc038c15b0e261c8438b8b9901de1c8438e84f902b61c5c26b8713187e21e438a86250bce01e406c8719057201bc164866d0e3501060918056807f09241238041061600fa031c273014a036c599404b82821dbc26b80e30bea1d7c025873300c601c40488d430eae02d4615807680e31dbc387814109ae1d7c025873317a218642f38cc100c6186c2d485f501c601c43ab8737179901c63998141030a122c0a0812317e6024c338831f11c2076c035406382821dbc26b804b0e662f4430c85e700e1012e3af85f501c618740a0876f09ae012c05687570e1e34fc390806308061fd43038b95057201bc61487430e6e04da031c76f0c3a038c2fa804b015a1c3c14380df073e050426b80c9037e070404f876b0ce2018c23840ad873e039438780c91a7e1c84069802f1015012e2fa80e30c3a012c0728bd702be01bc0918bf3062205043b384a50ede135c38780bb0ce20a1c056404b8ebe17d407180910eae1c3c07b804b02821dbc26b876b08d2163403781230216018c19e8a4a833705040cd8767094a1dbc1228671017609fc489419b828219e40ee8185857201ba06cc42301b1057e15c814081df1c4415f80ee823f100c13241078ebe0afc08340ff823e2dda01bca7b14a206144ee400b949e002c58981a308bd002e16380ff006e066c0058a788027004c0af40ab802602aa0d9c01314ad019e0098066810b004c04241a7802625ea0d0c0131289067600986508333004c108418980261e720c3c013048505fe009889882fb004c3c8417b80261db20bcc0130f6d05d6009875c82e7004c365416580261c320adc0130e3d0566009876882ab004c45a414780261ee20a0c0130ee104fe00988028277004c3da411380262202087c013103d04260098822820f004c48840fd80261e1a077c013111503ae00987ba81cf004c3d940e180262062053c013085502961a7835106890256009806f0db60a8c577407f802610ac2078000807b272c0538b08801706840df8b1313b62cf4070859b007a103c22d800b00fe029425c800280ff06844ed807302de01fc04a400b8866002a03fc0130ab216542aa81550b3604040768123029a0f3c1ad87a903da2cf4589803d0a5e04e4006824f07b605bc220841701ce0fdc18282a303e208f4155807f155a14640e940e7962604e45ba82a7057e01fa070cb3d0342276c1ed816f01ce038422d80a7071a1f5c20783f10aaa156459785970b6e0d0465a81e3072e0c1c58f836b02b5039e58984590272201c00640e183820cec5828a1302c20032068ca7b01c629da062c0230ca902ce00988528127103c0648001072a03ac5f9408196ee30a40cf801480ff004c5d489a080f3004c155405180f20224630805080c3018435d40638e861dac1978756809f28b403189c5071e2bfa01ec0ff058e00dc017803d05e62bda01ec2910a52)) (q (ReplayFast.packedGroup 6 0x340058006801f001c00281311916339400780e30b96080c608400d800a20cc004cb77000f0004003800508aa00bc0428457006e0b0c0cc806b019e00ec26784d110421002003c0050002001c661802f006e0664161859d033e0fec025833900ee01a463580e3008a0b2c0028001005e03ec0908030800f0014000802f010a066463184fc80030024000800701c6005401440018012038c02f801505d600240cc800d01c6000402f800516f60b7c0da80d707da161467b813c801b00240cc807f01c6016465580010822017c0028b7b00f600540ab80dd007626d405c84bb009a0e0c23c8266801300140048199019e004425a845c801300240028003001a318404481ee801b0024005c0030d0e020a004c005088a0014004839f0745002600282c30016066422e841108260022005c085000a01440f74009800a0b0c02984b105960bac4108a8f160a2c445808acb161e283408b81fb071200ac3004005800a0024614801c801300640028c290012002c00681990026112c00d81450202007c5af8ccd09fa005c16e807d014d007e0028c290026038c02c801b028a0bac00487eb06b2036a009c00518520bac0028c2900160b2c0774005800a0062004c019000a30a400e800d003230a400f800b037e0704004808b0042004c07182cb05d626ba010c3a10086014c05a40138012070400f808b00162cfc0968c290246009400f800b100e115c063801280130704614812300160e7c0508009070a00d401180b100270b5c03081a0801306fc00c80e300120dfc18c80530fa100260cc81c1003e0064071809b18520bac165802503d6112c091800b0142004c01381bf061e002419a8053139608ac118838d0059007600582eb0596044200cc083185201e2005c00b01c6006417582cb004100660068c2900bd002e0058019017a04ac024805f033200741cf80c10086079404581d90066007c2598126803b0064024819900be002c05e803d03ca21cc045840f0066034c07f801d08b607fc0d181eb059612dc02785cb046100f600c805b08ae04ac0248199029a017c00580bd0702015c0748047007a034c0d182a300f100f602f812306d605bc07f8087007e015401e801b05d60b2c0a281ff009e018c5378b050526271a02bc0190092015c02f405b803201240cc805f08b6103c02bc59b01fe006a024c019117e002a00cc01900ce30ac06240198032004425a80c880330664207859b0091002e006894900460704005812b00b62664531801914c631ac094885b00f2015c530405b82c6254c491801918d604a442d807912a2015e116800e80330bfc330400b825611dc0cc805f0032015c22c80cd001603d400d405780be06640958477003212dc22d40198246103c2088019020a323200dc2eb0596006a025c40f0fcd004e03080128093008c0d7404180c205040468165020601840a0804102e608cc0f081588083000c049403d8416072a01dc26d041e12ea01cc06701be26444e581931491001e0a98006806f054c006403180c2044a016c0591611006e01c801b08a200f200dc01b033201c4049401b8036019c0db802d0046024a016c039005a318c150401b82de003600682f1006e001c00d803100ce05140484037803600c4003806701c62c3c0c5814513b1006e01880070036026405b8611038600ec0b180bb029e2b6200dc067003600da018c00d01a1006e071809e801b006c15f80aa800f00340038067000202ba014c0030105001e0338007185600a45dd80c8800f0264003800d000219f4049400d800e021402082ed0071001e0188059001a001c0188059096a117a018c0310192001e00382a48063019c0648029934a11244cb400d932e019a003c4cb00ad00160428003800e001402f800d00060a44040804915cd00160018007052202040598067005200c400280b7013901260718ae2806302cc00380810522000c0148067028a00c40c78183015a294a018c0b3000e02041488003005205140338a8302ee299c5dd8c81019100a603380290062012464989ba8093065c0c1899e806300bc3e58c0a8053046c0cb8195130d00160a581830051000e00382910102000c024800500ce00c43fd80a5012d00c60028067000e000c0248291010202cc4df8833025600c4037805b00962782002c007000600140cf812b18ae03b2002c005000e017c0018049058e06bc36780bf00210016003805f00ba000c16382910102085c0d581a5012a01240398a6c80070b1c03a800305e200140d681a500da001c1488081042e02fc039ca43151a02a41e6896280db001c1488081011d001617880750166000c00382c70522020414d8073035e028c04780b3000e0a4404080bf00222a34036811d0009028e00382910102028a039c16f0346023c03980a39382038c4de408f94da038c534407380e6028c071845915da023c2a985710292032c50340a380e6282c52180cb029215cc2ba85690aae17b404783e115e21154579405b886e0ae40ba4003800606ac0524003800e0a44178819f0352046400780750166001c03782c70522020410b80bf151a282c4e0825701461934554857d16c22e9c55d822d0006087c02d8962817f001c0378081012b012c25a80bf0192137408f4075800e017c03382910102035407180d900ea0fac04a809913c1036603380070522) (ReplayFast.packedGroup 1 0x41000200140b68003000a00bc24980390012017a001c00b1a22001c006800f000e030c0018064801f1a1c02f400b801e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17176 : (runProg 6 (evenMask 217) (s17176,get4 s17176 0) p17176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h91 h96 h109 h111 h112 h119 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R Z7117 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2241 u111 111),Z3840⟩,⟨⟨Z248,(R (R Z5506 u91 91) u124 124),Z248,Z248⟩,⟨(R u32 Z1395 32),(R Z7433 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2610 u113 113),(R Z4548 u103 103)⟩,⟨⟨Z532,(R (R Z5795 u109 109) u127 127),Z532,Z532⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z7778 u46 46),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,(R u57 Z3010 57),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z714,(R Z6900 u64 64),Z714,Z714⟩,(R (R Z1971 u101 101) u118 118),Z3472,Z4942⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5311 u87 87) u124 124) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1123 u85 85) u94 94),Z7180,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,Z2321,Z3881⟩,⟨⟨(R u4 Z335 4),(R Z5546 u115 115),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7483 u46 46) u111 111),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u53 Z2735 53),(R Z4735 u78 78)⟩,⟨⟨(R u4 Z566 4),Z6720,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1755,(R (R Z7816 u64 64) u111 111),Z1755,Z1755⟩,Z3158,(R (R Z4825 u78 78) u127 127)⟩,⟨⟨Z736,Z6937,Z736,Z736⟩,(R u120 (R u112 Z2073 112) 120),Z3645,(R Z4991 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5376,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R Z7245 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2423 u48 48),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u68 Z373 68),(R Z5584 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1517 30),(R (R Z7629 u46 46) u64 64),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u57 Z2921 57),(R Z4759 u78 78)⟩,⟨⟨Z609,(R Z6776 u111 111),Z609,Z609⟩,(R u4 Z1825 4),Z3341,(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R u112 Z793 112),(R Z6991 u64 64),(R u112 Z793 112),(R u112 Z793 112)⟩,(R Z2157 u46 46),Z3719,Z5078⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5444 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1329,(R Z7328 u46 46),Z1329,Z1329⟩,(R u112 (R Z2504 u111 111) 112),(R Z4303 u124 124)⟩,⟨⟨Z459,(R (R (R Z5731 u103 103) u109 109) u127 127),Z459,Z459⟩,⟨Z1568,(R Z7687 u64 64),Z1568,Z1568⟩,(R u57 Z2952 57),(R (R (R Z4779 u78 78) u87 87) u115 115)⟩,⟨⟨(R u30 Z658 30),(R Z6836 u111 111),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u68 Z1862 68),Z3417,(R (R Z4889 u78 78) u115 115)⟩,⟨⟨Z935,Z7037,Z935,Z935⟩,Z2196,Z3763,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5232 u87 87) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z7125 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2258,Z3860⟩,⟨⟨(R Z275 u78 78),(R Z5524 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1403,(R Z7440 u46 46),Z1403,Z1403⟩,(R Z2639 u55 55),Z4599⟩,⟨⟨(R Z544 u91 91),(R Z5826 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u1 Z1663 1),(R Z7786 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3014 57),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z718,Z6908,Z718,Z718⟩,Z1982,Z3503,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5325 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),Z7191,(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,Z2391,Z3885⟩,⟨⟨(R u4 Z345 4),(R Z5556 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z7521 u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,(R u53 Z2760 53),(R Z4742 u78 78)⟩,⟨⟨(R u68 Z581 68),Z6733,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1763,(R Z7822 u64 64),Z1763,Z1763⟩,(R (R Z3207 u94 94) u125 125),(R (R Z4841 u78 78) u109 109)⟩,⟨⟨Z743,(R Z6943 u111 111),Z743,Z743⟩,(R u57 Z2095 57),Z3675,(R (R Z5011 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5394 u109 109) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1271 121),(R Z7264 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u112 Z2492 112),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u1 Z389 1),Z5670,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1554 32),(R Z7642 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2933 121),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨Z620,(R Z6789 u46 46),Z620,Z620⟩,(R u4 Z1833 4),Z3355,(R Z4862 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z7006 u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2175,Z3729,Z5086⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5462 u91 91) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1336 u94 94),(R Z7349 u46 46),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),(R Z4311 u127 127)⟩,⟨⟨Z476,(R (R Z5750 u103 103) u124 124),Z476,Z476⟩,⟨Z1573,(R Z7711 u64 64),Z1573,Z1573⟩,(R u57 Z2956 57),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨(R u30 Z666 30),(R Z6870 u46 46),(R u30 Z666 30),(R u30 Z666 30)⟩,(R u53 Z1885 53),Z3425,(R (R Z4896 u78 78) u115 115)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),Z7057,(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,Z2208,Z3780,(R Z5162 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5266 u87 87) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z7144 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u112 Z2273 112),Z3868⟩,⟨⟨Z301,(R (R Z5534 u103 103) u109 109),Z301,Z301⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z7458 u111 111),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2675,(R Z4701 u115 115)⟩,⟨⟨(R u4 Z551 4),(R (R Z5837 u109 109) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,(R Z7792 u46 46),Z1712,Z1712⟩,(R Z3073 u64 64),(R Z4814 u78 78)⟩,⟨⟨Z722,(R Z6916 u64 64),Z722,Z722⟩,(R Z1998 u55 55),Z3577,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5338,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,(R Z7199 u111 111),Z1146,Z1146⟩,Z2414,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z352 4),(R (R Z5561 u109 109) u115 115),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1505 30),(R Z7574 u46 46),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u120 (R u119 Z2890 119) 120),(R Z4749 u78 78)⟩,⟨⟨(R u68 Z589 68),(R Z6745 u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1787,(R (R Z7831 u64 64) u111 111),Z1787,Z1787⟩,(R (R Z3232 u55 55) u64 64),(R Z4847 u78 78)⟩,⟨⟨(R Z754 u111 111),(R Z6967 u46 46),(R Z754 u111 111),(R Z754 u111 111)⟩,(R u121 Z2117 121),Z3690,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5407 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1294 30),(R (R Z7291 u64 64) u111 111),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u112 Z2496 112),Z4166⟩,⟨⟨(R u65 Z418 65),(R Z5700 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1558 32),(R Z7666 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u121 Z2944 121),(R (R (R Z4769 u78 78) u87 87) u91 91)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6814 u46 46),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u4 Z1838 4),Z3382,(R (R Z4868 u78 78) u109 109)⟩,⟨⟨Z885,(R Z7021 u64 64),Z885,Z885⟩,Z2184,Z3737,(R Z5127 u103 103)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5479 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1340 u94 94),(R Z7367 u111 111),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2581,(R Z4380 u103 103)⟩,⟨⟨(R Z491 u78 78),(R Z5776 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R Z7722 u64 64),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,(R u121 Z2980 121),(R Z4789 u78 78)⟩,⟨⟨Z706,(R (R Z6878 u46 46) u111 111),Z706,Z706⟩,Z1940,Z3443,(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R u4 Z978 4),(R Z7065 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2224,Z3789,(R Z5185 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5301 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z7171 u64 64) u111 111),Z1082,Z1082⟩,(R Z2316 u46 46),Z3876⟩,⟨⟨(R Z329 u103 103),(R Z5540 u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7465 u111 111),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R (R Z2716 u115 115) u124 124),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R u4 Z560 4),(R (R Z5872 u124 124) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1739,Z7803,Z1739,Z1739⟩,(R u57 (R u53 Z3110 53) 57),(R Z4820 u78 78)⟩,⟨⟨Z729,(R Z6928 u46 46),Z729,Z729⟩,(R Z2053 u56 56),Z3635,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5362 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u120 Z1224 120),Z7227,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2418,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R u68 Z366 68),Z5575,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z7586,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u120 (R u119 Z2895 119) 120),(R Z4754 u78 78)⟩,⟨⟨Z599,Z6764,Z599,Z599⟩,⟨(R (R Z1814 u103 103) u115 115),(R (R Z7841 u64 64) u111 111),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,(R Z3237 u55 55),(R (R (R Z4851 u78 78) u103 103) u109 109)⟩,⟨⟨Z758,(R Z6981 u64 64),Z758,Z758⟩,Z2136,Z3707,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5423 u91 91) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1316,Z7302,Z1316,Z1316⟩,(R u112 Z2500 112),Z4184⟩,⟨⟨(R u65 Z427 65),(R (R Z5716 u103 103) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1562 32),(R (R Z7682 u46 46) u111 111),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u57 Z2948 57),(R (R Z4774 u78 78) u87 87)⟩,⟨⟨Z653,Z6832,Z653,Z653⟩,(R u68 Z1854 68),Z3390,(R (R Z4877 u78 78) u109 109)⟩,⟨⟨Z901,(R (R Z7031 u46 46) u111 111),Z901,Z901⟩,Z2188,Z3750,(R Z5139 u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5497 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1358,(R (R Z7394 u46 46) u64 64),Z1358,Z1358⟩,Z2602,(R Z4412 u124 124)⟩,⟨⟨Z514,(R Z5786 u124 124),Z514,Z514⟩,⟨(R u32 Z1611 32),(R (R Z7731 u64 64) u111 111),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z3000 57),(R (R Z4796 u78 78) u124 124)⟩,⟨⟨Z710,Z6884,Z710,Z710⟩,Z1961,Z3467,Z4919⟩,⟨⟨(R u4 Z987 4),Z7077,(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2236 u111 111),Z3830,(R (R (R Z5211 u87 87) u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5220 u87 87) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z7122,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2242,Z3854⟩,⟨⟨Z249,(R (R (R Z5507 u91 91) u124 124) u127 127),Z249,Z249⟩,⟨Z1396,Z7435,Z1396,Z1396⟩,(R (R Z2611 u113 113) u118 118),Z4567⟩,⟨⟨(R Z540 u91 91),Z5805,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z7779 u111 111),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u57 Z3011 57),(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨Z715,Z6901,Z715,Z715⟩,(R (R Z1973 u101 101) u118 118),Z3489,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5312 u87 87) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z7184 u46 46),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,(R u112 Z2385 112),Z3882⟩,⟨⟨(R u4 Z339 4),Z5549,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R Z7485 u46 46) u64 64),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,(R (R u53 Z2736 53) u55 55),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u68 Z574 68),(R Z6727 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1760,Z7818,Z1760,Z1760⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4838 u78 78) u103 103)⟩,⟨⟨Z737,Z6938,Z737,Z737⟩,(R u120 (R u112 Z2076 112) 120),Z3647,(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5379 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),(R Z7247 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2425 u48 48),(R Z4044 u78 78)⟩,⟨⟨(R u68 Z377 68),(R (R Z5585 u124 124) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1518 30),Z7638,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u57 Z2928 57),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨Z612,(R Z6778 u64 64),Z612,Z612⟩,(R u4 Z1827 4),Z3351,(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7002,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z2159 u46 46),Z3725,(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5446 u91 91) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1330,(R Z7339 u46 46),Z1330,Z1330⟩,(R u112 (R Z2505 u111 111) 112),Z4306⟩,⟨⟨Z461,(R Z5741 u103 103),Z461,Z461⟩,⟨Z1569,(R Z7701 u46 46),Z1569,Z1569⟩,(R u57 Z2953 57),(R (R (R Z4781 u78 78) u87 87) u124 124)⟩,⟨⟨(R u30 Z660 30),(R Z6838 u64 64),(R u30 Z660 30),(R u30 Z660 30)⟩,(R u68 Z1864 68),Z3420,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨Z938,Z7038,Z938,Z938⟩,Z2198,Z3775,(R Z5149 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5233 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z7127 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2264 u48 48),Z3861⟩,⟨⟨(R Z276 u78 78),Z5530,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1404,(R Z7441 u111 111),Z1404,Z1404⟩,Z2666,(R Z4644 u109 109)⟩,⟨⟨(R Z545 u91 91),(R (R Z5830 u109 109) u115 115),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1689 65),(R Z7788 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3015 57),(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨Z719,Z6909,Z719,Z719⟩,Z1984,Z3540,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5326 u91 91) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1134,Z7193,Z1134,Z1134⟩,(R (R Z2399 u78 78) u109 109),(R Z3976 u78 78)⟩,⟨⟨(R u4 Z346 4),Z5557,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7538 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,(R u53 Z2761 53),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R u68 Z583 68),Z6737,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1764,Z7825,Z1764,Z1764⟩,(R (R (R Z3208 u94 94) u118 118) u125 125),(R Z4843 u78 78)⟩,⟨⟨Z745,(R Z6945 u64 64),Z745,Z745⟩,(R u57 Z2100 57),Z3677,Z5019⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5395 u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1279 121),(R Z7275 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2493 112),Z4068⟩,⟨⟨(R u1 Z392 1),(R Z5671 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1555 32),(R Z7656 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 Z2934 121),(R Z4766 u78 78)⟩,⟨⟨Z637,(R Z6790 u111 111),Z637,Z637⟩,(R u4 Z1834 4),Z3373,(R (R Z4865 u78 78) u124 124)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R Z7008 u64 64),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,Z2180,Z3732,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1337 u94 94),(R Z7350 u111 111),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2560,(R Z4364 u91 91)⟩,⟨⟨Z482,(R (R (R Z5751 u103 103) u124 124) u127 127),Z482,Z482⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R Z7717 u64 64),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩,(R u121 Z2977 121),(R Z4785 u78 78)⟩,⟨⟨(R u30 Z669 30),(R Z6873 u64 64),(R u30 Z669 30),(R u30 Z669 30)⟩,Z1924,Z3427,(R (R (R Z4897 u78 78) u115 115) u127 127)⟩,⟨⟨(R (R (R Z969 u87 87) u91 91) u115 115),Z7059,(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,Z2210,Z3782,(R (R Z5169 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5267 u87 87) u103 103) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z7159 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 Z2275 112),Z3873⟩,⟨⟨Z302,(R Z5536 u103 103),Z302,Z302⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z7460 u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2681,(R Z4703 u115 115)⟩,⟨⟨(R u4 Z554 4),(R Z5860 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1729,(R (R Z7793 u46 46) u64 64),Z1729,Z1729⟩,(R Z3074 u64 64),(R (R Z4815 u78 78) u103 103)⟩,⟨⟨Z723,Z6917,Z723,Z723⟩,(R Z2001 u55 55),Z3586,Z4967⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5339 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1151 u55 55),(R Z7201 u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩,Z2415,(R Z3988 u78 78)⟩,⟨⟨(R u4 Z353 4),(R (R Z5563 u109 109) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1506 30),Z7576,(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u120 (R u119 Z2891 119) 120),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R u68 Z590 68),(R Z6747 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1790,Z7835,Z1790,Z1790⟩,(R (R Z3233 u55 55) u64 64),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R Z755 u111 111),(R Z6970 u64 64),(R Z755 u111 111),(R Z755 u111 111)⟩,(R u121 Z2119 121),Z3691,Z5045⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5415 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1300 30),Z7296,(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u112 Z2497 112),(R Z4170 u115 115)⟩,⟨⟨(R u65 Z421 65),(R Z5705 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1559 32),(R Z7672 u64 64),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4770 u78 78) u87 87)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z6825 u46 46),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R u68 Z1848 68),Z3384,(R (R Z4873 u78 78) u124 124)⟩,⟨⟨Z890,(R Z7023 u46 46),Z890,Z890⟩,Z2185,Z3738,Z5128⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1346,(R Z7369 u64 64),Z1346,Z1346⟩,Z2582,Z4384⟩,⟨⟨(R Z492 u78 78),Z5777,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z7726 u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u121 Z2981 121),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨Z707,(R Z6879 u46 46),Z707,Z707⟩,(R Z1945 u46 46),Z3445,Z4905⟩,⟨⟨(R u4 Z980 4),(R Z7067 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2225,Z3801,(R Z5190 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5305 u87 87) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1090 30),Z7173,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R Z2318 u46 46),Z3877⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z5541 u103 103) u127 127),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1447,Z7474,Z1447,Z1447⟩,(R u53 Z2722 53),(R Z4730 u127 127)⟩,⟨⟨(R u4 Z561 4),(R Z6489 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1743,Z7806,Z1743,Z1743⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4821 u78 78) u115 115)⟩,⟨⟨Z732,(R Z6929 u111 111),Z732,Z732⟩,(R (R Z2055 u48 48) u56 56),Z3637,Z4973⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5370 u103 103) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z7237 u64 64),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2419,(R Z4016 u78 78)⟩,⟨⟨(R u68 Z367 68),(R (R Z5578 u115 115) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z7587 u64 64),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,(R u120 (R Z2911 u118 118) 120),(R Z4756 u78 78)⟩,⟨⟨Z602,Z6768,Z602,Z602⟩,⟨(R Z1815 u115 115),(R (R Z7847 u64 64) u111 111),(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R u120 (R u112 Z3304 112) 120),(R (R Z4853 u78 78) u103 103)⟩,⟨⟨(R u32 Z761 32),Z6983,(R u32 Z761 32),(R u32 Z761 32)⟩,Z2140,Z3710,(R Z5071 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5428 u91 91) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1317,(R Z7303 u46 46),Z1317,Z1317⟩,(R u112 (R Z2501 u111 111) 112),(R Z4190 u87 87)⟩,⟨⟨(R u65 Z428 65),(R Z5723 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1563 32),(R Z7683 u46 46),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u57 Z2949 57),(R (R Z4775 u78 78) u87 87)⟩,⟨⟨Z654,Z6833,Z654,Z654⟩,(R u68 Z1857 68),Z3412,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨Z905,(R (R Z7033 u46 46) u64 64),Z905,Z905⟩,Z2189,Z3754,(R (R Z5140 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5500 u91 91) u115 115) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1363,(R (R Z7396 u64 64) u111 111),Z1363,Z1363⟩,Z2606,Z4416⟩,⟨⟨Z515,(R Z5788 u127 127),Z515,Z515⟩,⟨(R u32 Z1612 32),(R Z7773 u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 Z3001 57),(R Z4797 u78 78)⟩,⟨⟨Z711,Z6885,Z711,Z711⟩,Z1963,Z3469,(R Z4937 u91 91)⟩,⟨⟨(R u4 Z989 4),(R Z7078 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2237 u111 111),Z3833,(R (R Z5212 u87 87) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z7123,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2245,Z3858⟩,⟨⟨Z250,(R (R Z5508 u91 91) u127 127),Z250,Z250⟩,⟨Z1398,Z7438,Z1398,Z1398⟩,(R Z2634 u55 55),(R Z4579 u124 124)⟩,⟨⟨Z541,(R Z5809 u115 115),Z541,Z541⟩,⟨(R u32 Z1623 32),(R Z7783 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z3012 57),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨Z716,Z6902,Z716,Z716⟩,(R (R Z1974 u101 101) u118 118),Z3491,(R Z4949 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5316 u91 91) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z7185 u111 111),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,(R u112 Z2386 112),Z3883⟩,⟨⟨(R u4 Z340 4),(R Z5550 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z7487 u64 64) u111 111),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,(R u53 Z2758 53),(R Z4737 u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z6730 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1761,(R Z7819 u46 46),Z1761,Z1761⟩,(R (R Z3205 u118 118) u125 125),(R Z4839 u78 78)⟩,⟨⟨Z739,Z6940,Z739,Z739⟩,(R u57 Z2086 57),Z3651,(R Z5002 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5381 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1268 121),(R Z7261 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2426 u48 48),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R u68 Z378 68),(R Z5586 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1520 30),(R Z7640 u111 111),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u57 Z2929 57),(R Z4762 u78 78)⟩,⟨⟨Z614,Z6782,Z614,Z614⟩,(R u4 Z1828 4),Z3352,(R Z4859 u78 78)⟩,⟨⟨(R u1 Z817 1),Z7003,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2161 u46 46),Z3726,Z5082⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5452 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1334,(R Z7342 u64 64),Z1334,Z1334⟩,(R u112 Z2506 112),Z4308⟩,⟨⟨Z462,(R (R Z5745 u103 103) u115 115),Z462,Z462⟩,⟨Z1571,(R Z7702 u111 111),Z1571,Z1571⟩,(R u57 Z2954 57),(R (R Z4782 u78 78) u87 87)⟩,⟨⟨Z663,(R Z6852 u46 46),Z663,Z663⟩,(R u53 Z1874 53),Z3422,(R Z4892 u78 78)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z7042,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2202,Z3776,(R Z5154 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5234 u87 87) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z7141 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2267 u48 48),Z3862⟩,⟨⟨(R Z279 u78 78),(R Z5532 u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1407 32),(R Z7443 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2668,(R Z4683 u124 124)⟩,⟨⟨Z546,(R (R (R Z5831 u109 109) u115 115) u127 127),Z546,Z546⟩,⟨(R u65 Z1700 65),(R Z7790 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3060,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z720,(R Z6913 u46 46),Z720,Z720⟩,Z1986,Z3574,(R (R Z4958 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5328,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,Z7194,Z1135,Z1135⟩,Z2412,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u4 Z347 4),(R Z5558 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R Z7563 u46 46) u64 64),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,(R u53 Z2762 53),(R Z4745 u78 78)⟩,⟨⟨(R u68 Z586 68),Z6743,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,(R (R Z7827 u46 46) u111 111),Z1765,Z1765⟩,(R (R (R Z3209 u94 94) u118 118) u125 125),(R (R Z4844 u78 78) u115 115)⟩,⟨⟨Z748,(R Z6958 u64 64),Z748,Z748⟩,(R u57 Z2102 57),Z3684,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5396 u109 109) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),(R (R Z7287 u46 46) u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 Z2494 112),(R Z4122 u87 87)⟩,⟨⟨(R u1 Z398 1),Z5678,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1556 32),(R Z7659 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u121 Z2937 121),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨Z639,(R Z6792 u64 64),Z639,Z639⟩,(R u4 Z1836 4),Z3375,(R Z4866 u78 78)⟩,⟨⟨Z864,(R Z7015 u64 64),Z864,Z864⟩,Z2182,Z3733,(R Z5100 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5465 u91 91) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1338,(R Z7352 u64 64),Z1338,Z1338⟩,Z2573,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R Z487 u78 78),(R (R Z5752 u103 103) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z7719 u46 46),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u121 Z2978 121),(R Z4787 u78 78)⟩,⟨⟨(R Z674 u46 46),(R Z6874 u46 46),(R Z674 u46 46),(R Z674 u46 46)⟩,Z1928,Z3428,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨Z970,Z7063,Z970,Z970⟩,Z2219,Z3784,(R Z5170 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5290 u87 87) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z7167 u46 46) u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2292 u124 124),Z3874⟩,⟨⟨Z303,(R (R Z5537 u103 103) u115 115),Z303,Z303⟩,⟨(R (R Z1444 u91 91) u124 124),Z7462,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u120 Z2704 120),(R Z4704 u115 115)⟩,⟨⟨(R u4 Z555 4),(R Z5862 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1734,(R (R Z7795 u64 64) u111 111),Z1734,Z1734⟩,(R Z3075 u64 64),(R Z4816 u78 78)⟩,⟨⟨Z724,Z6923,Z724,Z724⟩,Z2030,Z3613,(R Z4968 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5353,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1184 32),(R Z7223 u46 46),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2416,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u68 Z361 68),(R Z5564 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7577 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R u120 (R u119 Z2893 119) 120),(R (R Z4751 u78 78) u87 87)⟩,⟨⟨(R u68 Z592 68),(R Z6760 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1793,(R (R Z7837 u46 46) u111 111),Z1793,Z1793⟩,(R Z3234 u64 64),(R (R Z4849 u78 78) u103 103)⟩,⟨⟨(R Z756 u111 111),Z6976,(R Z756 u111 111),(R Z756 u111 111)⟩,(R u121 Z2123 121),Z3692,(R Z5049 u115 115)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5416 u124 124) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z7298,Z1302,Z1302⟩,(R u112 Z2498 112),(R Z4178 u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z5707 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1560 32),(R Z7677 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2946,(R (R Z4772 u78 78) u87 87)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z6828 u64 64),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u68 Z1851 68),Z3385,(R Z4874 u78 78)⟩,⟨⟨Z895,(R Z7026 u64 64),Z895,Z895⟩,Z2186,Z3739,Z5129⟩⟩,⟨⟨⟨(R u1 Z188 1),(R (R Z5486 u91 91) u109 109),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1347,(R Z7384 u46 46),Z1347,Z1347⟩,Z2585,Z4388⟩,⟨⟨Z493,(R Z5781 u115 115),Z493,Z493⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z7727 u46 46) u111 111),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u121 Z2982 121),(R Z4793 u78 78)⟩,⟨⟨Z708,(R (R Z6880 u46 46) u64 64),Z708,Z708⟩,(R Z1948 u46 46),Z3446,(R Z4910 u103 103)⟩,⟨⟨(R u4 Z984 4),Z7071,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2230,Z3806,(R Z5192 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5306 u87 87) u115 115) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1093 30),Z7177,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R Z2319 u46 46),Z3878⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z5542,(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u30 Z1453 30),(R Z7476 u111 111),(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R u53 Z2724 53),(R Z4732 u127 127)⟩,⟨⟨(R u4 Z563 4),(R Z6491 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1749,Z7810,Z1749,Z1749⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z733,Z6934,Z733,Z733⟩,(R (R Z2056 u48 48) u56 56),Z3641,Z4977⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5371 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z7239,Z1235,Z1235⟩,Z2420,(R Z4028 u78 78)⟩,⟨⟨(R u68 Z371 68),(R Z5579 u115 115),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z7601 u46 46),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u57 Z2914 57),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨Z603,Z6774,Z603,Z603⟩,⟨(R (R Z1816 u103 103) u115 115),(R (R (R Z7850 u46 46) u64 64) u111 111),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,Z3331,(R (R (R Z4854 u78 78) u103 103) u115 115)⟩,⟨⟨(R Z780 u48 48),(R Z6988 u46 46),(R Z780 u48 48),(R Z780 u48 48)⟩,Z2151,Z3712,Z5076⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5429 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1322,(R Z7304 u111 111),Z1322,Z1322⟩,(R u112 (R Z2502 u111 111) 112),(R Z4248 u87 87)⟩,⟨⟨(R u65 Z430 65),(R (R Z5724 u103 103) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R (R Z7684 u46 46) u64 64),Z1564,Z1564⟩,(R u57 Z2950 57),(R (R (R Z4776 u78 78) u87 87) u109 109)⟩,⟨⟨(R u30 Z655 30),Z6834,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u68 Z1859 68),Z3413,(R (R Z4881 u78 78) u109 109)⟩,⟨⟨Z908,(R (R Z7035 u64 64) u111 111),Z908,Z908⟩,Z2194,Z3756,(R (R Z5145 u103 103) u124 124)⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),(R (R Z5501 u91 91) u115 115),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1364,Z7428,Z1364,Z1364⟩,(R (R Z2607 u113 113) u118 118),(R Z4418 u127 127)⟩,⟨⟨Z523,(R (R Z5793 u109 109) u124 124),Z523,Z523⟩,⟨(R u32 Z1614 32),(R Z7775 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z3002 57),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z712,Z6886,Z712,Z712⟩,Z1965,Z3470,Z4938⟩,⟨⟨(R u4 Z990 4),(R Z7079 u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2238 u111 111),Z3835,(R (R (R Z5214 u87 87) u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5224 u87 87) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z7124 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2256,Z3859⟩,⟨⟨Z264,(R Z5521 u103 103),Z264,Z264⟩,⟨(R u32 Z1401 32),Z7439,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2635 u55 55),(R Z4586 u127 127)⟩,⟨⟨(R Z543 u91 91),(R Z5816 u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,(R Z7784 u111 111),Z1659,Z1659⟩,(R u57 Z3013 57),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z717,Z6906,Z717,Z717⟩,(R (R Z1975 u101 101) u118 118),Z3501,Z4950⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5319 u91 91) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z7187 u64 64),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,(R u112 Z2388 112),Z3884⟩,⟨⟨(R u4 Z341 4),(R Z5551 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z7508 u46 46),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u53 Z2759 53),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨(R u68 Z580 68),Z6732,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1762,Z7821,Z1762,Z1762⟩,(R (R (R Z3206 u94 94) u118 118) u125 125),(R Z4840 u78 78)⟩,⟨⟨Z742,(R Z6942 u46 46),Z742,Z742⟩,(R u57 Z2089 57),Z3671,(R Z5010 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5388,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1270 121),(R Z7262 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u112 Z2491 112),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨Z387,(R Z5661 u103 103),Z387,Z387⟩,⟨Z1553,Z7641,Z1553,Z1553⟩,(R u121 Z2930 121),(R (R Z4763 u78 78) u115 115)⟩,⟨⟨Z615,Z6788,Z615,Z615⟩,(R u4 Z1831 4),Z3353,(R (R Z4860 u78 78) u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z7005 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2169,Z3727,(R Z5085 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1335 u94 94),Z7344,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4309 u127 127)⟩,⟨⟨Z464,(R (R (R Z5746 u103 103) u115 115) u127 127),Z464,Z464⟩,⟨Z1572,(R Z7704 u64 64),Z1572,Z1572⟩,(R u57 Z2955 57),(R (R (R Z4783 u78 78) u87 87) u127 127)⟩,⟨⟨(R u30 Z664 30),(R Z6855 u64 64),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u53 Z1879 53),Z3424,(R (R Z4893 u78 78) u127 127)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7053,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2207,Z3778,(R Z5157 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R Z7142 u111 111),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u112 Z2269 112),Z3866⟩,⟨⟨(R Z280 u78 78),(R Z5533 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1418,(R Z7457 u46 46),Z1418,Z1418⟩,Z2674,Z4688⟩,⟨⟨(R u4 Z548 4),(R (R Z5835 u109 109) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1706 u101 101) u113 113),(R (R Z7791 u46 46) u111 111),(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,Z3072,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨Z721,(R Z6914 u111 111),Z721,Z721⟩,Z1995,Z3575,(R (R Z4963 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5332 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,(R Z7198 u46 46),Z1137,Z1137⟩,Z2413,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R u4 Z351 4),(R Z5560 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z7567,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R u53 Z2763 53),(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R u68 Z587 68),(R Z6744 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1782,(R (R Z7829 u46 46) u64 64),Z1782,Z1782⟩,Z3230,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R Z753 u111 111),Z6964,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u121 Z2112 121),Z3689,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5405 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,(R (R Z7289 u46 46) u64 64),Z1288,Z1288⟩,(R u112 Z2495 112),Z4126⟩,⟨⟨(R u65 Z415 65),(R Z5685 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1557 32),(R Z7663 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2938 121),(R (R Z4768 u78 78) u87 87)⟩,⟨⟨(R Z646 u78 78),Z6798,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u4 Z1837 4),Z3380,(R (R Z4867 u78 78) u127 127)⟩,⟨⟨Z882,(R Z7018 u46 46),Z882,Z882⟩,Z2183,Z3735,Z5113⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5471 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1339 u94 94),(R Z7366 u46 46),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2576,Z4376⟩,⟨⟨(R Z488 u78 78),(R Z5766 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z7720 u111 111),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R u121 Z2979 121),(R (R Z4788 u78 78) u103 103)⟩,⟨⟨Z705,(R Z6877 u64 64),Z705,Z705⟩,Z1937,Z3430,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨(R u4 Z976 4),(R Z7064 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2223,Z3787,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5291 u87 87) u109 109) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z7169 u46 46) u64 64),Z1076,Z1076⟩,Z2308,Z3875⟩,⟨⟨Z306,(R (R Z5539 u103 103) u124 124),Z306,Z306⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7463,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u120 Z2705 120),(R Z4724 u124 124)⟩,⟨⟨(R u4 Z557 4),(R (R Z5868 u115 115) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1736,(R Z7796 u64 64),Z1736,Z1736⟩,(R Z3077 u64 64),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z725,Z6924,Z725,Z725⟩,(R Z2052 u48 48),Z3620,Z4969⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5360 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u120 Z1221 120),(R Z7226 u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2417,(R Z3994 u78 78)⟩,⟨⟨(R u68 Z365 68),(R (R Z5565 u109 109) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z7584 u46 46),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R u120 (R u119 Z2894 119) 120),(R Z4752 u78 78)⟩,⟨⟨Z595,(R Z6763 u64 64),Z595,Z595⟩,⟨(R Z1813 u103 103),(R Z7838 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z3235 u55 55) u64 64),(R (R Z4850 u78 78) u103 103)⟩,⟨⟨(R Z757 u111 111),(R Z6978 u46 46),(R Z757 u111 111),(R Z757 u111 111)⟩,(R u121 Z2125 121),Z3696,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5417 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u30 Z1305 30),Z7299,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u112 Z2499 112),Z4182⟩,⟨⟨(R u65 Z424 65),(R Z5715 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1561 32),(R Z7681 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u57 Z2947 57),(R (R (R Z4773 u78 78) u87 87) u103 103)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6831,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u68 Z1853 68),Z3386,(R (R Z4875 u78 78) u127 127)⟩,⟨⟨Z897,(R Z7030 u64 64),Z897,Z897⟩,Z2187,Z3741,(R Z5138 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1349,(R (R Z7392 u46 46) u111 111),Z1349,Z1349⟩,Z2600,(R Z4392 u109 109)⟩,⟨⟨Z512,(R (R Z5782 u115 115) u127 127),Z512,Z512⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z7729 u46 46) u64 64),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2999,(R (R Z4794 u78 78) u115 115)⟩,⟨⟨Z709,(R (R Z6882 u64 64) u111 111),Z709,Z709⟩,(R Z1949 u46 46),Z3452,Z4911⟩,⟨⟨(R u4 Z986 4),Z7073,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2235,Z3823,(R (R Z5208 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5310 u87 87) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z7179,Z1114,Z1114⟩,(R Z2320 u46 46),Z3880⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z5543 u109 109),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z7480 u111 111),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,(R u53 Z2725 53),(R Z4733 u78 78)⟩,⟨⟨(R u4 Z564 4),(R Z6529 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1752,(R (R Z7814 u46 46) u64 64),Z1752,Z1752⟩,(R u57 (R u53 Z3123 53) 57),(R Z4824 u78 78)⟩,⟨⟨Z734,Z6935,Z734,Z734⟩,(R u120 (R u112 Z2070 112) 120),Z3642,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5374 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R Z7244 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2421,(R (R Z4032 u78 78) u115 115)⟩,⟨⟨(R u68 Z372 68),(R (R Z5580 u115 115) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z7604 u64 64),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,(R u57 Z2917 57),(R Z4758 u78 78)⟩,⟨⟨Z606,(R Z6775 u46 46),Z606,Z606⟩,(R u4 Z1822 4),Z3337,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨(R u112 Z791 112),(R Z6989 u111 111),(R u112 Z791 112),(R u112 Z791 112)⟩,Z2152,Z3713,(R Z5077 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5430 u91 91) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1328,(R Z7306 u64 64),Z1328,Z1328⟩,(R u112 (R Z2503 u111 111) 112),Z4275⟩,⟨⟨Z440,(R (R Z5730 u103 103) u109 109),Z440,Z440⟩,⟨Z1566,(R (R Z7686 u64 64) u111 111),Z1566,Z1566⟩,(R u57 Z2951 57),(R (R Z4778 u78 78) u87 87)⟩,⟨⟨Z657,(R Z6835 u46 46),Z657,Z657⟩,(R u68 Z1860 68),Z3415,(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨Z914,(R Z7036 u64 64),Z914,Z914⟩,Z2195,Z3757,(R Z5146 u103 103)⟩⟩,⟨⟨⟨Z228,(R (R (R Z5502 u91 91) u115 115) u127 127),Z228,Z228⟩,⟨Z1394,(R Z7431 u111 111),Z1394,Z1394⟩,(R (R Z2608 u113 113) u118 118),(R Z4420 u127 127)⟩,⟨⟨Z526,(R Z5794 u109 109),Z526,Z526⟩,⟨(R u32 (R u30 Z1617 30) 32),Z7776,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R u57 Z3003 57),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z713,(R Z6897 u46 46),Z713,Z713⟩,Z1968,Z3471,(R Z4941 u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z7081 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2240 u111 111),Z3839,(R (R Z5216 u87 87) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17176 ok17176)
