import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s21771 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885134540830) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 11409817642) (lf 59926403915789) (lf 59926403915789)) (lf 1728663) (lf 3342667)) (node (node (lf 13624500363) (lf 1144037462198173740) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 8781695110963702595632) (lf 64325255864357) (lf 64325255864357)) (lf 7047258149) (lf 878304192522305566)) (node (node (lf 1677910035) (lf 139651802792062) (lf 1677910035) (lf 1677910035)) (lf 69823216705567) (lf 909417) (lf 123158188548160)) (node (node (lf 1008911880453079192) (lf 93467615510536) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 128106595147973) (lf 9445881521099733975230) (lf 9371810764144247308312))) (node (node (node (lf 2483101701) (lf 918839887703572510) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 96768029491236) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14564270233) (lf 3482023)) (node (node (lf 2080497675) (lf 123158725558324) (lf 2080497675) (lf 2080497675)) (node (lf 1098979476296319124) (lf 127555697705016) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1892455) (lf 864785697394393132)) (node (node (lf 10330428896601853558792) (lf 140752454778892) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17114325151) (lf 7852564565) (lf 123159530987604)) (node (node (lf 12148121765) (lf 792721504743063564) (lf 12148121765) (lf 12148121765)) (lf 8634004080183119200394) (lf 3244301) (lf 774706000279355420))) (node (node (node (lf 13221666949) (lf 1008922875367424030) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 12348489766) (lf 1450033) (lf 1450033)) (lf 1040479) (lf 3539327)) (node (node (lf 3288440841) (lf 9371810782835944980538) (lf 3288440841) (lf 3288440841)) (node (lf 4362543157) (lf 17181769832) (lf 4362543157) (lf 4362543157)) (lf 7315742763) (lf 878307492533633076)) (node (node (lf 10671579283) (lf 140752455024682) (lf 10671579283) (lf 10671579283)) (lf 141300197630113) (lf 1693418338862825560) (lf 918821195602968600)) (node (node (lf 15637880997) (lf 10738581518) (lf 15637880997) (lf 15637880997)) (lf 8781650092016033906830) (lf 3178789) (lf 112162266054684))) (node (node (node (lf 13490004103) (lf 9371783753541599313964) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 129753781469226) (lf 16308936883) (lf 16308936883)) (lf 1990885) (lf 102265520603164)) (node (node (lf 29139004465157) (lf 123158725656640) (lf 29139004465157) (lf 29139004465157)) (lf 105015911276715) (lf 15906676941) (lf 954870335869190202)) (node (node (lf 88521357615255) (lf 2097375) (lf 88521357615255) (lf 88521357615255)) (lf 112713432342661) (lf 16846250171) (lf 927840489485795352)) (node (node (lf 11611234443) (lf 93468420816916) (lf 11611234443) (lf 11611234443)) (lf 972894631594852500) (lf 3424565) (lf 116561655005212)))) (node (node (node (node (lf 1335429) (lf 900818892124225566) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 12349341752) (lf 95119232770189) (lf 95119232770189)) (lf 2023623) (lf 3539285)) (node (node (lf 1946263557) (lf 927843789899776052) (lf 1946263557) (lf 1946263557)) (node (lf 11363716797751741530132) (lf 1153052358302613552) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7852564517) (lf 109964250300446)) (node (node (lf 2080563207) (lf 116562058641492) (lf 2080563207) (lf 2080563207)) (lf 1581247) (lf 7315726385) (lf 1144021520621748288)) (node (node (lf 303139) (lf 1153022668803866632) (lf 303139) (lf 303139)) (lf 1044953874296258756) (lf 17249067233) (lf 123158725328920))) (node (node (node (lf 4630618117) (lf 9371810767442782191646) (lf 4630618117) (lf 4630618117)) (node (lf 12819243151) (lf 1153022670682914852) (lf 12819243151) (lf 12819243151)) (lf 104576584825608356753915930) (lf 3424633)) (node (node (lf 13892706443) (lf 1144026467618766900) (lf 13892706443) (lf 13892706443)) (node (lf 16577405107) (lf 8781713129760258621496) (lf 16577405107) (lf 16577405107)) (lf 16577798375) (lf 113261240746019)) (node (node (lf 10330573028832560971784) (lf 950360686377500692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 175926223028280) (lf 16443547861) (lf 139653010710654)) (node (node (lf 15369412773) (lf 93467883945996) (lf 15369412773) (lf 15369412773)) (lf 129756131049668) (lf 3490073) (lf 112160789479452))) (node (node (node (lf 2617368583) (lf 7084360466799689891884) (lf 2617368583) (lf 2617368583)) (node (lf 532529) (lf 15570108454) (lf 532529) (lf 532529)) (lf 2089183) (lf 837759151089598488)) (node (node (lf 1204243) (lf 113263389392954) (lf 1204243) (lf 1204243)) (node (lf 1515701) (lf 17181818990) (lf 1515701) (lf 1515701)) (lf 16846266603) (lf 113261778591796)) (node (node (lf 12550627467) (lf 14161428530) (lf 12550627467) (lf 12550627467)) (lf 9445602264933327044768) (lf 1693417238545760312) (lf 6641602569237720039448)) (node (node (lf 15637815433) (lf 96766553096206) (lf 15637815433) (lf 15637815433)) (lf 1990867) (lf 3162407) (lf 864793387331960860))) (node (node (node (lf 13490135177) (lf 7822284272944942678060) (lf 13490135177) (lf 13490135177)) (node (lf 16308986035) (lf 97868346441776) (lf 16308986035) (lf 16308986035)) (lf 1990887) (lf 13423370268)) (node (node (lf 117108257235091) (lf 123158994092096) (lf 117108257235091) (lf 117108257235091)) (lf 102816351084699) (lf 1957999) (lf 1144016570873266234)) (node (node (lf 105014166282383) (lf 5239505895649074839560) (lf 105014166282383) (lf 105014166282383)) (lf 117111747289221) (lf 17248985325) (lf 7084387477402337886232)) (node (node (lf 15772115115) (lf 1153019371074240532) (lf 15772115115) (lf 15772115115)) (lf 974937) (lf 3506491) (lf 15034056732)))) (node (node (node (node (lf 1597575) (lf 7084387480700872769566) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 15570567272) (lf 130304007577765) (lf 130304007577765)) (lf 729173) (lf 3490139)) (node (node (lf 112711552835717) (lf 918839889179967540) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 104465550524466) (lf 99517816152213) (lf 99517816152213)) (lf 15638241477) (lf 123156242350110)) (node (node (lf 1253527) (lf 139653010784382) (lf 1253527) (lf 1253527)) (lf 1564859) (lf 16577896691) (lf 116561924350036)) (node (node (lf 1351843) (lf 129751499767816) (lf 1351843) (lf 1351843)) (lf 1044953874296242312) (lf 3162371) (lf 123158993764376))) (node (node (node (lf 9463472261) (lf 123158725378078) (lf 9463472261) (lf 9463472261)) (node (lf 16040583339) (lf 129753378816036) (lf 16040583339) (lf 16040583339)) (lf 1728715) (lf 3187075)) (node (node (lf 13892837519) (lf 1008922876843819060) (lf 13892837519) (lf 13892837519)) (node (lf 104465954128022) (lf 129755123646526) (lf 104465954128022) (lf 104465954128022)) (lf 1108016365787996358) (lf 123156845584428)) (node (node (lf 7969714099905612644488) (lf 116011631378500) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115691389089) (lf 2023543) (lf 864774695634042904)) (node (node (lf 161635054706722) (lf 1153022669072302092) (lf 161635054706722) (lf 161635054706722)) (lf 129756131000460) (lf 3440925) (lf 837764092583575580))) (node (node (node (lf 13355835527) (lf 1008905284120641580) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 2097190) (lf 12953460909) (lf 12953460909)) (lf 123709958062240) (lf 123156242300952)) (node (node (lf 12013707411) (lf 123159128260666) (lf 12013707411) (lf 12013707411)) (lf 1515673) (lf 16040943819) (lf 1144013269854748707)) (node (node (lf 1279072873654468628) (lf 14966833214) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1630403) (lf 2089211) (lf 927836091439218712)) (node (node (lf 127555161325704) (lf 130851414065166) (lf 127555161325704) (lf 127555161325704)) (lf 102762974726248130400632900) (lf 3162411) (lf 954865381221548060))) (node (node (node (lf 9597722763) (lf 123158725492780) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 104465416306736) (lf 1482805) (lf 1482805)) (lf 1925315) (lf 15033720860)) (node (node (lf 117110136316053) (lf 1144027567935701056) (lf 117110136316053) (lf 117110136316053)) (lf 1126004372998078618) (lf 16040943823) (lf 109964048228416)) (node (node (lf 8191210140627843072142) (lf 720654014831771656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8412670172895966150788) (lf 17181868268) (lf 7822257240352062128152)) (node (node (lf 26941055131661) (lf 107762072190996) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038938879508502) (lf 3440961) (lf 139653010145308)))) (node (node (node (node (lf 1335443) (lf 7822257243650597011486) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 140750240350270) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14564368585) (lf 3195235)) (node (node (lf 112161729912970) (lf 9371810779537410097204) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702591025317) (lf 134152364916786) (lf 134702591025317) (lf 134702591025317)) (lf 15906676901) (lf 810742501865848876)) (node (node (lf 1302679) (lf 1144037464882528340) (lf 1302679) (lf 1302679)) (lf 17114325179) (lf 9224480056519836713138) (lf 116562058567764)) (node (node (lf 10773132750418740527108) (lf 720654015100207116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 15772262603) (lf 3326211) (lf 1144027565251346456))) (node (node (node (lf 10000375941) (lf 123158993813534) (lf 10000375941) (lf 10000375941)) (node (lf 130854635831466) (lf 11408850982) (lf 130854635831466) (lf 130854635831466)) (lf 1663131) (lf 3383707)) (node (node (lf 122893) (lf 918839889582620730) (lf 122893) (lf 122893)) (node (lf 135252682408086) (lf 130855037943876) (lf 135252682408086) (lf 135252682408086)) (lf 15638257865) (lf 837768490630152227)) (node (node (lf 1269787) (lf 1728550) (lf 1269787) (lf 1269787)) (lf 141300197744801) (lf 17114783975) (lf 123155503087640)) (node (node (lf 12416589989) (lf 130851279847436) (lf 12416589989) (lf 12416589989)) (lf 1071978770998051014) (lf 3408159) (lf 123156845395996))) (node (node (node (lf 1677795333) (lf 918836590108164140) (lf 1677795333) (lf 1677795333)) (node (lf 11289920815357093109794) (lf 1153022671085568042) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 876647) (lf 94568939094044)) (node (node (lf 29139004465171) (lf 1144037463137697850) (lf 29139004465171) (lf 29139004465171)) (lf 34638576115755) (lf 9224444023324234301610) (lf 109963646361658)) (node (node (lf 1302559) (lf 15839518828) (lf 1302559) (lf 1302559)) (lf 1459221259480481796) (lf 17114816755) (lf 6862999526919656341528)) (node (node (lf 10994520700901422022666) (lf 140748226986004) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 134704738771141) (lf 3457325) (lf 112163071459356))) (node (node (node (lf 10403045515) (lf 123159128145964) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 130853695766576) (lf 29140480991253) (lf 29140480991253)) (lf 1597603) (lf 810737553727979550)) (node (node (lf 954862087250813074) (lf 13826097352) (lf 954862087250813074) (lf 954862087250813074)) (lf 1564735) (lf 1144045712696983758) (lf 113262785462336)) (node (node (lf 123708011454623) (lf 792721504474628104) (lf 123708011454623) (lf 123708011454623)) (lf 13490512007) (lf 14093884496544365527102) (lf 918839887300919320)) (node (node (lf 59926403964941) (lf 134150351650836) (lf 59926403964941) (lf 59926403964941)) (lf 2023641) (lf 3195205) (lf 900814494077648926))))) (node (node (node (node (node (lf 1106053) (lf 9371720695450234617886) (lf 1106053) (lf 1106053)) (node (lf 11068262641749675245580) (lf 11812470832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1827015) (lf 3375445)) (node (node (lf 1155085) (lf 7084387492795500675124) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1153049059767681072) (lf 64325255864341) (lf 64325255864341)) (lf 7315693637) (lf 864780749256523806)) (node (node (lf 2080579607) (lf 123159531028564) (lf 2080579607) (lf 2080579607)) (lf 12953575611) (lf 7449944113) (lf 123158187761728)) (node (node (lf 123158188531870) (lf 96766150443016) (lf 123158188531870) (lf 123158188531870)) (lf 110514274869385) (lf 9445881521099197104318) (lf 112163609051160))) (node (node (node (lf 4630585349) (lf 927847086958313502) (lf 4630585349) (lf 4630585349)) (node (lf 12819243179) (lf 97867541135396) (lf 12819243179) (lf 12819243179)) (lf 1007709) (lf 3252619)) (node (node (lf 2080497671) (lf 1144024268595511348) (lf 2080497671) (lf 2080497671)) (node (lf 1098977826827436180) (lf 129754720993336) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7047274535) (lf 878307491996762156)) (node (node (lf 10330573011789929414664) (lf 14161133582) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 17114325151) (lf 7852433461) (lf 1144030864524427348)) (node (node (lf 11611185285) (lf 10738565132) (lf 11611185285) (lf 11611185285)) (lf 130305886871749) (lf 3375385) (lf 810734797835190300))) (node (node (node (lf 13221798021) (lf 9371900839435329765406) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 140749836845094) (lf 4362477613) (lf 4362477613)) (lf 778271) (lf 89620398440472)) (node (node (lf 106505) (lf 112163609329722) (lf 106505) (lf 106505)) (node (lf 3825639449) (lf 130857722298476) (lf 3825639449) (lf 3825639449)) (lf 7449960491) (lf 109963243708468)) (node (node (lf 10671579275) (lf 14161412144) (lf 10671579275) (lf 10671579275)) (lf 869299194036617376) (lf 1693418338862825528) (lf 7822131139562495524888)) (node (node (lf 15637717129) (lf 90169483231246) (lf 15637717129) (lf 15637717129)) (lf 696403) (lf 3195173) (lf 113261777682460))) (node (node (node (lf 10268778629) (lf 900825490133614636) (lf 10268778629) (lf 10268778629)) (node (lf 102816485367955) (lf 130853293113386) (lf 102816485367955) (lf 102816485367955)) (lf 1876163) (lf 107214866432028)) (node (node (lf 46731190509573) (lf 1144024269400817728) (lf 46731190509573) (lf 46731190509573)) (lf 105015911276699) (lf 15906676909) (lf 123157785894970)) (node (node (lf 88521357615247) (lf 1062977069569114216) (lf 88521357615247) (lf 88521357615247)) (lf 125908377215173) (lf 17249034485) (lf 7822230218754297856024)) (node (node (lf 15772000427) (lf 6789194534027151147028) (lf 15772000427) (lf 15772000427)) (lf 1098997070630109332) (lf 3522869) (lf 15034023964)))) (node (node (node (node (lf 1597573) (lf 7822230222052832739358) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 140749837697080) (lf 130303739125925) (lf 130303739125925)) (lf 1630359) (lf 3359063)) (node (node (lf 3020136461) (lf 1008908583192444980) (lf 3020136461) (lf 3020136461)) (node (lf 11363716796102272647188) (lf 1153055656837546032) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6778560549) (lf 112161126072350)) (node (node (lf 10268893331) (lf 15034073292) (lf 10268893331) (lf 10268893331)) (lf 12953575583) (lf 892977) (lf 139651399835774)) (node (node (lf 319523) (lf 104462731952136) (lf 319523) (lf 319523)) (lf 972888033719779464) (lf 17249067201) (lf 1144024266716463128))) (node (node (node (lf 2483200005) (lf 112163609100318) (lf 2483200005) (lf 2483200005)) (node (lf 16040583345) (lf 104464611000356) (lf 16040583345) (lf 16040583345)) (lf 1827019) (lf 3449251)) (node (node (lf 10671480967) (lf 954876382780489780) (lf 10671480967) (lf 10671480967)) (node (lf 16577454265) (lf 1153052358839484472) (lf 16577454265) (lf 16577454265)) (lf 15638257863) (lf 113261240934444)) (node (node (lf 88520954929301) (lf 14161182740) (lf 88520954929301) (lf 88520954929301)) (lf 175926223028272) (lf 16443547829) (lf 774702701744455704)) (node (node (lf 125906229502117) (lf 96766418878476) (lf 125906229502117) (lf 125906229502117)) (lf 112713499443340) (lf 3522841) (lf 954849988058529820))) (node (node (node (lf 9597689991) (lf 900818893063749676) (lf 9597689991) (lf 9597689991)) (node (lf 1450157) (lf 15838576678) (lf 1450157) (lf 1450157)) (lf 1826975) (lf 864780748853870616)) (node (node (lf 3422724115) (lf 954875283671515194) (lf 3422724115) (lf 3422724115)) (node (lf 12416622745) (lf 17181868148) (lf 12416622745) (lf 12416622745)) (lf 15906726091) (lf 113262785364020)) (node (node (lf 837756402512576650) (lf 14161477688) (lf 837756402512576650) (lf 837756402512576650)) (lf 1153027619828400288) (lf 2056315) (lf 6862963498122637312024)) (node (node (lf 15637880969) (lf 107761669537806) (lf 15637880969) (lf 15637880969)) (lf 1728659) (lf 3211559) (lf 109963645501468))) (node (node (node (lf 900803497552822404) (lf 1008911881190506540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308920467) (lf 101166881374256) (lf 16308920467) (lf 16308920467)) (lf 1892547) (lf 13691543580)) (node (node (lf 117110136283283) (lf 1144026468424073280) (lf 117110136283283) (lf 117110136283283)) (lf 138001260109995) (lf 8523735147) (lf 1144021520219095098)) (node (node (lf 8191075032088930599054) (lf 720652915320127496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 125907840311429) (lf 17181917428) (lf 900822190256504856)) (node (node (lf 8633913990596238000266) (lf 101165002326036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 729111) (lf 3350935) (lf 139651667968028)))) (node (node (node (node (lf 1204363) (lf 900822190659158046) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 15839002732) (lf 130304007577741) (lf 130304007577741)) (lf 5973385241) (lf 3318163)) (node (node (lf 94567463469188) (lf 927847088434708532) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573477) (lf 107764085456946) (lf 134702322573477) (lf 134702322573477)) (lf 15638241445) (lf 123158389833758)) (node (node (lf 10671546515) (lf 123159531077716) (lf 10671546515) (lf 10671546515)) (lf 12819325087) (lf 16846332147) (lf 15034056899)) (node (node (lf 1400995) (lf 130851011411976) (lf 1400995) (lf 1400995)) (lf 1663051) (lf 3195139) (lf 1144026465739718680))) (node (node (node (lf 10000343173) (lf 1144024267119116318) (lf 10000343173) (lf 10000343173)) (node (lf 16040419471) (lf 130852890460196) (lf 16040419471) (lf 16040419471)) (lf 2056403) (lf 3219847)) (node (node (lf 927828394254614662) (lf 9371900851529957670964) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135252682408114) (lf 134153170223166) (lf 135252682408114) (lf 135252682408114)) (lf 1908841) (lf 123158389948460)) (node (node (lf 7969822190145161576596) (lf 134154579869812) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 141300197744825) (lf 1040503) (lf 109961363554328)) (node (node (lf 1324114368157466630) (lf 107761535320076) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 131405532717255) (lf 3473693) (lf 864785690750451740))) (node (node (node (lf 891795199122014343) (lf 9371756731943835041836) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1466419) (lf 96768432144426) (lf 1466419) (lf 1466419)) (lf 1153045214564909216) (lf 123158389784600)) (node (node (lf 12013756563) (lf 1144027567533047866) (lf 12013756563) (lf 12013756563)) (lf 12953526453) (lf 16040943787) (lf 1144013272338382900)) (node (node (lf 1279072873654468620) (lf 14161576004) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1663171) (lf 2056435) (lf 7822194189957278826520)) (node (node (lf 127555698196616) (lf 17181032462) (lf 127555698196616) (lf 127555698196616)) (lf 102762089264516544363790356) (lf 3195179) (lf 123157785034780))) (node (node (node (lf 10403029131) (lf 1144024268058640428) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 107763951239216) (lf 31339638579237) (lf 31339638579237)) (lf 1925283) (lf 15033983004)) (node (node (lf 117110136283269) (lf 1008922877649125440) (lf 117110136283269) (lf 117110136283269)) (lf 1126004372998013082) (lf 17114718439) (lf 109964250579008)) (node (node (lf 8191210140077751713934) (lf 6493893499862860808200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1468229558381068294) (lf 2089087) (lf 1008908581313396760)) (node (node (lf 59926672416811) (lf 127553281785876) (lf 59926672416811) (lf 59926672416811)) (lf 1777875) (lf 3522881) (lf 6641602572536254922782)))) (node (node (node (node (lf 1597587) (lf 1008908581716049950) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 140750643003460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14564368537) (lf 3228003)) (node (node (lf 918828891447050372) (lf 112163609280564) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 17181327410) (lf 134702322458773) (lf 134702322458773)) (lf 16443547845) (lf 878300894926897196)) (node (node (lf 1237127) (lf 14161084424) (lf 1237127) (lf 1237127)) (lf 140200551866527) (lf 2007157) (lf 15034073283)) (node (node (lf 10773348927599370608674) (lf 6493893502061884063756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 13758980235) (lf 3350935) (lf 1008922874964770840))) (node (node (node (lf 11074117765) (lf 1144026466142371870) (lf 11074117765) (lf 11074117765)) (node (lf 130853696258190) (lf 828759092217905190) (lf 130853696258190) (lf 130853696258190)) (lf 2056347) (lf 3408255)) (node (node (lf 3288457225) (lf 927847088837361722) (lf 3288457225) (lf 3288457225)) (node (lf 135252682358934) (lf 17181474884) (lf 135252682358934) (lf 135252682358934)) (lf 15638241481) (lf 837768497676632116)) (node (node (lf 2080612379) (lf 17181696038) (lf 2080612379) (lf 2080612379)) (lf 106115288670369) (lf 2089207) (lf 6346391613663047041048)) (node (node (lf 11879620745) (lf 134149814779916) (lf 11879620745) (lf 11879620745)) (lf 999912930287337614) (lf 3440927) (lf 1144008871808172060))) (node (node (node (lf 1188963496369373188) (lf 927843789362905132) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11289920812058490978322) (lf 104465013653546) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 106994141370981130044981282) (lf 107213926793244)) (node (node (lf 29139004497941) (lf 112163609378880) (lf 29139004497941) (lf 29139004497941)) (lf 11585104751532957909018) (lf 15906726093) (lf 113262181244986)) (node (node (lf 10551960965571011592206) (lf 15973638254) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 11953940565910645915652) (lf 17114816747) (lf 7084360455804573614104)) (node (node (lf 10994736873683535806474) (lf 90169885884436) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 119311307415701) (lf 3195187) (lf 113262583087132))) (node (node (node (lf 11476787339) (lf 1144027566593523756) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 134152230699056) (lf 64324987412517) (lf 64324987412517)) (lf 8929278100447367282850) (lf 878300893987373086)) (node (node (lf 954862087049461892) (lf 116561924390996) (lf 954862087049461892) (lf 954862087049461892)) (lf 35738356244511) (lf 7449976937) (lf 954868685058244672)) (node (node (lf 123708011454617) (lf 10738532360) (lf 123708011454617) (lf 123708011454617)) (lf 15503843527) (lf 14093884494345342271550) (lf 927847086555660312)) (node (node (lf 26941055082509) (lf 17181081620) (lf 26941055082509) (lf 26941055082509)) (lf 1777815) (lf 3342661) (lf 918828892587130910))))) (node (node (node (node (node (lf 1138821) (lf 6862999530218191224862) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 140749300826160) (lf 97318390292621) (lf 97318390292621)) (lf 2023647) (lf 3391829)) (node (node (lf 1946263563) (lf 900822192135553076) (lf 1946263563) (lf 1946263563)) (node (lf 64324987297813) (lf 8781713125362212110384) (lf 64324987297813) (lf 64324987297813)) (lf 7315693605) (lf 878307491057238046)) (node (node (lf 1677910023) (lf 1144030867007455316) (lf 1677910023) (lf 1677910023)) (lf 12953575611) (lf 909361) (lf 123158390112320)) (node (node (lf 1008911880453079192) (lf 97865662087176) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 128107668906181) (lf 9445881518900173848766) (lf 113263120678936))) (node (node (node (lf 1409392645) (lf 7822284265248361283614) (lf 1409392645) (lf 1409392645)) (node (lf 11879669903) (lf 1153019372147982372) (lf 11879669903) (lf 11879669903)) (lf 761883) (lf 3375481)) (node (node (lf 10671480971) (lf 113263389343796) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476296204436) (lf 134152767569976) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 7449927719) (lf 109962705862691)) (node (node (lf 10330573028832560988180) (lf 116009215361044) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1581121) (lf 16443662549) (lf 1144030866671910996)) (node (node (lf 15369347237) (lf 90169349013516) (lf 15369347237) (lf 15369347237)) (lf 130305886871693) (lf 3408153) (lf 837756396002066460))) (node (node (node (lf 7231862348606289805445) (lf 1144037461258649630) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 12751192102) (lf 4362477613) (lf 4362477613)) (lf 1843423) (lf 107212584484888)) (node (node (lf 401421) (lf 954873084648259642) (lf 401421) (lf 401421)) (node (lf 4362543129) (lf 134156257230956) (lf 4362543129) (lf 4362543129)) (lf 7181262891) (lf 112162266964020)) (node (node (lf 12550660251) (lf 14966718512) (lf 12550660251) (lf 12550660251)) (lf 1153027620231119024) (lf 1693418338862694456) (lf 1008893188150378520)) (node (node (lf 12416589961) (lf 9529769998) (lf 12416589961) (lf 12416589961)) (lf 1745107) (lf 3227941) (lf 123157382332444))) (node (node (node (lf 110511187370117) (lf 918839888643096620) (lf 110511187370117) (lf 110511187370117)) (node (lf 133603213615283) (lf 134151828045866) (lf 133603213615283) (lf 133603213615283)) (lf 1876131) (lf 105564055535644)) (node (node (lf 46732801187861) (lf 113263389442112) (lf 46732801187861) (lf 46732801187861)) (lf 105015911211163) (lf 15906480301) (lf 123158390063162)) (node (node (lf 105014166282395) (lf 1071984268823871592) (lf 105014166282395) (lf 105014166282395)) (lf 117111478853765) (lf 17249034477) (lf 1008905282778464280)) (node (node (lf 102815948431499) (lf 96766955749396) (lf 102815948431499) (lf 102815948431499)) (lf 9002984002601856041108) (lf 3359035) (lf 139651399532572)))) (node (node (node (node (lf 1138823) (lf 1008905283181117470) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 12751994942) (lf 130303739125901) (lf 130303739125901)) (lf 2023575) (lf 3359067)) (node (node (lf 9887652997285959254020) (lf 9371783757939645825076) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716973740197) (lf 101167015591986) (lf 101716973740197) (lf 101716973740197)) (lf 15906709733) (lf 112163273555998)) (node (node (lf 10671562903) (lf 123159531061332) (lf 10671562903) (lf 10671562903)) (lf 17114341567) (lf 860209) (lf 139651400097918)) (node (node (lf 352291) (lf 107761266884616) (lf 352291) (lf 352291)) (lf 1044945627757707400) (lf 17248821441) (lf 113263389114392))) (node (node (node (lf 4630683653) (lf 113263120728094) (lf 4630683653) (lf 4630683653)) (node (lf 16040468623) (lf 107763145932836) (lf 16040468623) (lf 16040468623)) (lf 2056415) (lf 3506553)) (node (node (lf 113810124955783) (lf 123159128211508) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819259543) (lf 107764890763326) (lf 12819259543) (lf 12819259543)) (lf 16577847527) (lf 123156845396003)) (node (node (lf 88520954912905) (lf 1728672) (lf 88520954912905) (lf 88520954912905)) (lf 1441187619047669808) (lf 16443416757) (lf 810731499300290584)) (node (node (lf 8412526040113556504708) (lf 97865930522636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129756131049612) (lf 3375389) (lf 123155905757212))) (node (node (node (lf 13355786375) (lf 927840490827972652) (lf 13355786375) (lf 13355786375)) (node (lf 12953460909) (lf 15972810790) (lf 12953460909) (lf 12953460909)) (lf 141302345441441) (lf 878307490654584856)) (node (node (lf 10134659219) (lf 1144026468021420090) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 8781713156148537688168) (lf 1581241) (lf 1581241)) (lf 15906726059) (lf 954870335466537012)) (node (node (lf 1279038238836817932) (lf 14966784056) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 565315) (lf 8523833459) (lf 900814493674995736)) (node (node (lf 101166882259080) (lf 127552879132686) (lf 101166882259080) (lf 101166882259080)) (lf 1744981) (lf 3227943) (lf 112162668757020))) (node (node (node (lf 2885787659) (lf 9371810775139363586092) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 8707691961886615994416) (lf 133603213598867) (lf 133603213598867)) (lf 1892515) (lf 13826023452)) (node (node (lf 99516071190661) (lf 954876383585796160) (lf 99516071190661) (lf 99516071190661)) (lf 855786745484361882) (lf 8523735143) (lf 109964048203811)) (node (node (lf 8191210140627843104918) (lf 6493884492663606050824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8412634141899923931268) (lf 17181917420) (lf 918836588765986840)) (node (node (lf 1417261) (lf 1153022669609173012) (lf 1417261) (lf 1417261)) (lf 778263) (lf 3375425) (lf 15034073116)))) (node (node (node (node (lf 1335435) (lf 918836589168640030) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 16375873652) (lf 130303739076749) (lf 130303739076749)) (lf 729113) (lf 3514795)) (node (node (lf 112159649513604) (lf 7822284277342989189172) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322573461) (lf 127555295051826) (lf 134702322573461) (lf 134702322573461)) (lf 16443613413) (lf 1144001175226703902)) (node (node (lf 1237139) (lf 1144030867410108500) (lf 1237139) (lf 1237139)) (lf 17114325179) (lf 16443662515) (lf 139651667968035)) (node (node (lf 1466531) (lf 134149546344456) (lf 1466531) (lf 1466531)) (lf 1486246156182241290) (lf 3252619) (lf 954876380901441560))) (node (node (node (lf 11074084997) (lf 113263389163550) (lf 11074084997) (lf 11074084997)) (node (lf 16040583311) (lf 134151425392676) (lf 16040583311) (lf 16040583311)) (lf 1728667) (lf 3416479)) (node (node (lf 1006739465) (lf 1144037462735044660) (lf 1006739465) (lf 1006739465)) (node (lf 1107989974287270038) (lf 17181425726) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 860263) (lf 1144008874291871788)) (node (node (lf 7969822186296669536392) (lf 14161313828) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115691323553) (lf 17114783987) (lf 112160386809880)) (node (node (lf 1324114368157466630) (lf 127552744914956) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 113813078204559) (lf 3522845) (lf 109962705862684))) (node (node (node (lf 1122313) (lf 7084387488397454164012) (lf 1122313) (lf 1122313)) (node (lf 63225878454323) (lf 97867943788586) (lf 63225878454323) (lf 63225878454323)) (lf 140752589668512) (lf 89620801110044)) (node (node (lf 7748434236364146507923) (lf 1008922877246472250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622745) (lf 16846250155) (lf 1144021519816441908)) (node (node (lf 10478164980977407000588) (lf 15570985064) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1613893) (lf 2056427) (lf 1008900884731887640)) (node (node (lf 127555698294920) (lf 792721505279934484) (lf 127555698294920) (lf 127555698294920)) (lf 102762974726248130400632852) (lf 3244331) (lf 1144016568389681180))) (node (node (node (lf 11476770955) (lf 123158993928236) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 127555160834096) (lf 31339638579221) (lf 31339638579221)) (lf 1990851) (lf 139648916504604)) (node (node (lf 810731505810817156) (lf 9371900858127027437632) (lf 810731505810817156) (lf 810731505810817156)) (lf 1126002723126591642) (lf 16040911055) (lf 112163072270400)) (node (node (lf 106113677910169) (lf 78074452492296) (lf 106113677910169) (lf 106113677910169)) (lf 13893181639) (lf 14093884496544902529118) (lf 9371783742546483036184)) (node (node (lf 24741897609229) (lf 129752305074196) (lf 24741897609229) (lf 24741897609229)) (lf 1827033) (lf 3547567) (lf 6862963501421172195358)))) (node (node (node (node (lf 7158066364012550996100) (lf 9371783745845017919518) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 140753327358060) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101272265) (lf 3309923)) (node (node (lf 112161729912964) (lf 113263120908340) (lf 112161729912964) (lf 112161729912964)) (node (lf 828761849185206420) (lf 104465953177656) (lf 828761849185206420) (lf 828761849185206420)) (lf 16443547813) (lf 837764099630121004)) (node (node (lf 1253401) (lf 14161117196) (lf 1253401) (lf 1253401)) (lf 1564831) (lf 7852679253) (lf 139651802751102)) (node (node (lf 10773348923200854310916) (lf 78074720927756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15772278987) (lf 3547567) (lf 9371900836136794882072))) (node (node (node (lf 13221601413) (lf 954876381304094750) (lf 13221601413) (lf 13221601413)) (node (lf 130854635831438) (lf 11811553318) (lf 130854635831438) (lf 130854635831438)) (lf 1126021966727823514) (lf 3441023)) (node (node (lf 122889) (lf 7822284280641524072506) (lf 122889) (lf 122889)) (node (lf 1515577) (lf 129757942218856) (lf 1515577) (lf 1515577)) (lf 128108541542600) (lf 878304193998700596)) (node (node (lf 3959660571) (lf 14161362986) (lf 3959660571) (lf 3959660571)) (lf 141300197695665) (lf 2023655) (lf 6862900447727854010392)) (node (node (lf 15637815461) (lf 17181016076) (lf 15637815461) (lf 15637815461)) (lf 1071978770998050958) (lf 3490079) (lf 837768490630152220))) (node (node (node (lf 10268778631) (lf 7822257251347178405932) (lf 10268778631) (lf 10268778631)) (node (lf 12550840499) (lf 107763548586026) (lf 12550840499) (lf 12550840499)) (lf 1892581) (lf 98966985670684)) (node (node (lf 46731190542357) (lf 113263121006656) (lf 46731190542357) (lf 46731190542357)) (lf 11585104751532957843482) (lf 15906726061) (lf 113262785413178)) (node (node (lf 10551960982613777399830) (lf 16376291444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 117111747322053) (lf 17114816699) (lf 900818891721572376)) (node (node (lf 10994736881380117200906) (lf 1153011674492731412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 134704470204565) (lf 3309875) (lf 954868679756480540))) (node (node (node (lf 13624270987) (lf 1008922876306948140) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 17181311024) (lf 64324987412501) (lf 64324987412501)) (lf 7852597349) (lf 837756396002107422)) (node (node (lf 954862087250813060) (lf 15034056904) (lf 954862087250813060) (lf 954862087250813060)) (lf 69823350956091) (lf 909421) (lf 954870336271843392)) (node (node (lf 105563922088088) (lf 90169080578056) (lf 105563922088088) (lf 105563922088088)) (lf 13893165191) (lf 141304358953199) (lf 7822284261949826400280)) (node (node (lf 59926672416805) (lf 1153055654958497812) (lf 59926672416805) (lf 59926672416805)) (lf 1728711) (lf 3293511) (lf 927836091841871902))))) (node (node (node (node (node (lf 1204357) (lf 7084360459103108497438) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 11946688562) (lf 130304007577771) (lf 130304007577771)) (lf 1826967) (lf 3424597)) (node (node (lf 3020005387) (lf 918836590645035060) (lf 3020005387) (lf 3020005387)) (node (lf 11363446580124630417428) (lf 1153051258790969392) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7852564549) (lf 109962102816798)) (node (node (lf 2080563219) (lf 139653010751614) (lf 2080563219) (lf 2080563219)) (lf 106115691405471) (lf 893033) (lf 1144019869408149568)) (node (node (lf 123158188531864) (lf 101164197019656) (lf 123158188531864) (lf 123158188531864)) (lf 128106595131529) (lf 9408965512754617893054) (lf 954873082366558232))) (node (node (node (lf 2483134469) (lf 1008911880250982430) (lf 2483134469) (lf 2483134469)) (node (lf 16040468651) (lf 101166076067876) (lf 16040468651) (lf 16040468651)) (lf 1007643) (lf 3408249)) (node (node (lf 113810124955787) (lf 954875283268862004) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416606359) (lf 17181376568) (lf 12416606359) (lf 12416606359)) (lf 16040927463) (lf 109962706051116)) (node (node (lf 10330573028832560988168) (lf 950349691261059092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1441187619047669808) (lf 16443662517) (lf 139653010448510)) (node (node (lf 12148056197) (lf 9395552268) (lf 12148056197) (lf 12148056197)) (lf 130305886822541) (lf 3424537) (lf 109961766223900))) (node (node (node (lf 2617319431) (lf 6862999537914772619308) (lf 2617319431) (lf 2617319431)) (node (lf 401453) (lf 13153894438) (lf 401453) (lf 401453)) (lf 1827023) (lf 810737553325326360)) (node (node (lf 401417) (lf 1144024268998164538) (lf 401417) (lf 401417)) (node (lf 12953526453) (lf 17181802604) (lf 12953526453) (lf 12953526453)) (lf 16040960235) (lf 112163273736244)) (node (node (lf 12550627475) (lf 1062965522348212272) (lf 12550627475) (lf 12550627475)) (lf 1153027620231119008) (lf 1693418338057388088) (lf 9371657641756916432920)) (node (node (lf 15637881009) (lf 93468018163726) (lf 15637881009) (lf 15637881009)) (lf 1728707) (lf 3326245) (lf 1144013269854748700))) (node (node (node (lf 13490004101) (lf 927847087897837612) (lf 13490004101) (lf 13490004101)) (node (lf 12550824083) (lf 17181261866) (lf 12550824083) (lf 12550824083)) (lf 1925351) (lf 107215269134364)) (node (node (lf 99516071190675) (lf 954875284074168384) (lf 99516071190675) (lf 99516071190675)) (lf 138001528610987) (lf 1067481769849749676) (lf 1144016568389681187)) (node (node (lf 88521357582479) (lf 1071986467847127148) (lf 88521357582479) (lf 88521357582479)) (lf 125908377247941) (lf 16846332141) (lf 9371756720948718764056)) (node (node (lf 12550758539) (lf 97866467393556) (lf 12550758539) (lf 12550758539)) (lf 1098995421161226388) (lf 3391803) (lf 13826097180)))) (node (node (node (node (lf 1204359) (lf 9371756724247253647390) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 13154648132) (lf 97318390243469) (lf 97318390243469)) (lf 9076798002143725928598) (lf 3391835)) (node (node (lf 112711552835723) (lf 900825490670485556) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 1153022671622438962) (lf 101716973740181) (lf 101716973740181)) (lf 16443580645) (lf 113262785183774)) (node (node (lf 10268893319) (lf 1144030867275890772) (lf 10268893319) (lf 10268893319)) (lf 12953575583) (lf 7852679219) (lf 116561924087892)) (node (node (lf 417827) (lf 127552476479496) (lf 417827) (lf 417827)) (lf 1044953874296258696) (lf 141304291655872) (lf 954875281389813784))) (node (node (node (lf 4630814725) (lf 954873082769211422) (lf 4630814725) (lf 4630814725)) (node (lf 12819193999) (lf 127554355527716) (lf 12819193999) (lf 12819193999)) (lf 1826971) (lf 3539321)) (node (node (lf 13892706439) (lf 1144027567130394676) (lf 13892706439) (lf 13892706439)) (node (lf 16577454259) (lf 127556100358206) (lf 16577454259) (lf 16577454259)) (lf 16040911047) (lf 123156846370860)) (node (node (lf 101715631349909) (lf 1826976) (lf 101715631349909) (lf 101715631349909)) (lf 175926222979120) (lf 1103514964915290292) (lf 837753097467166744)) (node (node (lf 161630826807302) (lf 101164465455116) (lf 161630826807302) (lf 161630826807302)) (lf 1062962225558880396) (lf 3391773) (lf 810742494416699420))) (node (node (node (lf 10134610055) (lf 7822230229749414133804) (lf 10134610055) (lf 10134610055)) (node (lf 1581233) (lf 16375513126) (lf 1581233) (lf 1581233)) (lf 140752589668568) (lf 113262785134616)) (node (node (lf 10403094675) (lf 954876383183142970) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 1153052362329145452) (lf 12953526425) (lf 12953526425)) (lf 16846282987) (lf 123158390014004)) (node (node (lf 10478164980977407000588) (lf 14161526846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1614019) (lf 8523833403) (lf 918828892184477720)) (node (node (lf 127555698294948) (lf 129751902421006) (lf 127555698294948) (lf 127555698294948)) (lf 64327135043605) (lf 3309863) (lf 113262180384796))) (node (node (node (lf 2885804043) (lf 954873083708735532) (lf 2885804043) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 1153022671488221232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990891) (lf 116559171977244)) (node (node (lf 117108257235077) (lf 123159128309824) (lf 117108257235077) (lf 117108257235077)) (lf 1126004372998078634) (lf 17114718443) (lf 109964049014848)) (node (node (lf 8191210140627843104910) (lf 76974940848136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8412670170696942895236) (lf 16779215084) (lf 927843788020727832)) (node (node (lf 26941055131685) (lf 104463537258516) (lf 26941055131685) (lf 26941055131685)) (lf 974871) (lf 3408193) (lf 123159530078236)))) (node (node (node (node (lf 1597579) (lf 927843788423381022) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 2097312) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101272277) (lf 3162467)) (node (node (lf 918828891447050372) (lf 1008911881727377460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 129754318340146) (lf 101716973625493) (lf 101716973625493)) (lf 15906676933) (lf 1144021518340046878)) (node (node (lf 10671546503) (lf 139653010800766) (lf 10671546503) (lf 10671546503)) (lf 12819325087) (lf 16577880243) (lf 139651667968067)) (node (node (lf 1351717) (lf 17180983304) (lf 1351717) (lf 1351717)) (lf 13893214411) (lf 3293443) (lf 123159127982104))) (node (node (node (lf 13221568645) (lf 954875281792466974) (lf 13221568645) (lf 13221568645)) (node (lf 104465417191566) (lf 17181212708) (lf 104465417191566) (lf 104465417191566)) (lf 2056395) (lf 3359103)) (node (node (lf 3288457229) (lf 900825491073138746) (lf 3288457229) (lf 3288457229)) (node (lf 135252279705750) (lf 129755526299716) (lf 135252279705750) (lf 135252279705750)) (lf 860261) (lf 1144021519279570988)) (node (node (lf 7969822190145161576584) (lf 14966620196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 141300197744817) (lf 2023667) (lf 954846689523630104)) (node (node (lf 1324114368157466630) (lf 129751768203276) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 131405532717199) (lf 3359007) (lf 113261240746012))) (node (node (node (lf 1677795335) (lf 900822191598682156) (lf 1677795335) (lf 1677795335)) (node (lf 63225878437907) (lf 101166478721066) (lf 63225878437907) (lf 63225878437907)) (lf 942181) (lf 107212987154460)) (node (node (lf 1220629) (lf 9371900854828492554298) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 15772246187) (lf 864793393975787578)) (node (node (lf 1279072873654419468) (lf 15839420524) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1459221260487139394) (lf 2056379) (lf 9371720692151699734552)) (node (node (lf 1400875) (lf 10738630676) (lf 1400875) (lf 1400875)) (lf 102762974708232082422267924) (lf 3309867) (lf 109964048203804))) (node (node (node (lf 13624254603) (lf 1144026467081895980) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 129754184122416) (lf 64325255864371) (lf 64325255864371)) (lf 1990819) (lf 139651063988252)) (node (node (lf 954846693886673028) (lf 1144037463540351040) (lf 954846693886673028) (lf 954846693886673028)) (lf 9224227823600260169882) (lf 17114718415) (lf 112163273834560)) (node (node (lf 123705863954585) (lf 81372987424776) (lf 123705863954585) (lf 123705863954585)) (lf 15503794375) (lf 14093884496544902398014) (lf 900825488791437336)) (node (node (lf 59926403964965) (lf 130851816718356) (lf 59926403964965) (lf 59926403964965)) (lf 1777863) (lf 3178821) (lf 7084324430306089467934)))) (node (node (node (node (lf 1409359877) (lf 900825489194090526) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 93469494558756) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101272217) (lf 3342691)) (node (node (lf 1171471) (lf 954873084245606452) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 107764488110136) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15369543845) (lf 878304193461829676)) (node (node (lf 31337759285257) (lf 14966423564) (lf 31337759285257) (lf 31337759285257)) (lf 2089151) (lf 7852679221) (lf 123159530725460)) (node (node (lf 10773348927598900822020) (lf 81373255860236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 13893197963) (lf 3293449) (lf 1144037460855996440))) (node (node (node (lf 11074183301) (lf 123159128031262) (lf 11074183301) (lf 11074183301)) (node (lf 130854635782286) (lf 11945787430) (lf 130854635782286) (lf 130854635782286)) (lf 6241820701) (lf 3506559)) (node (node (lf 401423) (lf 1008911882130030650) (lf 401423) (lf 401423)) (node (lf 35737953542169) (lf 130857453863016) (lf 35737953542169) (lf 35737953542169)) (lf 7449976939) (lf 864790095440904244)) (node (node (lf 3959676955) (lf 14966669354) (lf 3959676955) (lf 3959676955)) (lf 141300197695649) (lf 7852597305) (lf 7084261376612771282968)) (node (node (lf 12416491657) (lf 792721504877281294) (lf 12416491657) (lf 12416491657)) (lf 1071978770998018190) (lf 3522847) (lf 864790088797028380))) (node (node (node (lf 110511187370119) (lf 1008908582655574060) (lf 110511187370119) (lf 110511187370119)) (node (lf 12148170899) (lf 127554758180906) (lf 12148170899) (lf 12148170899)) (lf 1925349) (lf 107214463729692)) (node (node (lf 46732801155093) (lf 954873085050912832) (lf 46732801155093) (lf 46732801155093)) (lf 94905178124557991190806554) (lf 130307900154029) (lf 954865386523361338)) (node (node (lf 10551960982613777399822) (lf 2097363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 125907840344261) (lf 16846315707) (lf 918833290231054360)) (node (node (lf 12550774955) (lf 9932423188) (lf 12550774955) (lf 12550774955)) (lf 1098997070630109380) (lf 3391797) (lf 13826064412))) (node (node (node (lf 11476885643) (lf 9371900847131911159852) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 8707908134668730171440) (lf 31339638464533) (lf 31339638464533)) (lf 7047258181) (lf 837759151492251678)) (node (node (lf 1237015) (lf 139651668574334) (lf 1237015) (lf 1237015)) (lf 69823350956063) (lf 7449976881) (lf 123158187737123)) (node (node (lf 123156108132504) (lf 9127116808) (lf 123156108132504) (lf 123156108132504)) (lf 15503777927) (lf 9445881521099734106334) (lf 1008911879848329240)) (node (node (lf 59926672416781) (lf 11007164452) (lf 59926672416781) (lf 59926672416781)) (lf 2023635) (lf 3244363) (lf 7822194193255813709854))))))
set_option maxRecDepth 524288 in
private def p21771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ff61e2852917f930ee1418285144d11462228450987304445844c378106055a61ac111026930ce1cb83a898630b2c0788be6985f110c081815c96e710fc06e8ba8864f2dcc1934c2d8aaa154c23d4c2b887615ba2dac5f50b692f96220854f17c930a62a386250c6f18e422086370aed114e2228452984f0fa45734c258aa22e76224853b1739308e2258c2287c7106c1f14b6788960c845b34c23864605b257ac44b01622bd21e9c3c307a50f7e225841f02ee114a1b1c3df175e0d8c2734c2181b6300e601832e983f036c21f852316fd2f8e2218be2983b0fbc2a34c1b96f217ba5fbc43f17ed30660728150982f2bf44334b7d81ca2df22cbc0010c26165a60ac311030628621f1c52d07c5304e246847a9823040c0924c0f82920e6c21e4b6988922da2606c3c301ae0f522d7c6350b5e054a605c111160d3026088840e97f718a43158bfa980f129c27c4b998aae2e62094c0310125048609483eb02412dbe222817716dd3016213842302a1300e0928c018b4e17c25ffc3c308220394291843f07a92ebe1e28bae96d70f145b54bfd86c60f7a5fdc5f1065d2cae1e2852d16552fe61898ad98232112c0c38ad89797104c5e543e3878a0f8a5fbc0dd02a12dde2218b7696eb0bec081832916ea2e025fac54f17e70c04573c44115cd2d8620a8b6097e32f642a24b8788822e1a5f7c44b023205140b94bed872e10f25f5c0e900392fa6292847a96c304945b085448567039421f852316f90ac6158840d05652b9e573815c97a314ec5e84be78222106c0994bd18892162c5e84b69862a2da25f2c53305fa2e1a5f1c15d17c32dd41964bdf888214cc17e854f049215dc5eecb7306552f6e20d8bb097b32c143134bd78a4615125e1c2cf1785179e31a85e697ab13bc5e9460b972618921f8c6390c160fc25e9c5350a7211ea2f9c5f50be52f462a88580979f14b42b54bcd84920cba5e5c0dd02492f262c68452978f162422943e381e20f8a5c5cb0f06220bc4179826917152f1656a801c978704cc09b803316d92f062258bc096db112c1858b6d009605c25b6c44b06162e5c5b6814100392f061838ad88b7f17d42df4bbf9412285414089fe8b4f18ac2d34bbd8aae15aa5bbcb7702b92dce5b98636977717b41934bb988960c5c56c4b6f862e2dba5dbc55b0ab211ea5dac3c90ab214625d9c4490aba0c6c2c34bb1878a0f8a5d7c35d07bd2eb61e283de9757131c5ae4ba9827a05425d3cb790b492dc609d810316e20572575caeb02492e9622483230b0116de2db8639174717b41954ba1953628dc4fd8273025e2a9a5cfc4ef09e611ea5cec31f0b012df61e18b7c973709741764b9984ba0bc25cbc44b061604640b64b7f88260f0c5bf4b95860a0d1a5c9c6390c6d2e4612e82b4971f02d40a74b8d86262e262258b88971707a423d4b8982322b625c3c5770c6e18e45c2c5ed06512e0e1ba838e9703110c17d813f02b9181e315860696ff0f5409286058c0a18d42d24b7d87aa181c31585b102a12dee08881328b7b18542de4b798c6a16ba5bbc32916eb16dc5b9c6390bd92dc60a885b70c7216b25b7c10d15b12ca62228b2896db050c0b6419d805e06725b5c35d07c1049e1628415024d2da62ae8b678a7616025b2c46f08e6034c1374b6383c611ea5b0c62d0b5318542d44b5f80ea024a5aec48d09cd2d6e2668075041a07aa0d8c4a50361027603f843c81330264002809c852b065414a404f809e103a14ac0d1052a188a5acc06f03b506c60c481b096af17242e04b5581362d4e1d2843c96a30ddc1c74b4f807203d25a6c4a908f52d2e1bc801c811b01b40464b498832103a5a3c0d1168b01041ee80fa961701045854b438292051c00e45918b2200025a0c18b094a06c259fc14705e109660c582588b27164c0004371869e0e9c1b84487869a121c1e7835a965710641f145ab874610f22cec59d0b55187e1a783708b9b064459545c98c6217222cac5950b99166e22d859b0c3d132626484cb08792cf623d801d0a7a2cee08d82b89673172c2e9c6330ba52cde1a78043093e0db259ac34f0086127c1b74b33831606c22e8c6310ba12cc62e585db8c66176a597c3fb0571188e28a826e836f062c0db45c58c461712596c4d7010207aa595c49d0a2a09bc00381ac8c37165430d845a9653105c22841b3831a01240d94b278c7216da592c49109792c8e28a82930a5d06d602381b4964307540e6849309792c7e040843c963b14cc2a38b1b865a18a431585f0963311141e28417081d2bee2228afa962f111c57a4b1580ea08140494b13870a0e042074b1189a213e2587c5610abe11ea586cae302e60e460a1801c836b128c0da438d87220fdc1c64b0b869e0f7424d837089a31344267843c9613108409a4b07884204da582c6350c092c0e21f83d31603053c303862b0b612bfe1cf83c087db0fbc1f6857695fb111c1ba8afb872e0eea57cc55715ef077c1794af586ea0efa579c375088a0eea578c55d0b05113e222844e95df155c2b74aed84660bca575c5b70c72168a574c443027e153c0af8ae78aee16f430a863e95cb14f423d42ef89ae10f2176c2ef08760bb2571c113028205ca570c48f09792b7e160832895bb136c270847a95b71374271847a95b305140b64ad78a0213f455e4ad580e601dc21e4ad383120672568c0390129) (q (ReplayFast.packedGroup 6 0x336601d809299af02c411e461b80f600722cdc06100390e5604284ed09d6186c1ca4599972610fc1e1813d0a9e053c2f58575010a13ac2cc44c58b36015c00042df85be13140ed4cd586160b1c315445b88b617da669c0370c3d33461a9843c999f1a843dc87b5199b16346224ccb881a05ca664c30905712e461fd83f906062e42663c53318bd2e660a28b989977126465ac03b0359329629985449943093c0e74c7783aa31d60308067003931ce25c84bb08f53166181862a986f12ec1af8388982f13ec2ba4bf182320ae2436c24f068921ae184834490d321f420987548b8f17ec2e34867892e0db2432c13b02b9218e07289fa90ab0e2c63b838e90930f443fbcbd90a811a863508c7510d61a8e20f84508d431a844358c5d0d4621923d9c37d015e2bea351c86b18ea107c3508c7310c51a8663a886b083e113c432886b10d2104463a87b3087e05dc3fb813b0d42146c2b486a301ae0f5430485b5029e020c1d6839710cd1a8e28d886b10d2104463a87b3087e05dc3fb813b1942218c63a886b083e01a460b8135194a03fc1c5815b06aa31642dc46a190d621a42088c750f6605dc3fb813b0d420acc42446a198ea2fc409680d710c621ac2c4886d0a6631d43d981770fee107c35086a3182e17d442a855715de104461b8c6719752fc6431886b0b1221b4299841118ea1ecc0bb87f7083e1a843518069182e17d442a8cc710922ffc2918cb517e1331e03482d515de329415084db09c20e3c13284b908f5331617c82b8986b107c61a4cc387360eba660c071012532fe2ae8586997b10241c74cbb86ee2b7265cc111026d32de1ba83b8987301a41688c38996b31d415e8c38996710340994cb188720eb2657c03d195b126c1b74cab86de125c1d64ca982e6029605280ab0039329e1348518994b0fdc20581348b3316640004ca3893e187a650c2d118e9327e0868136993b131c2734c7590d631d45f7886299370d840494c99886e15ba64bcbf107a9325601e836c99270dfc58c4c9182323242302c60507a9324618e816c991f035c1f04c8d886e0eba645c53d0961322629d83210b0d2e962a88ba4990f003c07a4c85864615742c04c8381be2dfa640cc2d0879303628d8c0c98ff0fbc2a24c7d85920ae263dc3a9007a0dba63acc7510c531e60198035054931d663a886498ef12ec30f4c75830e1074227817d088a1a843518867072e0dd457e8163014e02b463a806706c20e2a63ac093003a0eb41d583cb0aca16aa639cb6b175e0d742b483a907620e6c638c039012531be1cc847a98db2ffc2918bf098d70c7415c4c6987320ea261bc43f07160e3c1aa835f096612e41e98c2d0c122c142da86270a82146c633847b15ba0e6461b83ac98cf14dc130851898cb16242a8844f07f22e92631c1e705e531860338365071530962c48c24982f027c60b4c5f8586148c06f8b6098bb105c2274c5b8a6615d262ccb0507a1315e0a2817298ab00cc0354c53802603d260ec115183931462a78c4f8a6615da1dbc4d1076e0e82626c39b0755312e1cc843c8c33046c30c4c3d975e0d7461e463f820604ec0ad4429885218fa610c1130039307612f80d496fb126c1b64b71872e0ee25b6c48115a52da608980d496b315442c1460d8b2e18321b9c4eb06e6183231ac5890c692c362c48b689607169c2ff8415183a2f2a302c60502452ba6274823c8c73010c24f81ac8c6b14ec319c5510b0115fe2a8857e8c630a4415b462b84ba0ac2314cbad176203cc1b6462180820db230ec033006e0f82026c11b009a103a30cc11500390d8e1e283628c2f0afc6104615887e2df2309c11916d9110e2218b708c23112c586460f87862c0a2fac30115d10676245819c84b7062c5ac415f8886057a0d7c18b035d063e0c7825a83b706340ed41d9831a07620eec18d03b90d661a6835886af0d341ab435b869a0d6a1ebc3c307ad066e0c4819a87ab0f0c1ea43d187860f422bbc4410aed056e221815a8af311042bc4575888215d20cfc189033d06660c481988bc717d42f144298c2a10a2300c6330c01164e31985928bf318cc2fc45c38c66170a2ecc6210bb117fe31586288bc318ac2f045fd8c6a17f22efc6350bbd17ae31c85fe8bcb18e42f245998bd616622fdc5eb0bf50dce30983728b3f184c2cf445b8c62116a2c8c6310b21116e30b845a8c1b187422d46018c32116a214c611085117fe30684288bfb183c21443958bfe0e522ccc60107290dce2fe8372800316640004c498a662fce2a7813f17e5311e25181b682bb110c0ae4bc9802609ba5d7c419175d15ee220857a978f11245e34487888a2f22016c02d090d2c8e24e8b228c47065431145cd85261732578c44915e12bfe2238afe835b06440d6436f869e0dba28cc3c90a3103561e580d488ab111422a43e7878a0f9a1f0c3c507c10f961e283e487430d4c1d0436d869e0db21ddc447077507ae0c981ea877b111c1de43b9888e0ee21dfc447077d0f0622383c08b0f11242c3457f889215fa2c1c4490b0509be0ca826e82e3112c0b8416b889605aa0b6c44b02d905be225816e8b0311242c04585889216125f7c41d08a12f461898bee976b0c345e845358a6a2ed25adc19316b52cb60c98b2c988b10742274ae388962b8a621c119063a05ce225817298830ddc2074c3f872e0eb261ec5690761) (ReplayFast.packedGroup 6 0x30ba6d2c2fd064f0c9c2f44967964e2e4c0af8427189d258e188862a928f105416285468c6716243194503928e258c28189669b470b240d081cc9b43088c15c4d9f84c6367608580d499670fe46594d9b821e014a6ccca7314f60f3c4f24d9786f2014a5ebc4910c3d15262088bd68a8718ec2f382da87d3150c1f485489b2b0c7c29d811105a20ae257fc0a915fd339618b8ce4974b114c1fc8ba49b27046418e81709b230fdc2284d779a2221626b8c4cd1aed34ee0f88d3a84b309dc12c416b822605aa6a0c2831a81317e0f78c5e98c310646304d17893635c2611c10d1a2d2e461638b9097330464611419d86262e620c4c18903392d260868b489b0b105c1f04d13883e344a605c29b18152ff620c8bfc8bd3153c17e8c4e8a6b099429a45bd85b617a42f385bd0c7636126c7c5b702bd2f060bd8424969305d45e043b7878a2d2203ec43d00fa0eda6bcc145089635e26c6caa3158a0a045184d8b869e0d4c1d44d89882e2eb26c3c43b0ad921ae126886a9b0b04fc6c1c3010aee36061f7815c9aff0b9421e4d7d8aae15b26bdc449078e0d44604c53b181135e62ab843c9aef081c2734d75858a04926b9c311057135c61ee836e899f129c267847a9adf107c5e34d6d888a112c0bf4d6b896635226b4c447088a21e22eac5d5061235826b2c9451aca24fa6b3c30516b50dc601e849706e117562ea8950836b06540c982f48317062c0da4471832607ac238801c9acb07bc49b409b8012026a6b1c959128a07f449b4d619aa62582662cd530ad917561648405080e33122cac5950ba9357e48f893703f625126aec46709cd356e0f182189ab3163c2b5445788ae063a6a8cb571aa116562ca8b329aaf011c6a64d55808e06da6a9c449088a163a6a8c0491a99353e2e085c9035d353625281b69a9701c40594d498592073a623c049188d351e29985f49a8b111422581829a87009c0cc416b95c60ce40b54d4184fe28d269fc29f07ba0a7269ec02115a534ee03681da9a7302c45e84d018062340269bc387092200dc1b74d35819e01e400e4d33935628841008a7684b3143c12c4d31806e12441c3836c9a5f133424c820b09cd0e7e299839e9a5b002400a80929a57125c24d85709a5329f451b81fb1379349e24e82990a5d349600380949a4728bc4da81fb14e93486270856c9a2b345451b4d0f9a42343c4d481f71349343e0fc8d0e9a4326dc51881f514c1347e0b9817e9a3b001400980f6801f000c00780f69a3709441a24d19955e0b6452f4d1782ea05b268ac9bd03ea299a689c17b090d344604587cc9a1f080450f4d0d95aa31c21a4c24f0691342e56a83910125342601c80fa9a0f00240058bd2884b105c22941578116217a0a6c14d084a055a682c38903960e2a681c03d1a0301c404a4cff867a280a67ec075012933ee01f83e699f300fc02183e099ef0d741c54cf5832a064c17686ba824b10540924cf3882e182e5d6860b176133c656d856c99df05140bf4ced97622eb4068860b808203d21cfc5450c1615d208bcae3022e05cc308843906fa0eea08bc40b022e0eec1cf801c99d70efc1de840b19d310e40b94b6b88322daa1c8c039007a0f820b7cce302e205bc08b83908b0b2f4c2c24971807625c25dbcbb717ab16045ea858299cf10dc1d44ce5828a05ba199c46f0a5d0cc6198833299c70504089816c8b8f171c1ac4b6982822da2670c1df0439337e272856c98db10446364cdd88220aca66dc1df05d9335e2ab82f099ab036c4eb4c21822e30822f1c5e30511334e1878170999f0e8421e4c5998b2334c6678a5299a707bc0fd89a8999f07d44d54c599442316450f4cc983de07f45304c5f83ee29da62cc1f11349302e01f8bf5893a06b2575c10315d630ba5dec0410c3d12ae20884150f3512a625584a9081d2e3e1dd823507712b9e27a83bc940f2b2c54d827b146d1ffe3ff8a1492e3126410a81ac86670ccc50b4869882a17fc2d3854707de04923ffca0704f627fa358c30515ed1ab612882208bc7178c3174605883a114a301c99912e203044df45fb80d20b44605459999a60e2207ec533020604ec5fa40f981fa001c07c439581622bf202bcccf0d42015c0bc83950ffe2ed443f858d0ea6040c09d853317ea217428ec30307e30b3443643958d42015c667858d072a31143a6439587e205e42c68395188a1fe21cac5330276040c5fa8c5f072a146c5de8847058e15ac2a58ae705f221b21f8cbb502f21d5c40183950a46214c163858d089e0fe41fd8cc8872b040c09d841301ba10fc30283d50c06182459385b5171e056a02bc87d00ae1d521b9c2c718b1015e3508bb5199e10fc43480dd02fe0b3435686b1110214cc2fd82c310a2335442f83950c762de458283d50a3a148402b8101020a0dca1cac54f061615d4274824f19ae21e21b9c373027a10fc0a78001811200021b9c13d088210fc1e9860f0c06182404485b50b31015e06e83950a9e0f0c091805706e616b466d437388822e4c1f8857509da0dca66dc13d087e05422fdc53301ba10fc64b85230bf6214466a885e8bf704f429984410d621ab406e843f0a3a14841ca812502420404082805500b217ec0a785990002180c1e945fb8b622c0c25985eb849e07521cac54f027a110421f83c30b4616945c985eb16f215d41ca814e800302141ac85fb0001))) (q (ReplayFast.packedGroup 6 0x2c13780fb19660ad26d4c41b01de36a2770c47f03163b161ac8d338bf2172a665cbff01ca18242da814c976734cc762407d80fa332a576c1450aba2bb45d944d589aa07aa76fca99146a09cc5524edd882a0b142a24e6781ae399a76dc30b068f0b1c1a34d339db634cc0fd89b69db708040fe89aa9d8b28c47628d329db315442c4856a9daf033c07a4ed580d22e0a769c53b0b0d3b46086817702e13b3e072899e9d9b0374575406582ea04441678b0700ca184a765c06300393b26764830105f623c2764c8bb05fe234a763c0611b2d2e962c48ba49b3b051c6ce4ca78a6e329a0b5c14102d5342e1e28d0a9b070e6426c4d81827e2e4c593854f1b0515e65938b930af215ec2138d809d8b07fc4d24ec38a4a14a459e4ec19816379c2b74e4997ea39240d64ebf86a60d3c1d74ebd95fa08b474f4ebb81ae30e275cc2c1058a1d9a6fec5511c1237ec2798dfc9d6f068443b4eb5857a0ad2759c2c5065d3ac673e852708f614ac73e4cd1878e33425c2c103058a2e12757c53105713ab609681d49d57127c61c836e96c30b0c5b04ea99d460072753cac514ca07cc53d4ea588c611d42974ea380ba38826b9c2d11ae53a861e4852e9b3b099c6ce4dad832a36b21dec39707793266272856e87bb0ec41d683dd193135d60818d748a97152c2b74d6b9ad60ac25f6c44717d90da61b483e09ad7146c1498d6a9b7302a46dc4e9f872e32da74ec30907e13a6e1af83a89d33148c5ff8bd907d11fde2a88e0887ab1fdc1ea4bc58802043c5e24e9786f6103a631cb4318c6007274ac0ed10a93a4e18882ba9d2303741ea4e8f8106053260fc1030586307a746c009003203d2745ce13111d3a2628d8ca49d0f2ec41f38419166d3a1624b861e9ce707dc5004329970e39cc1944e8381a200fc07d4d178082345a740c2db0812094c15b4ba981ae2ea273fc3e116fa2ec273ecc671cf72b742b74e79873a11ea6cfc0e71b3d011621080ef008939de1688daa9ceb065415d4e738bde2de46024e71845a3822737c2fb05fe231a736cbe50f1539ae09d8b769cd314b470d4e4184ba3902319c319178e0fe43194e678a36386a732c525194d398e1308c729cc306540c982ec9cbf163c50b4e5d8a5a2eba72dc52d0add396624b84951759395e01c80f698232e9c6084e559c26225231ec63d0bfe1502027c051009d38f61648e3c9ca70cac60d81529ca300840cf4e4f85fe2f765ee85e89b3f051c6cf4cab99560eaa726c24b1405392e12982da8b7b04fc2de41278b46049a724c36707cd28161258a0496f70b2c5bd4d3f832a34fa723c243065539165bc8e438116054a70bc3151c2d39061888cda8b6f0e4404a404586ca18741c88cf9008905762db815c9c2f097470b4e3f973e382271ec53b063e0ae271dc2c515d536466c88b709c730d9c6c44e37873207a426c4e358be61822719c53b057531fe1f58c7e9c6313dc70445e18bc216c2717cc1b065d38b65bc85ef17991856208852302761852715c2fb15bd38a617f8533065a0fac58d4c418a7a3102713c44706ea0f2429b840e9c4b187409a4e238a7632fe18a8cbe9c43044416881349c3f14ac293847a9c3b0b0409f82fb1c3a0fac5bb4e1d85f604fc1608adf16ee38742f84c4f86ea10742cc8389093638342b7484988222122614c533027e0c042a78c29189e18ec31e85e70bfe150413b82da97c30b045f2415f97c2057a70acb371c2a0db258dcb1b0a89135e26b83a09c3b17fc63f4e1b882e2ec270cc41d06ea0e2a5a5c3511695385e16482b09c2b125c10c4e138592258a708c2c91675383e06b8d849bef30b46fb459986ea10742cc8b829c1b125c24683889c1706841258d490432078c6394e098a760c7c2c343d18c0e0f421dfc375077d381e12586a09b5f092c6d74da38496368a702c24b1b5e34c46d14e03813e2bca700c1ef146d37fe24684bc9bfb15bc6338ada9bf714ac2938b9e9bf314a45d84c2f964e2e4c6174df78ada15ac2928ada9beb37d445f82ff11b137d617d830111ed37ce5138a8d04f227aa6dac1911b6937c6231846b097937be25484bc9bdb0b3c6d84c978822325a6f5c111057137a615c82b10a6e09ba69fc1911a7d0d2e16682510695328e0218ca2985314cc2a783011851379e01f8dc89bcb06841524de381a209ba6f0c53d0a6e2b6a6efc46508e6139a6eec4cd03d5376e0c88193042d37665c98c4e9baf162c6e246ad83421ab2554c2cd1ba929b653685051551375612783429ba709346d84dd182060b0c2998b609b9f0ac415c811504dd0fd61fa843c9b9b125424b83e69b9709341a1437986f20e3a6e4c499035907960f282f29b8f0df41e04dc58aa215b26b5cd6b0a81370e1848ab49b8314cc6d34dbf888e0dd41db4dbd83be08e26ddc2cd05610efe57f83bf1b7302bc00e4db788720eea6dac19304312cbe1fc8b2e9b670c046284db186120d0a6d7c1a11a912ef624b8bbc8667117c1994dad83220a722f5c2cd0bd50d8e20c836298ef064c12781e903ce31cc63b4dab87f20fec6b94da98c3a04c26d3c10317e52e0e20e8b82963b0bfc19683eb16392c6617f8b19164e2e4c6d34be384860cba5c2c13f05f62f8a58cc2c5170918de29e837b16310cb629982ff065a2f8c2f684270c6d166e20e837507120e3c01b859a9b4f0bfc617cc4f084e) (q (ReplayFast.packedGroup 6 0xfb405b85ae8a9b0bfc17e886f0e75042606c872b0b1a0c24084873b199204647398cb91e0e338c212874901f20fe43a980e50a4627f4299843f192e188c75a410982b2163406c845518ba3c42070c41f089d036668986a1049218cc06c8e1310b61a7c34e810918720dd407380e1096f149c63341099c26215a06ccd130d42196432d80d9049218cc1688847109a1a6434d83111ae60ac4204853704ce212c070c41f187201a41c58b83008231cc27883be81b30924299813b05fe0b047488e6b02be131458e8b8701ae038406c8109014213b427584b70a9a30e435286a70c19196e68986a10cb2196c3d88e130f5e0b0412487f5898a140458e465b8a66344c350841f17c217d43d7809f07c61edc3da8c3900d22bf41ba8e948b7b153c2de46598fea196c32c8f1b0f411fd668986a11e3a0b4412486330ff21fd461c896301ae1fcc1608bcd0bda17bc5c98b79180a1fec62d4f1d82ee121a78dc31d1e1d3a4629982c1065132e66648eda974b0dcc3504b9988720ea215ac53704d20ad25cac1111d212e161678cb893b327646ab44878d46121a319c2fd17b9121e5f7874d090e1a841248b950ff218cc19688728c672fbc3a68b950ff2121c3508249170a18cc42b4b95974a121c3508bef0e9a21cc12482c51b4a3c6a5abc4f7173127665ab8d3c90df2e343a5448790de1074243486f8e9a1ed4243858d082e21bc06e89d901f20b345da8b951db621cc42b80fd0ff13c6e5c688569e2305f4192805696b30c845ac4ecd99f22fd217bc2c51d990bbe17782f6974f2e9c0914ee188d214f413782b497972e9c5e5445980461162766c13b08263b3275bc0170036052c668484f81b6213a664c32500ae05e46644e7382f22e32427c0dd109d2bae09d8aea9c7739cc4ff8a0103e6280c0de85071421007e08f801f00b52cae20d8bac947700c466048ff80463b82466ce73142521de01b8866907728040fa89fe8f2717240c5473581161cd238bc9a303e2280238ac247140516460f6809885131fac0aecb8110760924144890f0c2a22a421f813b0e2a1c5c70988cd05f6363c0ae8e530142028c08380890116164443b8eb70b82092c0cc8a2085130a243c983e311520b045e685ef16f22cac06b88ff029a28ec5944b2b85123c443c94a3b85121e4c1f188a911fe0b045c0883b179a17c42ff82490e2a1c5c044808b010a21dc59583eb07de041c0848c7f0a8e165c28d84b50b9e386c0db812f049628ea595cb8110760a243c983e311520b045e685ed164e04ec05c815a91ff23fc192858e91ff3174488428991fe0a2406b80db01ba2caa144c415058a04745c0883b027635d471d85a50b4e0be417d85df0be22334488841d17c621dc7208cdb1152094c30a8289121e146c6764b819702244278cc2431c5f022c717814c97033c643c982c5179a3c643c987eb17020b142f785f116f2169c0a680c302412e0606e8b809e333c544884f17814a184278ac41f1e2705dc2284f11987223fa595c8a91656243a787c2d11de535ce0888d72977703c470d4b81921e035c06d8e69115115e617f857887db18ec2dc854f07da2e02262c2ff0af22eea02cc05909893a3e1628da499f7035c7474c89808633ea5cccb9908763222786c1870306043462b4e91859e14ec15c45778276057419583ef0bda17bc5c98b79180a15da633c55318cd30062728d7c87a703741e947fd887e3a42316c0db057e18b40a685b116f2169c2f78121018e0cba316c0c501860cbc60081208b53189c316862f16f216a42f980db057e1ff2675c0b109d233aa169c2d31ba93c2e00680949e1310fc06e814e9e0f05e42434f05821a0c5c62b4f0380c604d2780c4e504393bfe06f8aea865b040c162832c846b3a7c11a8afc9de704347794efd832a0ac222cc47f06b1096e2e485d10366116412d4efb86ba0ea21e0c3230162161c21b843b0782102c0b94b0780d22c1a728c5230586325a664cc5f1001027659684cd013a07aa62fc58d18b91ff60a6812101820cba3fdc4e90ff21ff474f87fa987706540c982f693430f241374979934202d44bc4c09889230225e2c4891ca1042e0858bc4954b2b5c55f85071585287e50f8cc918be294a50fca21146207cc50f463d8a6618f46d94a8d954a27aa13dc27b04ee0a04511427b944e09ec5464aa598762a9225dc0d1060609ba0f2c01d168607920d4c4bb0352074a60cc43f183135560108d5516ae2b4a087c10f1d8d076616681d89df30cfc5014c2382220c240ba8c2302e204cc1fc82b89def0c2c08c82cf02ea338c6f44ef5828a3bd25f8c2c9063e14ec5f84c4b989611ea77ac31715f13bce0bb841f1da204cc0b64ef1958e28dc0fb8a669ddf0b145f24ba385fe15e45d14eed80ea3362775c08f012200726e6c119030e05b26a8c30503d532566e683e717620e9c20c8c9486df12441b74a9983da139a13ecd51033d09e613c89db146a09f4511427984f2279c13d89f884f30a1413c8a989dd302e44d04ee78a22145c151450f80622c520c7c50f031d3b9624482850056067a771cd031a020e2a547c32309ee02c467549ed88422d2c00e805f071527a64f4827f04f22a3a4f4c9ed04e627a22caca3713f609e454d41d9860a372a09bc59503b104ce09b8133009600cc69a4a8b87960f1407d4a83950614fc5454cb388ea) (ReplayFast.packedGroup 6 0x1fe625887b68fe70a344ab849389fe256a1e3c19307920f1c24947bb88620f141d68ca28f6f064c1e483c7099a126423d4493899a304a146c329127a08cc49c828d004a09c449a8923009207ec6a78198851b1edc14c828d065224f40c984d3092609c4119894912ba24ac4aa89231272032c6238b31031d124e1e483c7094e124c23d47b786521ebc49e47b583f624d23d7c3ff080208c415c43298f6e0af40f882710f5e0a9449a8d430b8217444af83290ad2255a3d7c7b505261edc4ae87af0a7e25523dbc2c9129500960138025124d1ed616487b187fe100415b47af8f4206f44a147a18386030448d4757806e3a120d7c047035d1d4e019872a8ea30f141e58e568e9f24ac08f891a87eb0fcc1fa474d94ee26ac0fc8a528e970a2447543b5888e0ff41da843c8e932a346a089db050227e20edc4c31aae2ce40ed42e785ce35fa39dc53716991cae06880f68e3b04b47858c548e370c6c57645c7805e171a38cc05d1b350f4e20983d28d57120c1ac455f88261ff226bc55f0d55020604084d68df3065476146dd859235aa365c2cd18ed1ade77e8b3c80030d3400043d588220f5235ac0431d551aae29b8e648d5314f474946a79bc20ae2352c55f194d1a7e0188b5e8b8f122c2e381888d3b121469e469b823237a234cc5c10b9206c21e0c4f70781038e1868b94811310fc04480e3029d1a3e22a844f083e05f2336c2cd06850a6e5d6829b07c1196e148829307cd19667868ce48c9f0f3c4fa460d848e26aa2f9c421069e0d44034838a8b5f344c28f45a9883214761a7800b003614741f0454d858a38b45b9451d8a3a2eb228fc34f0016006c6c28d890a3b14b407a44eb94ce29f40f98ac6896b0f1c1a8841b1811121e6c28c0b1b1109ee13d8ede81fb121c34780fd0e3a319438d448782b203f438e871b088a154475b80fd0e3a2c3438d40fd8e3612d432780fd0df214742d184eb0d1e35d4243866c89d71c6c23186dd0a3a16b431284b50c9e03f437c834f058a14cc20a85450a363624275451d81fa1be45c9851d0d1e118c2f486dc88c7155c231451d964e12d432780fd0df2040c17f88650cd913ae38c8b730cd912d625a871d01fa1be4275868f05fe19b428e86cb04922f7470986dc8a3b03f437c84b50e3a13ac34782ff0e360d3c30a8e911c1e1c62275c66d0e36107c2758719096a1c7407e86f902ee2e3436e85e90c762c145bc843f17fe1b2c5d48b7a89d712d438e871b01fa1be40bb8b8d0dba17a432085f305fa30c456f86ca896b1c6c20f8d7a88c7112c0a28cd081fb03f43278d130e3503f607e84b5023a1c6c2ab834f001611d400d84630b1a15ac07a8d850a5d12d61b980fd8e36344c32784b50d961b743368bb50b1a1c7407e868f02f23b6a25ac34f0016006c13884eb0e321c6c2c684b489d709c41e68ea50a46002c00d866d01f603944fc44c1919a27fa25acd85178203d2243c34f01ae03746c2871888fb0b0c6414425982205321a4c28117890d1e28a86231b9e006c5724329898234ea159c0b713a5057605b896a821313a404f83bc80b301640844121871e0e341b08b4a821330943dd810902420c740ae8d3910f505763dd88610d6e1ad47878757058a04645e685ef16f22dcc43f8b8102ba18b4429415d859214b415c8e390a7a30b473e4121984a1eec08486b50d6e200c09d81210eae0acc1f184b71c2621fc430843f05f609247298d8f0106027c43d815d072e2bec1bd8add07590ace61288030f760424429861510fe0b04090875705a2044409d824902ba0acc15c82f91b1e29ac04f887b04560ef2159c41f081221cc0348cf6824304ec0848c25082a0b140818b7510c2384c42980db0c2e35d42d185a5164e2de40ad80b70299042661286a10b1a344c18481091006048462e80568243344c3ab858d084a21fc60f834710a504266898757082a16347838179172e3b6c20b813910a60acc43f405980b21a8406cc58d1d39016602c80d9064a05f4243405982120c7402c82bd058a1a842c681790691016602c86a10b1a05e41668a0a80b30424777812110ae0ca40908109033a34e402c884a86531ed4090c53302120364243812106521e840be8da70b1a14743d843298212048406c841d090e0ca43d78f070d422f843d88d390f6d0ca61948f07033a1a8477787b08243048425b8487083a042406c84450652046418e819d1e0e1a8477782c90d3e1a7415c83ff081214f442c8c3715ba30b423d8399087a0ea41d6814319350ca60be8c5f1e21048620e81210d4216342274121890e0364192817d021214cc777832905fe153404282f90242217434f869d00b202c41ba8c61022d04860848eef06520bfc2a68d3900b1021606d843f1ca1016629985a91dba147c4a3847d01b60b1420a8249179a12d430b85ed0bde17c40808b9316f2169c0a68c050242021462d84eb0d561aa402c454d908e1fcc69c884c865304241628533082a0ca406b884f1c36146c1248b1a86530b14299832887db036c748410981b21cac08486a1088a0fb412486330e96155c709874905820cbc2f78b0517fe1d4c3a684171a1630f43a743ed81b21cac08486a107da05f418e854d0e9634e43a8454d8a9e04f45f282fd0bd20af431d82b10bce392a1f6c5330d4210943a9843f0a9a286418e83110e761d2c09d85f50c66)))) (q (q (ReplayFast.packedGroup 6 0x61c12481710f3639c471e80f91162036c4ea40a7801e1df448188fb1522237c195841d001e1bf437d88ed072e2fbc57e837502fa029c056819d1af203e444a83cb0ffa007449483611a092a461618e54920723ec00788bd184a0cac00788f5001e1df42998da7104a237c1ca88ec91f7003c47948cb849a336c0ef86a7113f232c577480b99fa08623f7c0031e151c8621b843905e11c3e166886a801f003c195434b886e10e4358400f81b20d2c00788d50e1e0c141678dd48e1f003c46a83050aae0d2c3f788e710fa022c12382cf1d3a0d044a2894313562b5466c89e886971c3c3f7834b01f222c466a879a8e1f1c3c0bf471f8a0229d2387c00f11aa0c1c0a287210aae0bcc178826704d21b2c481434b801e0dcc46a4337866e2832007c0d9001e21f4387834a866f285c19b8a028e1f202c38782cf0e421c7c1848c2315222102405c2470e1e05d442083010fe70c2462b8ab486970d2c387cbb512310d2e3cd887d0696091c387824f14051c3e43e82470e1e0cfc19d8a7c8e1f21f412387ef01160c2c390871f049e29ac4d582c313de27a44588cd9034e050c43d400f801e1c3c00782cf001e374c3f98d9512311fce0ba88410a6617d404f891315fa240a007cc53001d0d2e3cd8dc11081003e007834b058e1eae2c6886a8d5b0c046e1400f86960b1c3cd89190a66369c420830b1a36372c1a582c7096e13943908b7306821ab40078e0b18aa368a356c4b709ca24643cd85331b4e210418587211c1612dc2728721058e06846f286ad053a14ac048808f04be073c35b846715c10d2e07c880b0f561fcc2c6834a8fe71e6c66a87ee8f57202c07c87ab02b205fc2c684e50ae215b421b85530a5e34ac1d447ab8f561fcc06d89fb067e23ea3f9c79b02f21d0a3d5c7ef02f21eaa141caa713f61fcc14186231595202e45888b30ec63704405817917de227a642c1e31b05320e67180a502e131ee04582431ca51b760888eaf0db931de4218eef1049319e09e8e4298c30cfc5064c57868229c2629c4e51bad311e1588da304be018c02e8f16986f27a45d946dd8dba06846d1812d054930c603181cc983f0b041974c138aae0c4412e86a905da07a47584c118306285a487c51b1ab10c5671183151736134c73085570a7213dc07e8eb0921b093c0bf83429213036c47dc2c313d5239e272894719b609340ef88cb96460862453c34113c920de18882ff14191e3e2058c568e233be453e432b8656243203ec55d00f91c3e0bd824d1bd90cae47d870f106e0cac66688e68e1f1c4448788fb083a3c1c38788e68e232ed42a8858911ce1c445b3883680fb0514225831b190a01f45784711921a0cae1958c25121d1c3e387883706570924195470f8e1e1e3c16282491b4a232c69c890886570cb43c7871104920caa388c2490e1e20dc70988a705821fd2387c2d10e1e1c4427f432b91960cac17c82fd0c6a243a195c32b0bda2e4c61285e9121d302655e8a2f040226d25eec3090561213e00c8009025e03d23fec84f0ffa1cc25ecca3514f607ec4dd4a9b94f607bc53247f38fe62a6a541c3f707f212c2537ca8314dd2f2e2ab82f494c329f45308a66979327fc5e2ca0103de280a5e0ca671c0229f25dbc35106a60ee407e4b3f94d626bc0ff8aa284c7098c59f4b9580ea2d6c26a856c970f01d40f545198aae09942938ee70a312e0e017848b04f92e065138a5703de29aa5bdc84d0026001430583e70832219a5b9c009003203dc6d64b558276040c5e58f088137005404d4b4d94f626ec0f88a64969729ac4f2827514d129860f889bc9353251449f81f1123d1d363a689a914c207c44db4a6194c226a60ff81f313512cf61e2843c967311dc29b801d04d61462598c009003203ea238c07508e12c06072843f15db2c045ff4ae5858628220b7c0a502dd2ace5978cec952b106c5124a9186022832546c5c91aad294e05880fc944b18e47668bac9433034c0a549e9839a1a7c0e68a3b046d277600380d316a9214e4f4885313b9282e09681cc93fb022c0a649ef8026001c04949a1825a00cc07a498b88be11845e481ea92d7022c66544258586036c20a842492cb213476b8cce8a7313cc29c8cbe92ab004c6924949941227fc13f89d6928f155c64c4927953a28ac493828104fe2acc14a89ee924f2a7451582731521246e2728c3e919b03e4395829e8a93148c2a48bd907ad01f61ff807c90ff0b54781487b82320c7465446219b12188470d487383762cd40de838e90df07d449a486588ba35720edc06d03ea076a431c0fd176e13e2430cd01132d161630580f88ab7262c4c082d9130915662ac855b173e161242ec7491bc609ea42dc193047121660018c8690af04f466e4853945209d4512484f81ca036c3be484d800a314a423c84704f5212e620847a908f04bc13c4803859a32823fec0df0fb91fe6248848f1759049616181248fe709d44fd47b59a322a520b6c10d02ee05b23d0c3cb1341140e1cb8c7b187d13fe18e8ef286530c5c654428d81f2218a012c939065209c427f80250a061e840cc85c10b920a345a08b3309462592194c329127a13fc3f983c7094209c401285030f4206642e085c9166624e23d0c4ff1269140e3da84ff851a256c3fc87a1051a090427f85028ff31e841468329127a0ff41ff87f88ff725544a5853f12b9) (q (ReplayFast.packedGroup 6 0x396a1f6c059048a15dc319873c86ef191c028852d175e0d8c1778e690a3e0ddc1f68059048a18cc3b543ed857a03ac07984e51cb610ec43d831d1df90dde2b98c1486c7384c02842ef80a22bfc144805115fe14b45d7878a80fb105c2968bad1cd203cc1e28445028a155c577807d0992219c3b8836280fb051457b4051864a18b4177805106ee01f463288a91dde221a03ec75f00fa22a21bbc6a905df0c94177817d07da0ddc29982491c9a17fa1bbc32506ee0bbc056858900a20a221f6c37700a20bbc19280ad0b120a2456f874085df0ddc028878305de1e141f682f91dde1054124861701fe22c4464478580a2319414442ef8f06036c20a837705822ff4028851f082e0f1422281450aae0bbc03e82888f0701443c18c65058230023c1c0511a721e32177c3ed05f230ec08c8c4109ae0bbc1298ced0a36178e2f18ca48ebf14cc1248ef50bfd01f62c4807c86ef0ddc3c18b190ebe014441547838ebe014420b832502fa2f1c144475f86ee014463282891dde230c0288d3911f11aa6028875e86ef1e0c028c51f082e0f14222832500a22fbc6228bfd16d62ebc1ae817d187a213474685250ad20ea41c88399184211ec1bb84a90711014619280510c59191e192862d82fa2ca2028cc650c8e0b14028862d110a2f94451462d8c5a191a30ec39713aa3202028c1190a3e105c1e28445028a155c5e8831309ae35e461d8b57073214a423d86a90a7a12a4133840f00a23c5c30e8cf903a2089417946478232319428f83c5088a1e1415e82c11d72191c1248633063a0ac43ac8b570a2a0ae40a285290a7a240a3c2cc650f0a3056736876a8f0b0f140a2855717da1e12606c2490c2d3006144871d97ca1db2355c0310e3915862b08e3687a710fc1e9402380461aaa3eec00f0fb9245620d891497ab006c65949799cc2318a301c4131dfd042e203810a877f0b3c611415d976e0efa05dc60312f202ec0ae4ba995aa16da2ffc2c5065e17bc2f88b790bfe1e747338edc973f14f46494b739c8a17ba5abc417088a0f146768cf30d4a38e40a381150d512b7e17f82c11d222b7c73580d70be20fac70d85ff1d112c467158e1d0bde146c5bc8ba91c3521a62ff88691cce0fa2243c639090d2bfe2968ed895ef155c1e284450a5a396c2d58d888ff3308448244bd8ff212f21b4c0f306d12b2e5658c4495b3155c73089ed878a1114622835d008a30f456a89ec95972dac67d8c3c952310ec43d4a0f81d2367218ac31517c5278e0778111063a320c08680e9025e37a24eac4470a7a3a5a10dc39119f2086a4b3c2491c9d15662ac8bd492532b6c72d46a98d520bbe58782ef08f51ece3d98b4317d9245607783688f1f0e5c18b80b10f1e0eea482c145062e2412489cb6509a1241661d8ca892072c3c62548ed81d203bc05248d780860e32467c3bb01f904ce20f810d02ee0b2c18e8c911b263bf405880fd0265080e0cb82028ea7092c1648da305621d4c4f144ff859613fa462c43b1ab11fd63fa829e917b08044d148b3895e2c42455c13b05fe206243fc13d1831210e0418f00907b0434635457785fe15da091c12301863c22417c3b1075a0d7c637481998f601623facc0d05391e764fe80588f37023c0488c2119511e563c583950f311dc60a2831715ed1d8e0588f048e4b08945334723863a37321b5c36b075114d629385348dc303b443f416f86462d5c67180fd02dd1b364eb8a0f079e2852302c5510b0d15fe2bf84dd17a50f461e885b08af313dc07e8b9e89570c8c64140a7814e15e430284ab06222dbc70982d10562099c366882f00d230e407d80411c3220f2366c31105a20ac41338efd1ae610247098d950492107c37082c111661b3417f88ab0aee2e8c06b84e91c423a8c57f8eca8df7378444f46e184921fd420f89050dbf01a461c80fb00820e2a302c5790956029c124860505a21bec31986df0dc213fc40c46fb85a2365442187230e4a13fa302cd950c0a0caa32cc13b05f6394a302c13b0492181446b82ff119e04265d181091b1d181609d824905f618cc6c78915013e2bf448245798956029c00782491b2a24642c7863311aa15e4420810d028a0c5c0b980b1122515e631988d5001e056417f8c14895723ec053800f0956209437e86fb1e3512ae00780a7095623d447d832b0af222f42ab841f0dfa1bec08888ed0cb21d0c3b1860516e11d8e05786fd0df613d4116831105a22c84158806304ce318a3a1c3971d3e13c427a8e2708f62b7474d465995f618162048d728af314cc2fa88ed0656027c57e88de86370c6c32c44ab9b2a029a18acc1b029902b60be8604814f02b4053831509561dc42bc87431a721e522bccb0d0f3a0bfc709876315be17b42bc896709d21e5404f83bd065512ae6128bdf0f390c5605380ad062a12ac162819d1a723bd402c8be3011617bc5bc814d01b622aa255c315014e02b40078b0d02fa2fbc1248905065a20ba18ac0a7015a0c5425588c50f360caa458c0b119d22bca3cdc395119d12ae6328eef065624141ca8914862b029c056800f058a309418a88191632235a18acb7518ed02b605680a70f360cac00783151232163c600887d062209141968ad910810c5605680a70f360cac255800f030e09245c688410206185c18a88b0815b029c3cd88d51dde24642a882c516ea210400781190642) (ReplayFast.packedGroup 6 0x206417d8e6f0dd61ba42a2841d02221d0a101c43f000213946c58c3f0106023c04886590dd215144638619083e1d0a0d4c24900a2029c21f8109000204ec19288d31d92196405c8d8e82130144053843f0822000409d82490352016440c808b1c86042417c85b10b660af430385d9065e09745cd87f503ae080a197c051014e10fc000813b0352016408482bd161a206417c8efd02ba1b541f688af083e04446b983ff0a6e14f4144874306d506a672081a8862b0c440ef85ec83532c340ae80510622336c45481df09ca0cba084c13b16e62f8a000c577057a140c000841f00a2029c21f8109062a05741248633100a1a0433f8111096e1b842f7842705f20ac463e825f0a7a204c03481a906ee205a2bbc15d02120c54281857700022f942f7805917c617a440945ef9b4601a4409457797ca2012281ce1300a205740848315000215dc15e841f062235cc158840904ce1b7c404436b8aae2b741cb87b306d6140a2f6cd7304961bec66d45779c260004084831502ba15dc02c8be3101217a62f78b791d761e722bbc15d02120c5433c867b0002107c028844503be2024088831119b62be4134843518822b6c197c24b113d000602880a702120c5419782490c661cf433e8000865f042418a832502fa05745f78e1310110c5678a832f058a014405380dd0aee0cbc2f4831d00a2029c06e8249058a1d4c1248eef00a2029c0ae83148bd30144053832f058a037477a857780b22f8c2f78b790f390cbe197831d02320924319876b11621dba2a6cbdf0eb10cbe0ae819d065d109e02c88191c8e109c1afcdd90bd90cbe69c87608213309408443158eb21ae4000410980a20d7c053843f083e042418a813d0a9a15dc02c88190486319c17c8b790bde0cbc15e8efd0bd21a5c0888c7d05621b84204853d0be201a461c81a9052a30b473e88548be30d7c0848315027a0144053843f0aee206417c80590486319c5bc85ef065e0af477e88330bd33b445298ef28aef15342bb88330bcb01a46d14577849205dc726454d883e0574789880e862b057418a86e90dd613fc40e435f80a2029c21f810906be0164121854518ce2de42f78eb300a2029c21f813d0e8e31ec17c81190f1622c43cc45458dce00043ba435f80a2029c084835f0a8a15343a3454585120144053854d0f290fb612483ec86bf01440538775103a041428d88c70512107437586e9088a139464c8433086e154c2aa83a9075a0d841af808f1842212a290c8cd1bc9041621f810482132c340848b6f02ba384c4074109961a151402c82450a8a0424290815d00b2067412183ec8a8b057477a8e41101d14863a3869500010fb63b386d100010f7e6398c750241041606e82c516fe0fbc64b410197f61512000c2c501ba10fc2088c03065e0fbc08081050bde325c5bc8b050a42053400083d282bf1854053415d858201440538bcd1c6a2ffa084c0a700a30f7c0af815d00a20f8c1248633110e01440af815d07be092431983e307da222409d82ff02110fb61ef815f02ba01441f182490c66201435e86bb021a05dc6d4823487bf057c02883e307da0d8c1ef8c4516d62ebc2c480e90ac61b4c4f643ed82be01441f18c2511510f7e0af805107c630944514315900a0f7c446415f82be2b7c18a4235821a08d218ac15f058205740288be1062a2f342f78b79159620540bb8bee862b057c5f0815d00a2105c789881282bf30940af82c1179a17bc18a828882bf0fb409d82c102ba01441248bcd0bda0a2473788c70bca04440af8b111202027c2118afb05a23a02278c37d0e310f7e2c483de87db0b045e685ef16f20fb45658c2505110fb61f680511b2a20ca1f6c05102ee2ca211ac31d190505760288a0f0222135c1f18417078a11140ae83ed008a2ff4620823509e217cc362837689e301441f1815d07da283c45282358aae0f8c1b189ed15b208d436443ed82ba01441f1889b02ba01442ab83e3078a24541b1889d0d861eca1b1c417069e362c5d682ef8ad2113a0aec36300a2283c08884d705de105c1e2844515be0fb4346882b0d1601145fe8c4108f6057441a43ed8492307c2f78b791596014448a836315be0bbc2ab83c50d121a1c3d9882c86ef11ec0aec4f102b90d8e02883e306c62c34454805107c62c341b186d50da6155c1e289150f6622ba1b1c249161a307c2f7828916f22b2c0288b0d051224542ab83c50e161c343d98900862b2de456541b59df610e40da42ef96de01463238363082e014473480d705de0ddc77782c50a5a2eb41f68baf1c0a01646bb831487db014429683ed0c421194230845d1cd20bbc1bb853301d603cc28f887b0876092449485fe87db0d8c0288e6905de0ddc777853301d603cc296851f0db221ec21d8249193217fa1bbc05115fe0a2402882ef082a0b1473480d706ee01641228c0307de17fa1bbc05109ca0bbc1628249065e17c416488690a0e2a8a0a7c423029d0bbe1b182ef00a239a406b841706ee15dc1f6852d1c0a2eb22a1c5e905fa150a2bbc37706c60bbc2bb8059048a18cc3b6457786ee0d8c177841700a214b45d68e690a3e0f14222857717fa18a472d84dd0e3a0af408c84b7188234fc23d462997fa03ac07983c50c520af408c8c411a7e30b2314c43b17ca192443d457780a20ddc73480eb01e6105c2968bad0a3e18a443384651522))) (q (ReplayFast.packedGroup 6 0x2d24086817505ee0c2c1678efd17aa01946e9887085ef05d4086841b1b520c2c1678b8502e23bf45298612851b06040b780010d42225c4138ef5117e04f41468cdd11e50a360008ef50e0a1c044f18c3911c109161d9840e830305bc000877f0eca1d143aa8ef50ee604f40c08cdd001d06063c4841900021dfc12683c50616046422586510ca61e245fe8c410f2e02c46df853716c608da0b7c00102de344c78a880710520914408813d0302337441241818002344c2998811078a04442a786830d0a107c222881f17fa31040c085ad172615d441184e906ea36fc1dc85371cf109160008d130a66201c02c8245104a10fc072852318da0f5415e84b30222092c40f8c3905ee2c1a144c0af09e109160008d130d0a0c44507881f15b22082121c0010e0e1c2478d418180022b2c410416f81b2000439f831d023200043bb88b10ef504260bc8a1682030c3c08041058a6631b2080c2cd0d350146146800e800304142a8800100a20404081813b058a2dd45bb82f91da6042427b88d08213042470b8104821304142a880510202040c162813b16ee0be47698415021213dc0b782450c2d05be00088ac821304040008051020605bc20a8c0d10a104160008051023a0c9408081590302040c09d816f082a0b145bb82ff1bea2204045824316aa109460180a7116a035c2968aef192a268a080c1090aa2000408281010d261a4470484f309de3ac441c41098002014408e8325021204160808bf1020909a64d78a6b03f6289a0e8c53d05710406000810103a2203454788ac83a304042a88e0909ee05bc0008879048a014406d82c51c5d0406144810100a20004134410183a20c94028811d00021c8c21d8245020107460b7805100022204777885e8203014420a82c500020c940e8890f02010a260b78051058a0474000832517f2203440080db1e3105be0b7800100a2092c08e8325030209245014269908a3bbc40d420385f20a220e8c051082a00041f785330c2e22d20b7c16f063a0464082853b078239d407e8dfc820b0c940008051023a1c8c21d858f020a23120b7c00100a204741928269030e046418e853b1cea000419287f700a204743918141087604e45fc82c51b26080c0b78e71010600c401e803b00720aec0e8862309660f9c0538b030b623c22134c3250002014408e8268820b2f3c28d8105014d0ca60d0852085970b440c18be68513146c4628af884cf17ec41842358ad2356c70f41578a6a14e456e8aef1bf6158470f405180a23654000832502ae060c00083251cbd055e144805100020ca40ab8e1301ce099c37240e7821a0c7463e83f90dc20b2c77e80e70469099e121863282af0ca400081570582090c319888b0ec622b20abc32903da0c742b98001064a2f94168826702ae1a6c4f789ae84cf0c741688efd056204345dc87631e0a0d7c133855701fa04b44768d09120a00fc6188225045a163c52c8aab148628a44d881db13110ca618e810d00020ca416580e71dfa31f41b583f90d661b8411ac235084d0dae18e82cb1dfa36bc2f28df106d50ca618e800106520af416088510562094c77a888b027a153c2a14329863a14cc086844b00022f94194885f0dca1b8c4458c6d11aa0f1420d89e305a230e471082b10572018c29b853d1bc237e473f8c2d08f6078c4898d8286530c740868001028a2ee43b18f0501fa0b441af82b11dfa04b413388ed065200fc61881d3049612cc4288e9910f9039e073825f16d10a2614480511b2a00043948727021a0fb418e82cb046a31f415883f904be1b84213cea31e2d08d6165831d021a03b4073883d046a029478b8409025a366a1f6c08b00021ca439381ed116a0b04665891908360dbc16889ae86df112c4f78d0b07222a421afc31d05a23bf46b983f90ec603f40a2810d1b3a04d4031887a851301446ca805106be000444087270e520a241b5c2cb063a043462342898002236409e87290e4e22d466e891913c6000446c813d116a337448c828916d6241a1afcd9500023bd4440432f83da07bc0f889ff1976268a190c53f14e90c56433822085ef04bc756405185ee014217dc5511c610bde17d800105ee1d543a2808b048604ec17f8e531c8e108c1af42fb80020c940c382f70eaa090c3198b8d0ee50bde02880010ae60c94134c58f030e09245024203951e03f4190853b023239d42a88171095639c411981a3042d05762b4821e80a301442a880011c621e5a084c1811cbd01463cf80018002042417f8533027605640288325014e092421f82f70c6622ac101815d04d20bec2f288c285f705f45f7876a84d310fc20884e51b1609a41cb8c3f0752020c047809106aa183c06b82c9034237946d6829d0a3632b412f88490966166a134cd8b0db61dbc20f8111059606841258da30dc2088402e808f003a039c12f829c82bb080c084800100a2029c21f88ab049218cc17f82f702ba22242a686bd0d76107c08882d1110e092c27283970e8630fc1d48091166a0dbc0e742038212000402880a7087e22ac720810900020144053843f1156092431982ff05ee057410182fb0622077c67a8cdb04d2092c6de889f09ea1b1c56d42fb81fa1b2418a87608407104417f853309ca251c28d8b1b057a0c440ef824b113e0ac20d4c43f0655042661282890352092402880a7087e0424000813b0406) (q (ReplayFast.packedGroup 6 0x19402f80b701b2041402c8850820b036c0818415058614cc09285a30b4a16745c98b790c5e30142a385010ae9036602c8880816f0524032805f016e041406c811d02b237040ae888a8293019402f80b7020a093406d8103058614cc09281490b46169417c8b2717262de431f8c05013e2ba42ba4105816e041406c88b4820b019402f80b701b2036c08182c3084a049408280830b4a0be42ef824d122213941108197050e094c6dd4105882a2baa05bc06500be02dc0828001112e036c00082c31b8237440a48203117d0526081813b08862bac2118c26820b04740ac8105014e03e406e817d13ad041608e81590c5902de02f8065000222640008425010623ac2728c3f11e1017e0a9815100ca02dc440875500be217c16783010276153c6d9863b0bce0cec16d405f859e044418186b310a204ec66e800f0836283c2ab8a25020a01144bc805f1b2e02bc43c410583a212f440140b782a6054403280b7001e041409d8615034904160a980b7001e05440a482bd059e1e7c08287648293054c0328151016e003c1818e610c2a1d943678111119502de0a9815100ca05240ec82cf03b204ec05b81a5916a222c299854f060236cc31d85e705ba075c2fa809f0612093411b40b7866214cc0d283011b0217d42de830f0b5a09d40a68251016e0d5a0d2c1110dc61b94128828b06120ac40e88951124e37a40d280d304d62344616847b073a2cf21a3c3010b7a0cee1298bdc86631c9c12883310517044420d82f905620d146f482b9000e03a4069840517b637e41f08c390ac60a2c1a343318e521c9c088841b0612249c4a882b103a237a467c81a504d603a40698c2d08f62f6c1f08c3905172cf41cc8b7c83b31e7c3b9854f02760c046d9863b0bce0b740eb82db0eca2de4198830f04ea09440a688430f2105260a9815103b20c0c1678e61141e044420d828b0d9e09340ef8cdb15f21a9c0a48aef0436007437c8ea3167601742338b21168a10241c5428b86060b3c730841b049a0a2c6e9846b06a20d3c1f0812d07162c82198c33106750d5e3f98a0285170c0c167824d05150c3e5048aa706722a720ecc15302a201940ac815d82fe07620a9c15100ca05640c18e5e82a3019406c805902d60c3c0a8813b000205740af8883112a360421f85ad02a6224c041891b11210576000815d110636042d68891036b2b2c447415d82ba14cc1d98111078218dc0008bfd1b7e17cc29b86f5117211ec2fa839d1c0505762728d8b078a044420f8445000205741cb8c3f1df60ea40418367116e1bbc1808c491b0216f430e86250b5a30ac0a6851b04ea31fa0aec001117636042d68acb11b9054602c800102ba054444a8891082210fc000813b09ca251c28d8893072e30fc1d4808306aa0f440a9415180021afc3608557111e0544448415d8276057466e80a682bb016420f815d08a106061e28ba882bb06045078111083e0f0431b83b3008a31142f981b5032a00540c881930b6e057442341b597fa135c1bb418189ca06d448a8d8b078a155c00086ef03010c3e0ac828d800205f45f78776836b362c2ab81b502a106063d988dc82d700043c0874b000204ec44c8cdd11ea0f14088841f0e121c1c22288e317fa06040a8c9ed01d22daa032c15101b201944068851059a05aa0c0cc41185905ae1858d1b1dea04040b580b111590196032815101b2060416682c3023a05fc504418180ca05440c0806502a20c2c06d811d059a0b0c5048341061e0ac212ac11d0519060616182cd154d054603280010d42060444b88070002226412a889501ba10fc2998ef5110604f42a781510b5a2e4c628857505f213a4125823d0162224a12ac0011122000435f86c107da224a0c0c00100ca0d7c47b8255030223ca12ac06506be000441386a106d60af4000811d030e2e3445f88e9000223dc20a88e10a9e0f3408e81870dfe1c0c06d84e5175e0d742c7851b143628742f1839f09060d5c25f825509da116a1b5c2c3023a061c504435f80020d7c414811d000205f40c08b2910490d7e00086a106be3bd41ea435f86be0004350811d082e0f1408c844506d631041f78119078236fc15588b087df2ff428f84e516d62ebc1f78e8d17d10fbe1ae8c6886d7047428f80010dde0dac46d83ed882e0f1408c844509ca0e5c61f845107520e441b3861d02c6059408b43d5814e0604000885711810f0600088e48773000445d43b38002236a1afc3b305860d7a1d9c11d076603e448443b380021a8408e80db07723bd416189eb109a0b0c06d841700021a841d9854f078216dc4d780c5049629aa1e0c9eb0a6613941ee8aa3010605342d685b11726305c43443b3916e22e41d988ba8773000447188eb11e20ece27283971df50dae00088dc86bf04740be8a088677318455a430f93d603444f58a6b01ea268401c8987018226ba17bc33d0676285a146c00f01f203744fd41818a6602120b7c0cd0c1501960b78181051a0194400880d108a14cc16782f7108210fc072852307aa12cc6e983090bd6200c158812d164627e217bc2cf02221a4c4068691078a106c126830910d60a2c15881d11bd20ae400380e904d6034c2028de117b637e41f08c3908f613442b18c8516f90a2e20d8111141e077c66d8af90d4e094c0a48ce115de086c10c801d0106146c0cb8ea301ae05342f0828a80cb) (ReplayFast.packedGroup 6 0xaa4207406583da025a02fc05f0fd2019453e8a17049205e43ec4065942e05e40328169016208b455a8b590fb61fac17e87ce80cb046418e8173028610ec1258d870ad6377424a8c9d047d014606280bf018e014202fc0651d3a017a032c0e100c902de5b2843c80cb30440328bb51a261f4c35687f080cb344c3d6405f82fa285a028c9d310c226f2022c0b700a2011408e805f03da0394426806481cb07b44fd80dd01ca095462e808b137a049404c40e58002225c62e8894816f0144022805f023a036c4fd884d03da0196638810480a30194022811d00be07b400080e5112e022c0a9809900a2000444b80b701ba003c092cb6b1141039608e80010b1a226409280e501f10496000858d011611140f681250aca15a470d889501ba24ac4cf837115aa024c018888f1c32224a092c0010b1a022c08e80e5112a03740a689f50b5a16c45c986070abe13f428d854b18b50396000858d011607b409281a5112103661cc8b2d1aa21c82032c04501b6047402f806501b2055407c800f01ca05220aac05f008a047406d806501b207b40aa884d18e206a40eb85650ad2379c62c8ddd02be05fc0ecca03134607ec4ff415f860a04740af8145067e2acc17841d783da1d345d98ec10aae13520d4c05f008a019408e80db01b20cf41a08ae482d726bc51381f514ad055608e80db01b207b407289e502aa27d42b483e7192a18e44cf81fb13b505560f681fd03fe07cc4ed8155133d039606d834113ad019606d811d00ca03e405380e5029327940b5814913e905ae0f681fd03fe07cc4ed8ecf02ab3bb44f040e5823a019405380f901b603940a4c5690a4627e2072c11d01f2036c0f680e50c7206f40dd89f113e6277c47f897681cb047407c80db13ea276c0fb89e1044e13f44fb40658b1a036c08e81ed090e0494032814902aa03945d94155823a05f40a8ca13117a27fa0a4c417078a11142b285691cb2362467980cf0b560542072c1ed023a121c0928d0f044e07b42438d0f044608945718bd10d36071c55240659c3615a403240d983da061c04589d700a2268a05bc247114e275a032c9db13ea08044cf4051909a31c2022c0b702aa0144022806500be0b3c06c80e5068e222a072c1ed0116054c08882cf0aae0c0c0a48039006239dc09a40d9816e014406c816b01ca003a0b5c13b1601039602f815503da2a540aa805f00a202dc06c80e506120b3c77e81a881cb0b3c09d81ed0aae0c0c580800f08362a540eb816b013203946ea4153937a054c4d141d78aae07b420d8a95122a05ac0a480e513450526049807500e60bca072c9bd134a0d041408bb30ad22f6206cc08b00bd02de0aa8051008a017c06c8839059e0c2c77e80b70d9e0efa05bc17506162e5c09c82cf1dfa1c4c05b841b01ca003a06cc05102aa011406c8267008a1a44406805f011605540888051059e07b4665800f08362a540a483090353093c145892682931a4c34881ed09ae0c0c0e8824715ba35f4577851b0291039621f808b01c905ae4a68d0b135d05560aa80450f210556022876500a2019402f815502b205fc09d808b19ba003c1e2816b0ee60c041848a0c82d707b42ab892f142e268c56a8d0d19b2091c67f894882ab01140aa874482bf0c1c5c44155808a1e5c1ca878880a3011472f8051008a060a028c04500be0144000889712d623ca028c05f008a00043bf841b0b1e000404587050e0207b40aa4045808a01442c68d13188a1d72082c08b137901462c68d1300a10116032805f020a057c02281a9014e0004448808b027603960728aec808b01140b541b5899632da022c0010dea1bdc47288db022218dc6df8bfd008a30e429b80e906ed05ae04581ed013205640be89a282bf05ac0538001036a107c0af86c10d7e224c0888743111d06d609d800119ba1d6a0b5c1ed02d6022c0008417088a06946858557110636042d681b4834b26f461e888e82d705641468b29011607b42438417088a06940b58c5c834b0d8c20b89bd134a06942b48e1b137604bc14089ae834b24540f68d0f075a0f740c9839b165a3674754415d946209cc54b410580be041420f815d08a200040bb880712d620920cbca33137207d4531415d965207b40bb815d0002311440f415d883e05dc0008807088a05ac0ae882082d728944f78d0b0aa6155c2b1826f108d057661e881e820b000439f875b020a1df43fe8bff0c1216d44fe410583da105c000864b0c9a022c082815586de26f20a8c4c909cd041600081ed024a04143bc4125882e11144f78d0b0ac633ca082cc3d0eed019603281050f3e22d402f8151000223dc09d808b19ba003c20d81250a36241c5d78910824b285c0f689a3142a24bc0924151800223dc02f81ed0116054404c89bd02a70d043064151800223dc09d88b519ba003c0a8851b175e241a0a8c05f000223dc0f6813b116a3374007841b144a091c045890716d62ebc06b80e90a4a05244b089bd1742342c2ab826e82930d044a2834114f626ac092c5631a1504160b58d130ece05ac2c6805198be0142032c065116a1d9c0008d131131019602f8065000223dc422879f01b32d2477b40b782ea04345e14065816e019406c800f1a26039421f877517fe04f430485b50116055206cc0651a26019420b8f070e8d02de0328d131ce61d1a032c0010f020004121882880bf))))) (q (q (q (ReplayFast.packedGroup 6 0x51c0d586ab18561e6a0f2c30b176a040457180b1008a1fb20a7cc2d19e1048e25b8efd09de137470540d7890205fc06b8111059a0c240e88bb5024601120a3c2350549048e091812d1b45035e06b8309049a12040bf8bb50f5a1f4c3f88c4907d6053c0a387c4829f31241f58d810c4a109a0a3cc29096617ac03487e281af12040bf85210906051c09c82cd02220c242ab81e50696077c77e886b049a2ed4182841b0a1e3384577821b0b6e146c6b98dbd046e14c42748535029e36e406b883e829f0d3c1d440d7813e020c20d82cd06123bf4775805d1d4617ac06b84b30a7215041f5815b0b7216fc5bc8641029d14e6312862717262de40a7c14f18b514d616683091dfa1ca46dc8916860b0b341848cdb03be0934182889f0e26108a287c1110a1d14862418147059a12040bf81110612336c0ef8efd049a19cc2118dab113e086c11b8db90fd9143e2118569069e2caa281ccf907220882278c4830e1e163467743378fe60cda277cefd03420ac47318d4889db276c51683cf1469139e2838a7486f301841bc44e3854a034414f44d78af2161a25fc50d142112ae5da8044862b010418a4297852e3a1a0f2c017001a00140098e6103c912161488bb08907155c3584481859a374a182c30511cd06ae110821d03562d8a091cde51b5e30e457040dd81ba16e42dd8b790b4e048a23ec3131cc111d60ca8191053d116e4058220862b2cdc18a42f785ee1c4219dc073067503661cd80d8822f0b6c08b435782ee0d5a221c3e31529109e16886dc884b2a2c4b244239dfa1a9a20acebf105d0a0e13882828827004c4ee43ef882215221f6c4751671029605880fd01490f7662c8ddd1765084e1fc83fb04250f5633980010e090f4600087d48783209c00087ac8767148c23e439f858238a21cec11904250dde09d810308262fdc06e8ba686df1bd4000866a86d700043d24367903e00043d3435f845631f21acc2c3100d0d5e20f8c9e86a308ac1584213863a31f20bcc40918f9059e05f80c512d10526061899a80a33a744cb80510002052405e89d302ce2384061838d137a0e9c6814167932e05e405e89d31d3a01440008149038e23840618a17137a061c0c18167042601c46388b08868f271c0fa89c2861f0c3c4b742dd85ba19c219ec4af071d0cee4f7814a866329744f083cf14c90c3e4c081f512f90c1e4d389b512de23fc4d942dd80021c0216dc35106a6233a0fdc935128607ec48e4025804a250a153c99f13660f3c4dd4275933e09d44d64281880204d212dc93d10de247204ccd2d15ba02620ebca2f136a07d452f41a99076268a0b9c4e30afd05560aa81731305057e140897a8007000c00680928293057c127814903522b1a0a4c15f00a2000456381bd146e05244de82011c0d052652881d70e4a294456381bd146e12140e4899703ee05220ebc1bd146e07244cb8021158e12144e9825b14ce089c10281d71591096e0fb825a851b0d74592428b80ea082466c42878aa2337a12dc25b0b821a72140c9a3016a2702139c1ed012509ae4bd80c31345099e0c184c084ab26044c881f912dd094e3a7894a84a3295c55181f7144d06be0d78abc848725f44c881f71301080e1018a2304ea276a101c27304fe279a0edca5b145607dc55841af945e07dc52f41a5938607dc4e34173817a27220b4cc2102e5055606380bf12e9049630c82b6820b00ec02183ae804b009448e40e192ba254c1e7892a811b27fc0fe8a1280bf064c58784d480a304940b4805f0376265c02881550376265c1d381bd15762b0422c8a510f2617da02fca3702d20384092805100be265c0d28a67020a26f401381f5011a16842e28ad309020724560410594a228dc11689d303922b0425181051a6606ca02fc0e1024a02f402f4169958e05a40d4c507158105a609280e102d229420d2c125044e03820b4cac7037a28dc1138a6703ee08b44e9825b0b821a740d241499a7a17042e481ae81c32b240a48125037a2b2407081498a022b02082c481074e2aec017835881c3038451b8105159204940288a510292299c0fa89bd074e2aec0d28153891600bc0238ec51a99038607081531581038651b8105024a01440a48a67159207244cb8a5103b6355c4de85cb074e170c0704149824a07244cb8125044a02f44e94105959204945638149035205a453381f7146e06f40828ac682d32b1c10181c302d1080e5638a370402143c4de41a995922b1c09281a9037a05a20d4c99715922b1c51b8a5102d22b24563814903ee299c10089bd004212140f681250352274c0ebc27d00ea071c553827f18e227ea0d4c225024905265648ac7029205a2046c0270119052609281bd024a2b1c0a481a58392265a0a4ca37090a2b244ec8a50824b29f40928149038605e20a4ca7d024a28dc0af8149098e01444af8961091a129c0d28d29178208cc1d28b5b03260b9c2ab88630ad62bf457041a594fa01440af81a5074e171c55d41a5818a26f20a4c14914f905e653e80c7132d05a627d8ac082bf2b1c2858a7c82ab030c4de4097854e025a0a9c501159105262828ac8824b14345604105958213ec56440e5837a0e3202fc22d13a5014602f805114f9017e3f4805f049602642ab856b137a01642b684951ae2299c0fa8a370372302c0dd8aa713f6265c08f8c350e6903860c48aba812f) (q (ReplayFast.packedGroup 6 0xcde0058e7c865f002c70543278016378218ac00b0d950c360058618860b002c26742f580163202176c00b1a690b760058b4285b7002c63942cf801630b2165c00b17a50b1e00586b6857f002c308421980162b7210ac00b15b5077e005847a803b002c00e41398922339a091c1df00ad0426138804481fb087c1138bb281e3208400087a881df0ffc2028b52816f1e8405b40938002198200dc0fd01e2000400d80ef0246190c15f80930aa2162463286350caa0be4084860318ba19ba091cd95012504260c98195027204fc17a866081e3024c00d87010b12006c62286ee8127006c084812301e2024c00082190caa085458c8642842b000432a801b01de09040c88195058238a428d82148497092c02b4219803603bc000824108fa198416083268247006c09140f1803603c4091c707000219d2078c01b01e20426022866481e3064c0ca82f905da000417e86608127024c00d847703260644232819501de0b7404f80f104f215a462e852e81e3213c5948b30812703f406e81910326027c22281950212024c13d856702462cc420b80f11a15048e0c881950405042600d80ef0322064c5c08057032a03c413d40fd80360b72078c00b0322064c04f847708da11942b4812281bb064c0c88ddb18b2015a04fc219143e015a049c0ef0037064c06b80570322093c62c80d71a59005e00581930c35002e06e809f0ce6006c06e809f00161b9400b83e31722147200bc4ab01b9002e06e809f00161a4c00d8bb50e523704329801187c60112005c01b01ba2ed404f80d700ae03f400580170022024c38982470116011408489bd135602c41f1834100d6057a06ec01b069e037416380010d0a0f546c2851f02ee35bc0788044858f037432b82cb058e05dc1ea42cb8596006a163c01b01ba195c23186630cce0f8c32f8be10cee35bc1ea40dd81ba0b1c000801b096a006c2d486f2858f037400d82c7059716a433442c7896a006a06ec2c705960b1c33380dd00360d3c19682cf07c62cac32f851b073d0b1e1ea800100360d8c37b40dd8e12000433b409f8b5e006e04f83d501ba027c00d8305001e1ca4349813b01ae015c0458b010d9e0b1c06b80570612091c31586e506020cda06ec673013f006c16d8bb7046608b406e809f0d0a000432b409f860a027c000830d0ced027e5db82db046608b406e86fd062a104404f40dd8016005c06b80570b1a024c530409f85b6027c33382cf0c7e04ec08180dc862b344c2f986f2861b0c9400082cb065a19142f9866886173bc450f8341098104261ca80fc80370d3c0058353002e006c06b810901260eac389410980361634084401b87aa006c33483d50616006e07e800b06a6006c23c80a515e50c2e00086f2860b154471880fc859f19340008644843b1d3410e80568597092433342b99c76284c500832f1405087e10f8d0f00ad0aae1cc84c9075104061888b9a81c70c440e88b8a80b313d45b84057857200043508bb50572011402c80e30572000435081010556200408c805719a50aae15c80010d4204043aa82cb10be0b1c0ac8dc111020c34486410190f2044435786b310e210843a1887481c7027c16582b900021a8442f810110020aac6a380e311010aae15c80010d4220043aa8dc1176a2202080c2b900021a8435786b3077e040402bc2b900020aac02b42cb857200045d242b980b21ee215bc18702e10aae3dc80010d4212ac4388e5d10e90aa60f387f8852b07cc52f8a650a7e295a10ac8470ffd073e47480010fd103be35f80010cb903a615582a905d9020616880810622073a040c08102220f8c07782cf042a03a41848ee0842b0b3c0888be7066a0742077c3c5083604440778c411aa60f1420d811112c231020e7c11103a103be040853d08d204441f182d103a20adc077833509762f9a077c08104960b4429e8111056e0744040846901de106c1f183c5088635cc6d0822b1bc609bc5ed83e11c4239fc06981c91916100c0e7805913de343c2b385aa839f11a41f182d10a7a044415b8d731bc60a540e840818222106c1e2808108860b4410a84a9039d085629e8111056e0ae46b48d5f1ac635941708b5a8103020406b8215085a331214ac31d0595085620d8111078a12a429e840f095e020409bc137042a29fc27e8a80842b141c2808a84826f1434282850b1599020620d83c50222275429e84a109ca0204697821505a20c2c15b8569026e310447c413781ae07b422584451242250449d806d026e0b5c14a82ca8103139406b80ef0222106c1e28081041a0c5459583051c290c5604084e501de044420d83c50ad2159c4b08ad518822b4473f408189ca085c040830b89ca035c088841b078a2f6c5958315060b31042168d530ad5020607785690ace258420d83c502222754040853d08da11ac620840f087a39fc1bf807f17d503be08882d101dd04061858ce305a6040217bc4d30479023619f808c81df106c077408d811a0bda126cbb316be287a10dc293090903be0778e2483cb01143e241ab8ad20a7a0bac58b0089053e003801b01a20492091c1750246053a0bac4e51b6a053a0a3c433085a12a46164123802a002404a8dda81af0b343d5848101ae05d427882cd10d609341858efd0562079412f8123001603f4052811682470ac412f8da30342046415c853703a23bf42118123046a) (ReplayFast.packedGroup 6 0x10cc2b78025078a178c1fe83ff07e621cc1e781f10f6e1ebc25843cf8bc60f14651843308f900963d883c50bc60f241e583fd07e6124c1e7826f08e221cc1b8802488e30f2c3d883c9092609bc2f1804307fe10043dd85e5041211c4763822f18f917960de85bd07961ec41e48493034209ba249c5e3078a328c219825d0a3a11f2071c4b9037a07c43db80e3092507c61e2893d0b7a0dc40f84313886a10cc18943438bca10d420082311a3e0d0a249c9570926250a2f4c93d03e324740f889428bcb061c49645e387fa0fcc1c581c307111786007877d00021cda2afc3c51d41143e02b875a88ef297c0f88a74866b11dc10b426981ae09a42af850f0bc20ce419a8a608bc3093c06b82690bc2147c11c45e1893209a4287824f042d09a62af84cd0a1e035c6978a99091a125412780d717b2348c29f8d29067e09a227fc50d09fd177e0ec80d6854f085c06b8c89008600fc153800e8543034c06782a08abf035c12787148a1f164406b429b89ba0a6a262c33b16a507be262856903dd13fe2808a7883df093c06b846d042e3594262832d049e085c01c81ee89db132454c83318aca2d4a0f7c217192a085c06b800f06e2366419881ef09d91316127809e890b141c2808ac288070f2c06785aa879f0a446f1437d926224941e78932815f0df405783ba87f70fdc1fd8052834b06944e74347868e2672196c2730aca2b52192c0570f7d0ad626684fe82e305c45e0428980ae01143df417189d625c453041059782143c530405780021f1461280010f8600043e281710f461f1c192824900ae393c2d1405780ae13a4000824902e21e8c3e3832d0e5a35cc2048b710f81015e02b8557000209240b887a30f8e006c26282bd0f820e5c196872d062235cc08882b503a20ffc204821908062bec5b88105045a15fa02bc249024600043e381710f46006c196872d0496107c144831105a235cc24282b1064e0b7402b855e82e300040b88d390f8505c62ef8c6502e20c940c38d950bbf000419285a30f8e092418e85df15c6369418e82bd0d35177e00085de82e3000418e811902e2177e05887c28553064c154414f8026053a2ecc27110b9036606c80d68b9b006c16740e38326038a27fc4ff01ad085e62c821688eb11d400d45c7832a14540ef43df883a0f7a209c3cb0825049e08182ff185e049a110cbb3044117161d4803d04e516fe46e80010fbd16f649e894303e6255a2ddc0f70545059e05387d0812302440b344158326119c23784cd082916de14884ce8b672b542a245b18e9209ec07c80d119e516961d684ab1a1d07de49e895703ee24d20d1c1a3133203144df41a3817e3ba20b3c1a3044105260a485a502ce25ca0a4c0bd029107f64c8898303fa25f2105c537041516be23d83b080df130c03781dc85030fcc1404167818e059a071c4a701c516a6282850b159d169e096818688f3112c23c45a5817e02e44b64149818e052228bc5171bc5168e3de80011105168645f80010fa505a60f5814502d116760a2831386260bca2cdc145062e335a1cfc4b103bd0a6e28e83a8840f04641e2831d073e02941f5843b1856045c10384c7173e13e2103c23d047e027410341ed83da0a6a281c1ed170d11c60f6847087bb07b41ee40578a06015a211c42300ad09360f6824c8aff07b461b441b8836015a22dc45b00ad035e06b8056825307b4094457783da34b2001c1ed000502660f68098867707b419d4287850e015a06cc1ed01b115d60f68baa8ac307b4638405f83da017a243c1ed090d08d611a805686530ca402b417382e6015a2afc89f00ad156666f8056813707b404d454d83da2e522a5c1ed131515260f688648a8f07b4686454583da33622a1c1ed147515060f68a248a7707b44f7441383da104a04ec1ed013914e60f689e88a6f07b46ee453583da1a7a1a9c35300ad14860f68b5c8a3f07b464e451d83da18e2287c1ed196913fe0f68d5089ab07b426a44f183da3922277c1ed17e913966d18056865f0cbc02b44df9b5e015a26ec1ed1b91133e0f68de6897707b46ef4327864e015a25ac1ed198112be0f68c0a895707b459644a183da1732242caf900ad085610a80568907137c02b448189ba015a108c21100ad068e0d18056835b07b40d642098412015a107c20f00ad083610680568123024402b420b8416015a103c20700ad0816102805683c7078c02b41e183c2015a047c08f00ad06860d0805683d707b40f542218442015a10bc21700ad11f664c805688f7139402b44798232310223bc29305220a9a232cef500ad0f9606b805707ca1192236c93d128607bc49a43219b320cc40f9864f156d0a6e14d8a24852b0c84753829508d72a8c29f8abc854f2d346cc82a703e227841e78a5c88cb118c00743219d4e0c8453544639b320a9c0ff89f5156e0f3c562444381ae015c213ca1313fe07f450140e389a6077a005c00b01c50aa600582a8828f002c0a34423801637da210c00b1b71106e0058eea880b002c73d40998016026202fc00b00bd0496005812482d3002c0b441578016055a11ac00b0469039e00580e687bf002c1ef440380161eca1f5c00b1e2d0f8600584fe82e7002c0b943d58016304a1dfc00b10f50e7e0058ca8872b002c2ac436380161cea1a9c00b08450d3e0058e1e8217002c085434b801638fa1a0c00b1d61))) (q (ReplayFast.packedGroup 6 0x2a8c08f89910a022af40cd85c10332047c4c88033074205740258017149603240688a971682172c01385db08ad066e51885c90362292a0ccc1c9013d009e518819b033e009c2a189b682bb012c518827102ba09fc00d89f50066034400b8281043d06265518a3103122db40cc8ab7157a363413f838706f9047e5188021023e2b5c1d98a4b154612946aa848b09122adc56283dd033209c40ae827f168e27d21eec69914610ece28281c714ed047e2828a7707422b5c1128a310742292c010821f00e2016c08f81c71545016e6ab85cf0b3e011c02d411f823e15844fa43a1867e13a41c8899103922a921c8c0bd139d0df668b89f486db0b3c2b7433f8a0a29da145c28b007608de25a8236866b093c53b824701ad0a9e1538ac483b3060c0ec43319aca11b42a3432d80ea01cc6b2846d16a50c5e6b08b3c862b24d44a9892312b62e0c49c430983062f2202fc48f00be171c1784305867e0362175c10307650a06018807105010b9e38f8a78849b0fe465e417b9af205f2082c24d07220882070c0e101ae1634086817b049e04120bdc0e101ae0b340d6800507ba0ad443640e181ae04342438499093a0b9c12780d902f6003c07c80e085cf043424e84990ae104361668e9d06120234158401582fa0f142228d890ade0b9c59e84c90b560bac6c48e1b008215bc24b836d1532111420b83c5002a006c212810d0b0900562328d891c36010422280eb040e046418e801511620e82175cd891c36010425b8859109a0fb2173cd891c36010476b82c91c36033c23a8d89008211140be8ed70552081a170c31714f90b4e2478304858f13ec53c42a794f607fc4dd428f8a4a14a40ef42698e4212aa130c50b09cd097623b89b484170a8c00d41ef80760cb206cc0d903de093c10580d701b207bc03a824f0a8a109a105cd670cd907be12780d714062f144ff80c712f6070c25f40d9849e035c09a80d7049e24b449780ff03de09a400580d905ce2aa20bac07f000a05d412e41ef81ae093c07f81d90416001426e830905a504d638b8a0281ff284c50181ff1345038628e8463007615142c88077053502de5f78b34801702dc069808d001600ec0ca8073003a000c06b40b78016035c04682690ad216dc64a83a712e212642ea800f01c213b2005c0d7011a07bc28e8195093202dc17081350ad216dc1f382cd001e1374003858b0b1a1a94005831501fe044445081090e72331c3f841ef86e604d20bac3a30b562cf40128caa826b035c04680b7061209a42b28195059a14dc00284dd09b60d040e885d50802027205bc0d70612093c04682690ad219b419f85e91352136c2b28499054e137405b85ab01a609841638079046d02de06b865b066a003a046c24f011a11c40468569016d04c6283850d14ed02de1278443049e035c19f83390a71023605b808d03de04c406b82e104d20f1412783a70746357c2b2843c826302dc5d68131067e0ce45974131811a09a405b8131049e035c0ba81351b6105d61d381d8826b0f9c068828f169e076205bc08d04d204d41d383a5016e003c09880d703de2d6c17582e1125e104c21e8e5706f904d605b824f0bbd02de098858d011a035c19f81ef026a02dc152413581f21d240ba87c4826302342b2808d04d210ec098824f01ae357c0fd858d0b562fb459585df067e04d450582a4826b003c12780d717b2148c4564131811a10ec13483a506622d6c03a82eb07ea04d45a98407026104d6200813181ae04a42b08131067e04d2198c2690876093c06b8d6508da0cc221dc0d703de0b8621d842f086a0ba404e425d80ea313205bcd1d04ba14da046c0d7011a02da142c28513c902de127809f016e0b84127857f01ad02de127809f044201d406b8d630956140c26a85e3054a02da2f1c0d70bc301d42b045b3806a13721cfc3fd07920e7a2c2c9d503bd044e07185b2821b044c086858485870b041618730848b13e422382450879135e17c84d6862f26f40ff8ac68553051418b826305520bca2ddc7ed000223ba2d4c07f163d0d2e18f834b061a145471945818b522a1c27e8a888ab3156423d8c8c8013065400480190b75133e535827714d112c60c88193013d124e5788581098e0b2a210c4211b8e0072238c569044110ce2c48dc4886300d446b442981161f621eec3dd0ad90fce040852e87bb155c26a431386261e821e7c18503510d0e0c181a882a3061c0a8432b844e087a15bc3dd08da1312101c2031be50a4e26984c7013d0a06025801c827f04fc2a784291b65094e08c82b683e3017400e40e383760a4c10781bd0372038c0f8828081c70a4c3a880e303720f1401282530f0d0a4e14980e3078a009459a8431075e0caa149c3ff080206e41088293037606e412981b903760a0407183c50bc10a4e31884ce81c70f141e580e30686038c1e28025166a0f3c14980e0879f038c3d081b9078a009459a8191086a1004070849d00150d0e01f829101f507c625787fa81c706e43d84025804a07c41a185e3093e0f2407143438bc60f1424f83c9034214ba0f8c0250bc60f14651819108620f2c1f981f108f60eb41bc841a83e30ff41f9838f079e178c02183c51946127c0c8843107920f2c1ff81bb00c201a40f88017051610541d681df0ad212c42278342879f0f141e48d26804b00940e0802507fa0fcc0df838e804b) (q (ReplayFast.packedGroup 6 0x2ed40f24013849e027c06b85e10441001e0298e9d01ae093c1828007013e088404685e10405001e182824f066a09c406b851d000e06b427784610076378c137854b002608747538065064213c4007403b84e2001c0d6845f09de00ec2818ea7099e07cc52b827714a900ee59f82a7099e09dc0ff89ac800f09c40028007007600fc10e8b3f03d611bc1378b4b03fe09d204cca7d056626f2029c0531d3901ae01c83050561014e182800b80160ac401cc33901b1005600a800d01c23a74182800b035500560d8800d81c20414004800d0b1e00545f88342802b0024006858f0212159407085d5020a00540c18577125a055c26240158b1e2a3c2dd400d801a0024608400d8212003400480e1020a00e42a98014807315ac2938015813216ec05880f8801b34540824009801a0024347400d80120384109844e801304242b2800d0b1215a40708039042e014c00481c518f20a7c27180ed08a205dc00a80f68013014c01c81090aca00342c4856901c2002421c81410756010403580f7002a2ca2035c2d506ad0026006831d0b1204242b481050072096c07085d50aca16ac129800d09b605b400482c9023207441a04053821215a40cd80e0807304140848565001a15a407085d50a76066c2a3813102ee1d42006c101021215942b484e109b603842ea8271020a00341d3805309da03bc236806b007212d418a406b854a06540e3839e80a704240068101015215942b480e10baa041421a854705460cec17180031a9608fa006c1050202096c05481090aca15a426d80e10baa0b2423a82a5053e138c1a08053001a00141cd843d00f208fc15680ed095231040e9806b025a06a2076c41f082e1caa029c53d042e05e411482ad01da0dfc02981c9191503b600e80ed023d05e611f8e110165040608081050152162410b822b0212136c27c84ad01c20b246f5811f82fa06a2080c5890152042426d84f9095a0384082810108020d7c2364101820a03842ea8109074a159429d843d15aa04040a540a982f204242b2856909c2136c070810509ea047c29d818915f608b4054846d06622fb40ca81df0a32052a0c4c5d50aca14ec2c4856909b60fdc205840907fa091456a85470546052c1328098823f0e5c070811f042d05e6084856509c203842ea8105077a3a7c6c88b71089a102c1fe837b076a37bc0548179032e14040eb41798baa14ec2a3814b0a320262084c0e1020a087c0848397186600f40bc84b5077905e604f811f845a08ac1dd840b02f1042608480e1020a047c2c785510ade14ac29382670baa07dc10f8ad50b1e0c8c0ed857704e615e426b8d831a0d047e08f8109020a07dc10f80e10baa15dc0018d4b034a062420f84c1033e158c56a8129017a090a0cfc2d50ade0a94088812d19ce074c2488146831305f4260411f8866042410f80e10baa04140cf844d02ee15dc29d811f1cb614b41b48557040d047e082821f0a7615dc08481f701c2175472b811f0312066e16482a48313149c2b18ad504160e641ef411f820a087c29d857703ee03842ea811f19ce2e64155856f069e14f41ce411f807a32bc61583be82133bc408240f9872e2b9a070c18901f2047c2b6810903e20384082819b0b3a30420cdcd1512c201444af81c50a8e2d4c42980d30505062607c811f1a4215ac2b681f101c20414222855f1a2a0e94227854708aa14ec20f859502f6188a08fc10501f207c42ab85531de234542b38a070a7609ba084c19b01f307c408281890ad2159407c8251048e28841428a9a81f3038410c811f03e206242b48241038a071c13d83a7074a0b44084825301f209e415c838d056d0ae61c680e1023e05f41898d790fae1f9431987ca856f1b343f042819d7a107419e84f884f7086408281c703ae07142808197045a06ba10cc1890aca15a40f881050e9209ec06882510432074c4d08bbe84a736242c742518662085a10cc21901c206242b481f1023e09442d8858e84a3062427084db00360d8c6b94219839208620d7c1af061d086608f80e10b1e04140c4856903e21d2413d85170f42159422285b10a8e37ac1878229035f02f41a3418983e2041404f8189035e071c10c856f15de154c2ec4219820a027c0708189035e07240e3825103ee087c0f8811f0ac6163c6a981090a8e0b0c20f8e208417112c56a85c483e3038408f828881c307c408f80e103c907c60d88e9d0ad20c14005827a83630c2c082419f8982041208fcbb5023d066e5e08104823f047c0cd8217020a027c2a8832d08920adc5868308823f066c04f81050aa231945b38569023e085c198874905720b440c3419b8aa2112400d8105063e39c46128b9d1c1236542798253079e0614260856904320f2435284c4832b0654105419988ba11a41f941898a0e009a0aec2cb0c0904c659486a31cad047e02b8896820b11ec125809e8193367c0f8404b934e07e451c40338076012a013c027158600cc53b80bf139e031c4c88131157a08cc0e1809e809708cc04f40338066009c561804b132206ec195403380662644025c027158608b41c84033958e092c4ab8959038a07242358ac50057158c56a8128804f0cfc01381bd15ad009e08f8991004e071419f40278742047c4c88aa302ba28c401389f500562b5c0198ee50312067c562848b156e34dc1ec81c9020900ce1ee8a4a804f) (ReplayFast.packedGroup 6 0xf8c29681d11cd2010407582c908ea0294027c17d1651008e11683c5092e006c28e80e10046152454c8d15059e132c264856903a601e428e802301c2006c1e284170c42386c022836505da033c0e484210156013c0b6814b058203a40b5407780d600cc038c51d035d01ae0108497000635c4032c35d01050086010808280b715a468a4023923e24fc0fa89368043019401080230aca0e8c1fa803304d6067c03b85ab03261334038402180ca0d841d18033000601ac13580b3045a08940b18197061e05f4061811d134a269c010805a816709ac0118565085e10d400a8193013a0b74087817a80d7125c03280230aca0d84019806b0359026e00e83fb024101ae00181bd037206440118569054201ac079833680d7136c001806b01360de2035c003003a01e40a1815f007e10740358280813708b41fd407781ee096c2d5407187fa0f2416d838e80cb00cc24b80030a3e2a646b88bbd1946132c0cb8cb7004615a428081d7070a242c03581c70e920a940f84023988a0142001c23f0046000c019c03d074e125c1b8809b00ca01cc03b8549059e07ca001c23f02aa03b4011848d0006014412389451286280c2768163007d000e11f80ed0006008c246815500e2111412389431406020c6228e1909da058c0594023804e08fc0aa80710a8a12d40fe803d0066031c5398a79004617dc5468a3c84bf10ac2ea829a84a714fc53541d1821a0142060c0c11345022e12389ab14e2022c0e88d1105fa1faa128c10d049f15442b7424581ae03fa120cd5f087908fe11f80c7018626aa11fc983018a25ba11bc299052d086628584fd14f102de59480b6842308441d8421386ea020a105c4b31daa020a0cac71b0329081e20e80828407311404141b58a3e06d429041ff846608b410b4009883a0e22002c0050011076600281d883ef00141a141f3800a0c5a0f8c005051105ee002817a83cb001416141db800a143a0e9c0051ab107460028428839f00142dd4151800a05420e4c0050649071600285a6836300142d040f1800a03c20d5c005078106a600285a2834f00140e7419f800a35120cec00506b1066e002836e815b00140564195800a0c6a0c7c0050ff90626002874a830f00146a94185800a1c020bec00502f9060e002818482ff00144724179800a22420b8c00511d105b600287da82af00144774145800a1dfa09fc0050f9104f600288b8826300143b4412d800a1b5a08fc0050fb10436002858e821300144084107800a2262082c00511ed040600288c081f312c41d380dc81ef00140778d610b5503ce5418b5081df0f140128b3481db0e3404140db800a0ee43e740d980d2020a040c0051b2a02042c7842281532fbc04140a39db210cc2c484950729028625b8119063a0b2426f84e5073a092c1a981d107f2016419784bd15c20ca2041c0ed0142020c0008c250fc9028604180a101da028c00087cb04923a3c3518732814700140508083171a20dc1b340a181da0014041800101461f2c050836705fe02a41888ab481530014041800101461f2c050836705fe03641248ba302fa11341888111129e13f428089d5004e37fc55740a18106000405180a10f95028e07680a302ee0014041896706cd028e04180010e663bbc04140a18106000469c87de811316241434083800a1f5c0548045000a03bc002808306ce036c1f188df08221f5c21f83c304e204ec05488e30a66110437886ed060236042fa8bf31b66153c09f85ad0142028c083863b0112319c2cb85e70bae1774079863d031e0b7a079c4b309bd020e00280ed0dde03cc1f0808281e7001405480450fad020e0028083033a22da041c0050152020c47140a9984a03b2041c0050fae1ddc06d881f01da02a4002831d027a317407988df0c7610fc5bc8b051e12319c1e988db01060d542ac40a9800a036c40f80ed0eee1f5c05488df078610fc2c488e30882067445b813d0a9e0c74079863b16f217f47848c670726236c041847b075903ce2a78c5b19d60362054c00501b6207c07680a901df384c45b40a9800a1bbc16b8bf1088a02a206dc00501de22dc3bb87d701b603cc46f40db800a03b42ab87d70eee1bbc00588e30a66036c2b78445078a105c5d68e1b0082219c2018c0f19e60c341ea40db800a040c28d80f711be14b444780db16c103de00280f3887e0bac745400b863216242198ed9092a002a077c00501da1ddc6e08c2511c503b600288e100021f8a06cc0050b7d035e0028186815314b473480f3011b03ac103406b8b12113a02cc031006a0882029c145013900fe002818280770dec02c403988e234a2006c0050322064c0064005800a0432007c17f142d001e2b3843c800b001401c8e9c800b0fc406b824f051616340028373000d002e2ae8492800b093c16680d7001e1374002800b068a0ad40b8400b859a002c007c007043a0b3400782e905ca0ac2007c0070aae035c28e830305e200ec741800e807736ac2a0400f81ae003c5918462802707fc013400780a6004c06b8e9d0b1600e41278007034e02340098e9d0b16001c0d38039049e035c01f803a800f001c0f2403b80a6004c06b803b094230ac74e803901b20c1412781a70522097c0358b2f07ca2ec435a817e811b08dc10e406b89620efa01fc4b505ee140a01dc06b1d39004e74e8305000e014c0468013053a)))) (q (q (ReplayFast.packedGroup 6 0x1c00482210386007c041802f00d209142cc8032803f001c0028009044212740038005001208742b7855115de000c11081c30026009c045850904620b1a004c029000e001404f8003037e00240c38003000e001404f81c30b7a0024015829480130014003856d0aae00242a684ea8013001c00282e0800f00140038009003e13340f5807b0132007c00484cd03d601fc2558005000e000c2b280250b6617540ba8d2e804b07ec120401f800e00145308569000a001c10b8003037e007c12e8b4d048e094a004c003001216cc01a8557000a001c012808300d2018406b804b0092068a012c003001216cc01a855701062fbc03482a902f900262ab801f000a001c10b84cd004a002454c8497092a36240418c4f00650026003800501ba0094005801f0aae000c004808317de01a40be40099a46085c6af81fb00a61e3c2d58083001222cc27f4025800a001c10b84cd01ba0094694803109c204341658194806323f448580b1008d0096003800503b1007e00380050006070c01c801f0aae001c00280030386085c266848d1532357c0fd802503b2014c5f681ce804b007c00380050006070c10b84cd091a2a640418bef00ce155c00380050006070c10b81e701ba12e4202806900c205f400e826d0b35007e00380050006070c6af81fb003e34a2003c0030a6a000c01880050b2200541d281c3037e097c012827303de01cc003824714dd009601280828097035c09a4049899a01ec00b822f04c607aa016c161005900be20c81ec805b058c0b282be805301d40948002800b020c016800d000a000c0338069037600541138223162a1054051815d09c20542002c02d001a3af40e78445083a2fbc6228029044e0014071802f037606f424f838f00a20a044598113098e32c2014c02d001a00a40168ebd039e31145f78445002a088c112804b09b6159402481e70006019c034816902f9012627084db095614dc04e807f07fe01241cf404b805a005402584ab0b4a0ea401e8b14809700b400a82231d7a073c57781e703d2012c1b08b15090a32c460484b900bd012e1d883a90a7609a428a83de80930b6c25c83c905e9011e1ba8b170776147c2ba84f7086e125c24a800903a500b62c88047034e10742288033033600b40be80b115ea08ac07e8117037a10c2023c1a7083a114401983751c1a147c0da8af51daa05f2019c7e7000205fa009ca75002626d2017c1bb01c900b60348002805306ec001402383c60a4c10b809f004608ec68085430905008e237846708e6027c00182148043018c064401f842e08842b2809c80070084001801f037a03b200fc003003e00a4113802280530084076801f005201d40108003038e00b44c6897d1326261c4bf802f091608944ba827d04fe15844bb402d800600a40108225017a270c4e889cb02a62712014c01f004700542c8401f803e030c014401f80420c1c014801f134a269c0238023000600b44ce822503fe26e425281b70b96170c0e389af0692016c4dd402d817a00a2011c01f0006009c10f84fd0045007e001801f004206f4183401f800600a40168033037a008400181b9010e007c52389c5149229041168225045211645268a39148a17dc26185d103ba0b5c16c853f147e1284527401f810e011c0258049139a2a8452f822d04522afc2618d570b96173c2e9859f03ba007c3da85b713e5012e0238087031623fc2e585cf0096272c54f85d30b3e29741168229003e2ae455689f1098616dc0ee82d9152500ce05a8028805b00a401080330006009c016806b009626ca035c22700d626e427d89b480d7089402480b511fe2712025c0b5044a272a024c0b5044a2732019c1bd000500b600181bd0042009c019804b005223fc0164033936607e452e402d94be07e44da402992de00cc4c0806d061e0954010898d000606f44c7897f094600a44ba822d0452264c2618b330b96174c2fc81dd05ae01ac2ad4029800600cc18781bd131e25fc2518021131a11fc0dc898712de2604036818d04aa0d3401481b30092172c2ed85f90b260d6c0378993045600b44c2855b04b2032c4ca84af12ed00b61e68021131a16dc4bb802d16462652037c5f90ba60634010898d069a130c037860105ae095c4c2806b8b6e12844bb802d132900ce4b78003044a02e44ba402180060084013803300d601c412a406b8066000c0108077043e06f4035822d154901de01980030042009c038c227044a01ac27e899280d702f4061899c806700cc001803d00422c5412180bd096a0692028c44d16a20b3a019c591000600f40c881bd093e097c028806b00662fbc2268b51059e044a019c06b00a2164401e825f093e000c28e81bd01c60644019824d000604342b185270af214ec56a86050452026a035c51d166a01ac296803280d72cd4028851d000606e40de8021016e113410d8351154901460288c4518ba2cd2019c0210065008e1138022806709442b84023937208045194021800601ac01083c50066125c01184490aa201c411682290b06161c2b4858907f210345d8804100ee006c28e815d03ee1324055814107d501de2a88003045a08a42c1858907c6035c135407180460084019815f00ee0f8c2968ed901ad008e03580210066008c0af806500e212ec0cf83e30a5a035c0be8e6900fa01040464023800601ac01080330046) (q (ReplayFast.packedGroup 6 0x40b6400380960014048801b0006339c1d4839707320e6c0088027091e0d2c603400380060046025801e8007012c0028091000607040e58015004e08cc0aa4003800212cc24d855f06aa146c0e4804b0036004402b84a700a20a340c38043006200e4199852f07d2171c2888627081e2c140018b4b04921f7420883d7031e042c11f4011843229b2005c0d70055000e06680fa80030044001800100260112000c0010022002c2928529008a004400d80030b1210cc2bc8058801700440018ed90089000600080a7000600440228bff0c1216d400d800b10fe0082000c011000205e2008c00500060044054806d02f900b6102820f0029009e10c8026802f078404a4011863a046400882c9002d0046002824b000a004425880a0804b084c03140118266000e0088d95000500460008105008a0014001801108220094010810d00e200b407381aa805b18f428d8571009605c2012ce130089004600880038002000c0a24011800223ec6ca80108007000400181ab004a2a3c0ab4025823a000400181ab030a00b40224003800a092c08e81590306280c000800300aa0ddc47d81030276009405f80c502b6268c2dc8d0116f205340178065191d000e08e81590306000c4bd824b018e280a012c00102e2000401281568057280c060897a8053027c1d38216804300840d84025872e0182010c06b004a008401580db0426018c014812700d204fa031c063016236da034c0db00d6081c228802b023a01140be839d00c602c42048db6805b001405040218042059c02a800300d60094015853300d204fc16284e50352037c1f780db005a0d5423d8c3280d3000c015808500d1008602a8003004200b420b805500ca2eb4076803508f631a4147406f8342008a035c021063e028a015c02b00d63654012406b80d604fc2b9806f008901c625982d1049603640ea406f80560014036c0d909c901ae035802900563c540d8406b8056036401581b10006092406d820b163a0b04034c4e50351019e00184e480c702c4621406184260eea02fc00d05e9016e025836c803300640a74059800a05ca02bc51305a5014e00285ae80a3012c2b6404f800a11f2025c00508f501261c78082808f0e2c0414043870a020a01cc381010500d625c808280630e1c041402f8832020a016c13d00021f32015c13100021cba014c36b021100961e881008043024c096401d800a08d200bc00506a5004e0028088801f001423d824e8013005c00780090896060c49740098322328c59b849f001e004c11b81b9000a00840048e87051e149410a84230832007401540219946004c0e08b370832001c5a840178026003c651804303722cdc20c80ef0322001c222802100123a1c0128479188205f4056811b022a15a400b40258a4a00141478215005500266518043093e004c11b800f166e10640778191000a2c2c42688590012310416783ed042a15ba010c005001e328c59b8419093e03bc0c880210846114c23c817c8043328c59b800f002608dc22284190039007e1308026803b06044aa85630c15004e0078ca3166e1064021849f01de06440038005004a12cc1c080290a36149429684b9042a077c2e68423030e00b4104802f081e14c4018801d08722d9426c84e90afa043405b82b100260be400f83e90c4a2e4c2bd8188803f007c0ed80570352041c6e0819c803b001c0c88b37004a00a425c80051946149424f81df0a5a1734211802d0412008401780ef030e2b5458584d10472328c59b8419070203bc0c3840f0086064415780d5003a3b8c6cb403180622f2c15782f280631fbc16e402f81de061c24f85cd15aa0644021830c805b328c0148b37004a127c0c88005097214940ef8215004200ae0f1821c8053009424f8b370322001401484b9059e15bc2408363166e127c6518191000a12e42118187001e10640778009162500a600281a0804b008400381d480430014125401f808a0792009c02d02c6365a007c00719462cdc0078012802f087400b80ba80271064710400f801e04ac6518b0b093e2cdc20c80ef0322001400981470ade15ac0c383271625004e651849f166e004c00281910101004e76a8032801f17ec59b4007800e003c0348b36801f001c009806910ed001e0078007002700dc002824b08b5003e00782c90eae21dc20c800f0a5a17541c1800508ea0c9c1db811902fa11440d3400f90ee0e0c01b80050eae120400d80130ad20a3c20c83c508f231740074013803600141938013076e2dec1864007806e00140c88ca3166e0e0c00381a100260c9c1db8119061a013c0c18a170ad22dea009c445088e242a004c16f1d0d001e0dd8007166e328c0048013003e158c62e80d6803f35b420c818080272cdc0048ca30376001c20c8a170ac624bc0c040098376001c65180050ae215bc7438551001202dc0864009838a25540d08cf2800f2cdc01b849f194603bc0c88d31000e00242b18c5d034d002610e856d0832061c2d4830d18820a3c2698136800f10640c880050ade3a1c21682cf034203d40668c40800b00140018007001208840e18013003e14740df8b3f0042328c296853f054d008600f8005000e00241108003037e147410e83ad12c612aa00fc007000a002410e822100060164258801f191a0ebc661856f095613bc154802102fa03fa00fc003000a) (ReplayFast.packedGroup 4 0x5c00c8445003600f40208221008600e401a83c700ce000404b82788037187c01a805a803300240e880190c3e00d4101801d00050066004803d0442010c17740178012008c003885b0026005c01a828e802f0024003823910b608f40098031039a078400b8019008202940148b2900ca006a014c12f02f9006e052803f012a00aa00bc00900460084003885b0026005c00cc0431761005e06880cd06c60aea00ac10d0b01001e18e80210012001c00d822f002a00dc69b861f026e03641d3817d0345005600480170035001e0048007002a00a400bc22f02a900560048007002e00540134017842e340c11d4015841a08bc0a44007800e002400a804b0441005601080090046005c01483a7024604dc0e5801907b20f6c00a40198396023c07c8037078a0d8c0928a190032106c02e804d02fa24ba00cc019183a000a00bc0371a02005c11d4021892e124409b401b813e0dc410b40158e920a94000401385ce14342828abe801306840018008800300040e440118002047a001c0050496000a007c0050059000e025801b0006013c673800f0076016c248801e801f012c027800f0aaa007c6038026800700040e4804b000a006c0488003057a079416081990022111c1cb8c3f015e0ea4047841b09360f2c02f80d3024a0ac42048b8e8023))) (q (ReplayFast.packedGroup 2 0xe0258003001e014c0028009043e089c00340038096007c0068003000a004c253801500de0d3a00ac04b001a15bc09c805a8027012c013400980120842005c207008d001e12580210012008c003885b02ba001c11c80130062005c00a8009039a0834168800a802f0084003885b0026002411c8031039a) (q (ReplayFast.packedGroup 1 0x924019800502ee03c400381890006081c109801104162c7406c8e21058204440058049161600043708bbb17ad001e00182fb0065001600180a9034d) (ReplayFast.packedGroup 0 0x3000200140be80250065000600181a70022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21771 : (runProg 6 (evenMask 217) (s21771,get4 s21771 0) p21771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h40 h56 h60 h64 h72 h78 h84 h87 h91 h94 h110 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u104 := (R u40 Z2049 40)
  have u39 := (R u56 (R u40 (R u8 Z2059 8) 40) 56)
  have u38 := (R u56 (R u40 (R u8 Z2065 8) 40) 56)
  have u36 := (R u56 (R u40 (R u8 Z2068 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2069 8) 40) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21771 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5217 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1114,Z1114⟩,(R u107 Z2234 107),Z3670⟩,⟨⟨(R u65 Z239 65),(R Z5502 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,Z7679,Z1322,Z1322⟩,(R u49 Z2526 49),Z4212⟩,⟨⟨(R u43 Z516 43),(R (R Z5801 u36 36) u39 39),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1588,(R u56 (R u40 Z2846 40) 56),(R Z4570 u48 48)⟩,⟨⟨(R Z826 u78 78),(R (R Z6809 u30 30) u94 94),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1866,Z3260,Z5020⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5269 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u94 94),(R (R Z7425 u30 30) u94 94),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u107 Z2277 107),Z3830⟩,⟨⟨(R u8 Z302 8),(R (R Z5620 u36 36) u48 48),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1356 u94 94),(R (R Z7736 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2575,Z4330⟩,⟨⟨(R Z586 u16 16),(R Z6100 u64 64),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u91 Z1617 91),(R u60 Z2960 60),(R Z4676 u48 48)⟩,⟨⟨(R u84 Z920 84),(R Z6920 u16 16),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1939,Z3375,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5298 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R (R (R Z7522 u30 30) u83 83) u94 94),Z1201,Z1201⟩,(R u45 (R u43 Z2394 43) 45),Z3886⟩,⟨⟨(R u8 Z365 8),Z5716,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u60 Z1426 60),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2688 49),Z4432⟩,⟨⟨(R u109 Z657 109),(R Z6448 u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1671,(R (R u60 Z3073 60) u64 64),(R Z4929 u38 38)⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2048,Z3488,(R (R Z5119 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5463,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u91 Z1284 91),(R (R Z7601 u30 30) u94 94),(R u91 Z1284 91),(R u91 Z1284 91)⟩,(R u113 Z2508 113),(R Z4146 u78 78)⟩,⟨⟨Z476,(R (R Z5756 u36 36) u48 48),Z476,Z476⟩,Z1503,(R u126 Z2777 126),Z4532⟩,⟨⟨Z751,(R (R (R Z6600 u30 30) u64 64) u94 94),Z751,Z751⟩,Z1770,(R u109 Z3151 109),(R Z4984 u39 39)⟩,⟨⟨(R u87 Z1071 87),(R (R Z7218 u30 30) u94 94),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R Z2203 u110 110),Z3566,(R (R Z5159 u36 36) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5238 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1127,Z1127⟩,(R u107 Z2238 107),Z3715⟩,⟨⟨(R u8 Z258 8),(R Z5601 u39 39),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1330 u30 30),(R Z7686 u64 64),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2531 49),(R Z4220 u36 36)⟩,⟨⟨(R u43 Z530 43),(R (R Z5817 u38 38) u39 39),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u91 (R u87 Z1603 87) 91),(R u56 Z2853 56),Z4588⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1884 u104 104),(R u126 Z3293 126),(R (R Z5024 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5276,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1182 87),(R Z7452 u64 64),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2312 45),Z3860⟩,⟨⟨(R u87 Z342 87),(R Z5631 u38 38),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1390 91),Z7763,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u113 Z2603 113),(R Z4341 u39 39)⟩,⟨⟨(R Z591 u16 16),Z6194,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u126 Z2989 126),(R Z4708 u48 48)⟩,⟨⟨(R u84 Z924 84),(R (R Z6962 u30 30) u94 94),(R u84 Z924 84),(R u84 Z924 84)⟩,(R (R Z1990 u104 104) u110 110),Z3437,(R (R Z5065 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5433,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R (R Z7534 u30 30) u83 83) u94 94),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u109 (R u107 Z2420 107) 109),Z4078⟩,⟨⟨Z406,(R (R Z5725 u38 38) u39 39),Z406,Z406⟩,⟨(R u91 (R u84 Z1441 84) 91),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,(R u113 Z2712 113),(R Z4442 u39 39)⟩,⟨⟨(R u109 Z664 109),(R (R Z6498 u30 30) u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1676,(R (R u60 Z3078 60) u64 64),Z4953⟩,⟨⟨(R u84 Z1034 84),(R (R Z7109 u30 30) u94 94),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u109 (R u107 Z2140 107) 109),Z3498,(R Z5138 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5467,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u91 Z1293 91),(R (R Z7634 u30 30) u94 94),(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u113 Z2512 113),(R (R Z4156 u36 36) u78 78)⟩,⟨⟨Z489,(R (R Z5763 u38 38) u48 48),Z489,Z489⟩,Z1509,Z2787,Z4550⟩,⟨⟨Z758,Z6713,Z758,Z758⟩,Z1775,(R u126 Z3195 126),Z5002⟩,⟨⟨(R u87 Z1083 87),(R Z7247 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2213 43),Z3595,(R (R (R Z5167 u38 38) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5258,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1134,Z1134⟩,(R u60 (R u43 Z2245 43) 60),Z3739⟩,⟨⟨Z292,(R Z5609 u38 38),Z292,Z292⟩,⟨Z1341,(R (R Z7697 u30 30) u94 94),Z1341,Z1341⟩,(R u113 Z2551 113),(R Z4234 u48 48)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5831 u38 38) u48 48),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u91 (R u87 Z1609 87) 91),(R u113 Z2921 113),(R Z4628 u38 38)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6852 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1889 u104 104),Z3317,(R (R Z5031 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5280 u36 36) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1189 87),(R (R Z7457 u30 30) u94 94),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u109 Z2322 109),Z3866⟩,⟨⟨(R u87 Z346 87),(R Z5638 u48 48),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 (R Z1407 u83 83) 91),(R (R Z7772 u30 30) u94 94),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,(R Z2626 u83 83),(R Z4351 u48 48)⟩,⟨⟨Z613,(R Z6266 u16 16),Z613,Z613⟩,Z1657,Z2999,(R Z4911 u78 78)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z7000 u64 64),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R (R Z1995 u104 104) u110 110),Z3454,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5438 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1238 84),(R (R (R (R Z7538 u30 30) u64 64) u83 83) u94 94),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R (R Z2483 u104 104) u110 110),(R Z4102 u48 48)⟩,⟨⟨(R u65 Z440 65),(R (R Z5733 u39 39) u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u91 (R u84 Z1447 84) 91),(R u113 Z2719 113),Z4465⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z6572 u30 30) u94 94),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u113 (R u65 Z1720 65) 113),(R u126 (R u109 Z3134 109) 126),(R Z4959 u39 39)⟩,⟨⟨(R u84 (R Z1038 u83 83) 84),(R (R Z7142 u30 30) u94 94),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,Z2176,Z3517,(R Z5142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5476 u36 36) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z7652 u30 30) u94 94),Z1307,Z1307⟩,(R u113 Z2516 113),(R (R Z4170 u48 48) u78 78)⟩,⟨⟨Z501,(R Z5773 u39 39),Z501,Z501⟩,(R Z1515 u94 94),(R u87 Z2829 87),(R Z4555 u36 36)⟩,⟨⟨Z775,(R Z6732 u16 16),Z775,Z775⟩,Z1782,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5006⟩,⟨⟨Z1098,(R (R Z7258 u30 30) u94 94),Z1098,Z1098⟩,(R u43 Z2225 43),Z3616,(R (R Z5186 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u94 94),(R (R Z7376 u16 16) u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u107 Z2270 107),Z3767⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5616,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1348,(R (R Z7703 u30 30) u94 94),Z1348,Z1348⟩,(R u113 Z2555 113),Z4318⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5856 u48 48),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u87 Z1613 87),Z2942,(R Z4652 u39 39)⟩,⟨⟨(R Z904 u20 20),(R Z6885 u16 16),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u109 Z1924 109),Z3327,(R Z5041 u39 39)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5287 u38 38) u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R Z1196 u83 83) 87),(R (R (R Z7492 u30 30) u83 83) u94 94),(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,(R u109 Z2326 109),Z3881⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z5709 u38 38),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u91 (R Z1411 u83 83) 91),(R (R Z7779 u30 30) u94 94),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,(R u84 Z2664 84),Z4425⟩,⟨⟨Z618,(R (R (R Z6366 u30 30) u83 83) u94 94),Z618,Z618⟩,Z1661,(R u107 Z3042 107),(R (R Z4916 u48 48) u78 78)⟩,⟨⟨(R u84 Z1026 84),(R (R Z7006 u30 30) u94 94),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R Z2043 u104 104),Z3462,(R (R Z5097 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5456 u38 38),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1276 u27 27),(R Z7596 u64 64),(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u49 Z2495 49),(R Z4130 u78 78)⟩,⟨⟨Z465,(R Z5746 u48 48),Z465,Z465⟩,Z1477,Z2731,(R Z4518 u36 36)⟩,⟨⟨Z724,(R (R Z6588 u30 30) u94 94),Z724,Z724⟩,(R (R Z1754 u36 36) u38 38),(R u109 Z3143 109),Z4980⟩,⟨⟨(R Z1063 u23 23),(R (R Z7187 u16 16) u64 64),(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2195,Z3531,(R (R Z5149 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5489 u39 39) u48 48),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,(R (R Z7657 u30 30) u94 94),Z1315,Z1315⟩,(R u113 Z2520 113),Z4202⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5789 u36 36) u38 38) u39 39),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1572,(R Z2834 u120 120),(R Z4564 u39 39)⟩,⟨⟨Z813,(R Z6767 u16 16),Z813,Z813⟩,(R u107 Z1819 107),(R Z3235 u64 64),(R Z5013 u38 38)⟩,⟨⟨Z1105,(R (R Z7263 u30 30) u94 94),Z1105,Z1105⟩,(R u107 Z2229 107),Z3633,(R Z5213 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5221,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1116 u30 30),(R (R (R Z7334 u16 16) u30 30) u94 94),(R Z1116 u30 30),(R Z1116 u30 30)⟩,(R u107 Z2235 107),Z3707⟩,⟨⟨Z247,Z5598,Z247,Z247⟩,⟨Z1323,(R Z7681 u64 64),Z1323,Z1323⟩,(R u49 Z2528 49),Z4214⟩,⟨⟨(R u43 Z519 43),(R (R Z5802 u36 36) u48 48),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u91 Z1599 91),(R u56 Z2847 56),(R Z4571 u48 48)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z6820 u30 30) u94 94),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z1867,Z3261,(R (R Z5021 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5270 u39 39),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1176 87),(R (R Z7435 u30 30) u94 94),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u45 Z2300 45),Z3854⟩,⟨⟨(R u8 Z305 8),(R Z5624 u36 36),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1358 u94 94),(R (R Z7737 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2579 49),Z4332⟩,⟨⟨(R Z587 u16 16),(R (R Z6134 u30 30) u94 94),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u87 Z1618 87),(R u60 Z2962 60),Z4690⟩,⟨⟨(R u84 Z921 84),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u84 Z921 84),(R u84 Z921 84)⟩,Z1975,Z3432,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5302,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1215 8),(R (R Z7530 u64 64) u83 83),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u45 (R u43 Z2395 43) 45),(R Z4050 u78 78)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z5717 u36 36) u38 38),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u60 Z1429 60),(R (R Z7791 u30 30) u94 94),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2694 49),(R Z4434 u36 36)⟩,⟨⟨(R u109 Z659 109),(R (R Z6458 u30 30) u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1672 u94 94),(R (R u60 Z3074 60) u64 64),Z4931⟩,⟨⟨(R u84 Z1031 84),(R (R Z7073 u30 30) u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 (R u43 Z2103 43) 45),Z3489,(R (R Z5120 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5464 u36 36),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1286,(R (R Z7602 u30 30) u94 94),Z1286,Z1286⟩,(R u113 Z2509 113),(R Z4148 u78 78)⟩,⟨⟨Z477,(R Z5760 u36 36),Z477,Z477⟩,Z1504,(R u126 Z2778 126),(R Z4534 u48 48)⟩,⟨⟨Z752,Z6674,Z752,Z752⟩,Z1771,(R u126 Z3185 126),Z4985⟩,⟨⟨(R u87 Z1072 87),Z7228,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R Z2204 u110 110),Z3570,(R (R (R Z5160 u36 36) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5241,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z7361 u16 16) u64 64),Z1128,Z1128⟩,(R u107 Z2239 107),Z3716⟩,⟨⟨(R u8 Z261 8),(R Z5603 u48 48),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1332 u30 30),(R Z7687 u64 64),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u49 Z2532 49),(R Z4222 u38 38)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5818 u38 38) u39 39) u48 48),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u91 Z1604 91),(R u56 (R u40 Z2856 40) 56),(R Z4618 u36 36)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6848 u30 30) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1885 u104 104),(R u126 Z3294 126),(R Z5028 u36 36)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5277 u36 36) u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1183 87),(R (R Z7453 u30 30) u94 94),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2319 109),Z3861⟩,⟨⟨(R u87 Z343 87),(R Z5632 u39 39),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1393 91),(R Z7767 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u113 Z2604 113),(R Z4343 u39 39)⟩,⟨⟨Z592,(R (R Z6198 u30 30) u94 94),Z592,Z592⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u126 Z2990 126),(R Z4906 u78 78)⟩,⟨⟨Z927,(R (R Z6973 u30 30) u94 94),Z927,Z927⟩,(R (R Z1991 u104 104) u110 110),Z3439,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5434 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R (R Z7535 u30 30) u83 83) u94 94),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u109 (R u107 Z2421 107) 109),Z4082⟩,⟨⟨(R u1 Z414 1),(R Z5726 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1442 91),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u113 Z2713 113),(R Z4444 u39 39)⟩,⟨⟨(R Z665 u78 78),(R (R Z6534 u30 30) u94 94),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1677 u94 94),Z3105,Z4955⟩,⟨⟨(R u84 Z1035 84),(R (R Z7138 u30 30) u94 94),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u109 (R u107 Z2141 107) 109),Z3500,(R (R Z5139 u36 36) u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5468 u48 48),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1296 91),(R (R Z7643 u30 30) u94 94),(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u113 Z2513 113),(R (R Z4158 u38 38) u78 78)⟩,⟨⟨Z495,(R Z5767 u38 38),Z495,Z495⟩,Z1510,(R u56 Z2789 56),Z4552⟩,⟨⟨Z772,(R Z6715 u16 16),Z772,Z772⟩,Z1776,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z5003 u36 36)⟩,⟨⟨Z1093,(R (R Z7248 u30 30) u94 94),Z1093,Z1093⟩,(R u43 Z2214 43),Z3613,(R (R Z5171 u38 38) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5259 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1137,Z1137⟩,(R u43 Z2246 43),Z3756⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5610 u39 39),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1342,(R (R Z7698 u30 30) u94 94),Z1342,Z1342⟩,(R u113 Z2552 113),(R Z4236 u48 48)⟩,⟨⟨(R u107 Z551 107),(R (R Z5838 u39 39) u48 48),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u91 Z1610 91),(R u113 Z2924 113),(R (R Z4632 u38 38) u48 48)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6853 u30 30) u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1890,Z3319,(R Z5035 u38 38)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5284 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1190 87),(R (R Z7458 u30 30) u94 94),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2323 109),Z3868⟩,⟨⟨(R Z348 u72 72),Z5642,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R (R Z7774 u30 30) u94 94),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,Z2628,(R Z4352 u48 48)⟩,⟨⟨Z614,(R Z6286 u16 16),Z614,Z614⟩,Z1658,(R u60 (R u43 Z3005 43) 60),(R (R Z4912 u36 36) u78 78)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z7002 u30 30) u94 94),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2034,Z3455,(R Z5092 u78 78)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z5442,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1254,(R (R Z7569 u30 30) u94 94),Z1254,Z1254⟩,(R Z2484 u110 110),(R Z4104 u48 48)⟩,⟨⟨(R u65 Z449 65),(R Z5737 u39 39),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u84 Z1450 84),(R u113 Z2720 113),Z4466⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z6574 u30 30) u94 94),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u113 (R u65 Z1723 65) 113),(R u126 (R u109 Z3137 109) 126),Z4960⟩,⟨⟨(R u84 (R Z1039 u83 83) 84),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,Z2177,Z3519,(R (R Z5143 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5480 u36 36),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1309,(R (R Z7653 u30 30) u94 94),Z1309,Z1309⟩,(R u113 Z2517 113),(R (R Z4172 u48 48) u78 78)⟩,⟨⟨Z505,(R Z5774 u48 48),Z505,Z505⟩,(R Z1516 u94 94),(R u87 Z2831 87),(R Z4556 u36 36)⟩,⟨⟨Z776,Z6736,Z776,Z776⟩,(R (R Z1807 u36 36) u39 39),Z3211,(R Z5007 u48 48)⟩,⟨⟨Z1099,(R (R Z7260 u30 30) u94 94),Z1099,Z1099⟩,(R u107 Z2226 107),Z3619,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5263 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,(R (R Z7382 u16 16) u64 64),Z1144,Z1144⟩,(R u107 Z2272 107),Z3769⟩,⟨⟨(R Z298 u78 78),(R (R Z5617 u36 36) u38 38),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1353,(R (R (R Z7704 u30 30) u64 64) u94 94),Z1353,Z1353⟩,(R u113 Z2556 113),Z4320⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5994 u30 30) u94 94),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1614,Z2946,(R (R Z4656 u39 39) u48 48)⟩,⟨⟨(R Z905 u20 20),Z6889,(R Z905 u20 20),(R Z905 u20 20)⟩,(R u109 Z1925 109),Z3328,(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5291 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R Z1197 u83 83) 87),(R Z7502 u83 83),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,(R u109 Z2327 109),Z3882⟩,⟨⟨(R u8 Z359 8),(R Z5710 u39 39),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u91 (R Z1412 u83 83) 91),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,(R u84 Z2670 84),Z4426⟩,⟨⟨(R u45 Z622 45),(R (R Z6400 u64 64) u83 83),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1668,(R u107 (R u91 Z3044 91) 107),Z4922⟩,⟨⟨(R u84 Z1027 84),(R (R Z7007 u30 30) u94 94),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R Z2044 u104 104),Z3463,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5457 u39 39),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1278 u27 27),(R (R Z7597 u30 30) u94 94),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u49 Z2505 49),(R Z4132 u78 78)⟩,⟨⟨Z471,(R (R Z5753 u36 36) u38 38),Z471,Z471⟩,(R Z1489 u30 30),(R u126 Z2768 126),(R Z4526 u39 39)⟩,⟨⟨(R Z746 u16 16),(R (R Z6590 u30 30) u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1756 u38 38),(R u109 Z3145 109),Z4981⟩,⟨⟨(R Z1065 u23 23),(R (R Z7193 u30 30) u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2196,Z3555,(R (R Z5150 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5493 u39 39),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R (R Z7658 u30 30) u94 94),Z1316,Z1316⟩,(R u113 Z2521 113),Z4204⟩,⟨⟨(R Z510 u78 78),(R (R Z5790 u36 36) u38 38),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1575,(R u56 Z2841 56),Z4566⟩,⟨⟨Z822,(R (R (R Z6770 u16 16) u30 30) u94 94),Z822,Z822⟩,(R u107 Z1827 107),(R Z3236 u64 64),(R Z5014 u39 39)⟩,⟨⟨Z1107,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1107,Z1107⟩,(R u107 Z2230 107),Z3641,(R Z5214 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R Z7342 u16 16) u64 64),Z1124,Z1124⟩,(R u107 Z2236 107),Z3708⟩,⟨⟨(R u8 Z249 8),(R Z5599 u36 36),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1327,Z7682,Z1327,Z1327⟩,(R u49 Z2529 49),Z4216⟩,⟨⟨(R u43 Z521 43),(R Z5806 u36 36),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u87 Z1600 87),(R u56 (R u40 Z2850 40) 56),(R Z4572 u48 48)⟩,⟨⟨(R Z828 u72 72),(R (R Z6830 u30 30) u94 94),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1877,Z3262,(R (R Z5022 u36 36) u39 39)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5271,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1177 87),(R Z7443 u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u45 Z2301 45),Z3858⟩,⟨⟨(R u87 Z340 87),(R (R Z5625 u38 38) u39 39),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1359 u94 94),(R (R Z7739 u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2588 49),(R Z4333 u36 36)⟩,⟨⟨(R Z588 u16 16),(R Z6170 u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1625,(R u126 Z2978 126),Z4692⟩,⟨⟨(R u84 Z922 84),(R (R Z6937 u30 30) u94 94),(R u84 Z922 84),(R u84 Z922 84)⟩,Z1979,Z3433,(R Z5062 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5306 u48 48),Z87,Z87⟩,⟨(R u56 Z1216 56),(R (R (R Z7531 u30 30) u83 83) u94 94),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u109 (R u107 Z2409 107) 109),(R Z4052 u78 78)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5719 u36 36),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u60 Z1432 60),(R (R Z7792 u30 30) u94 94),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2700 49),(R Z4438 u38 38)⟩,⟨⟨(R u109 Z660 109),(R (R Z6460 u30 30) u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1673 u94 94),(R (R u60 Z3075 60) u64 64),(R Z4932 u48 48)⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z7086 u30 30) u83 83) u94 94),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u109 (R u107 Z2129 107) 109),Z3491,(R (R Z5122 u48 48) u78 78)⟩⟩,⟨⟨⟨Z182,(R Z5465 u38 38),Z182,Z182⟩,⟨Z1287,(R (R Z7603 u30 30) u94 94),Z1287,Z1287⟩,(R u113 Z2510 113),(R Z4150 u78 78)⟩,⟨⟨Z478,(R (R Z5761 u38 38) u39 39),Z478,Z478⟩,Z1506,(R u126 Z2780 126),(R Z4536 u48 48)⟩,⟨⟨Z753,Z6678,Z753,Z753⟩,Z1772,(R u126 Z3186 126),(R Z4986 u48 48)⟩,⟨⟨Z1076,(R (R Z7229 u30 30) u94 94),Z1076,Z1076⟩,Z2205,Z3589,(R (R Z5164 u36 36) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5242 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1131,Z1131⟩,(R u107 Z2240 107),Z3733⟩,⟨⟨(R Z272 u38 38),Z5607,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1335,(R (R Z7688 u30 30) u94 94),Z1335,Z1335⟩,(R u113 Z2549 113),(R Z4224 u38 38)⟩,⟨⟨(R u107 Z545 107),(R (R Z5823 u38 38) u48 48),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u91 Z1605 91),(R u56 (R u40 Z2859 40) 56),(R Z4620 u36 36)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6849 u30 30) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1886 u104 104),(R u126 Z3306 126),(R (R Z5029 u38 38) u39 39)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5278 u36 36) u39 39),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1184 87),(R (R Z7454 u30 30) u94 94),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 Z2320 109),Z3863⟩,⟨⟨Z344,(R (R Z5633 u39 39) u48 48),Z344,Z344⟩,⟨(R u91 Z1398 91),(R (R Z7769 u30 30) u94 94),(R u91 Z1398 91),(R u91 Z1398 91)⟩,(R u113 Z2612 113),(R Z4349 u48 48)⟩,⟨⟨Z602,(R (R (R Z6258 u16 16) u30 30) u94 94),Z602,Z602⟩,(R (R Z1650 u16 16) u64 64),(R u126 Z2991 126),(R Z4908 u78 78)⟩,⟨⟨Z934,(R (R Z6983 u30 30) u94 94),Z934,Z934⟩,(R (R Z1993 u104 104) u110 110),Z3451,(R (R Z5068 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5436 u39 39),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1229 87),(R (R (R Z7536 u30 30) u83 83) u94 94),(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2480,Z4084⟩,⟨⟨(R u65 Z434 65),(R Z5731 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 (R u84 Z1444 84) 91),Z7843,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,(R u113 Z2714 113),Z4448⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z6536 u30 30) u94 94),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u49 (R u1 Z1688 1) 49),(R u45 Z3117 45),(R Z4957 u36 36)⟩,⟨⟨(R u84 (R Z1036 u83 83) 84),(R (R Z7140 u30 30) u94 94),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,Z2155,Z3501,(R (R Z5140 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5472,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,Z7648,Z1299,Z1299⟩,(R u113 Z2514 113),(R (R Z4164 u39 39) u78 78)⟩,⟨⟨Z499,(R Z5768 u39 39),Z499,Z499⟩,(R Z1513 u94 94),(R u56 Z2792 56),(R Z4553 u36 36)⟩,⟨⟨Z773,Z6719,Z773,Z773⟩,Z1780,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z5004 u38 38)⟩,⟨⟨Z1095,(R Z7256 u64 64),Z1095,Z1095⟩,(R u43 Z2221 43),Z3614,(R (R (R Z5173 u39 39) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5260 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1140,Z1140⟩,(R u60 (R u43 Z2252 43) 60),Z3763⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5611,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1343,(R (R Z7700 u30 30) u94 94),Z1343,Z1343⟩,(R u113 Z2553 113),Z4249⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5842 u39 39),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u91 Z1611 91),(R u113 Z2928 113),(R Z4645 u38 38)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6854 u30 30) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1913 u38 38) u39 39),Z3322,(R Z5036 u39 39)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5285 u38 38) u39 39),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1194 87),(R (R Z7459 u30 30) u94 94),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 Z2324 109),Z3875⟩,⟨⟨(R u8 Z354 8),(R Z5646 u48 48),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1409 91),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u60 (R u56 Z2633 56) 60),Z4366⟩,⟨⟨Z615,(R (R Z6314 u30 30) u94 94),Z615,Z615⟩,Z1659,(R u107 Z3037 107),(R (R Z4913 u38 38) u78 78)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z7004 u30 30) u94 94),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,Z2035,Z3458,(R (R Z5093 u36 36) u78 78)⟩⟩,⟨⟨⟨Z141,Z5454,Z141,Z141⟩,⟨Z1261,(R (R Z7579 u30 30) u94 94),Z1261,Z1261⟩,(R (R Z2485 u104 104) u110 110),(R Z4122 u78 78)⟩,⟨⟨Z455,(R Z5738 u48 48),Z455,Z455⟩,(R u84 Z1453 84),(R u113 Z2725 113),Z4468⟩,⟨⟨(R Z696 u30 30),(R (R Z6582 u30 30) u94 94),(R Z696 u30 30),(R Z696 u30 30)⟩,Z1731,(R u126 (R u109 Z3139 109) 126),(R Z4961 u48 48)⟩,⟨⟨(R u84 (R Z1040 u83 83) 84),(R Z7176 u16 16),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,Z2178,Z3521,(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5483 u38 38) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1310,(R (R Z7655 u30 30) u94 94),Z1310,Z1310⟩,(R u113 Z2518 113),(R Z4186 u78 78)⟩,⟨⟨(R Z506 u78 78),Z5778,(R Z506 u78 78),(R Z506 u78 78)⟩,(R Z1517 u94 94),(R u87 Z2832 87),(R Z4558 u38 38)⟩,⟨⟨Z809,(R (R Z6739 u30 30) u94 94),Z809,Z809⟩,(R u107 Z1815 107),(R Z3232 u64 64),Z5011⟩,⟨⟨Z1101,(R (R Z7261 u30 30) u94 94),Z1101,Z1101⟩,(R u107 Z2227 107),Z3620,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5267,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u94 94),(R (R Z7394 u16 16) u64 64),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u107 Z2273 107),Z3773⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5618 u36 36) u39 39),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1354 u94 94),(R (R Z7733 u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u113 Z2557 113),Z4326⟩,⟨⟨Z565,(R (R Z6066 u30 30) u94 94),Z565,Z565⟩,(R u91 (R u87 Z1615 87) 91),(R u60 Z2949 60),(R Z4672 u39 39)⟩,⟨⟨(R Z906 u20 20),(R (R Z6892 u30 30) u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z1930 109),Z3339,Z5046⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5292 u39 39),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R Z1199 u83 83) 87),(R (R (R Z7503 u30 30) u83 83) u94 94),(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,(R (R u109 Z2328 109) u110 110),Z3883⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5711,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1413,(R (R Z7787 u30 30) u94 94),Z1413,Z1413⟩,(R (R Z2675 u120 120) u124 124),Z4428⟩,⟨⟨(R u45 Z628 45),(R (R Z6414 u30 30) u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1669,(R u107 (R u91 Z3045 91) 107),Z4926⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z2046 u104 104),Z3465,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5458,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u91 Z1281 91),(R (R Z7598 u30 30) u94 94),(R u91 Z1281 91),(R u91 Z1281 91)⟩,(R u113 Z2506 113),(R Z4138 u78 78)⟩,⟨⟨Z472,(R (R Z5754 u36 36) u39 39),Z472,Z472⟩,(R Z1490 u30 30),(R u126 Z2769 126),(R Z4528 u39 39)⟩,⟨⟨(R Z747 u16 16),(R (R Z6594 u30 30) u94 94),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1768,(R u109 Z3147 109),(R Z4982 u36 36)⟩,⟨⟨(R Z1068 u23 23),(R Z7201 u64 64),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2201,Z3560,(R Z5151 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5494 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R (R (R Z7659 u30 30) u64 64) u94 94),Z1317,Z1317⟩,(R u49 Z2524 49),Z4209⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5791 u36 36) u38 38) u48 48),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1576,(R u56 (R u40 Z2843 40) 56),Z4568⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z6784 u30 30) u94 94),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u107 Z1828 107),Z3242,Z5015⟩,⟨⟨Z1108,(R Z7292 u64 64),Z1108,Z1108⟩,(R u107 Z2232 107),Z3649,(R Z5215 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5237,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1125,Z1125⟩,(R u107 Z2237 107),Z3710⟩,⟨⟨(R u8 Z250 8),(R Z5600 u38 38),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1328 u30 30),(R Z7684 u64 64),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u49 Z2530 49),(R Z4218 u36 36)⟩,⟨⟨(R u43 Z525 43),(R (R Z5810 u36 36) u48 48),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1601,(R u56 (R u40 Z2852 40) 56),Z4586⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z6839 u30 30) u94 94),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z1879,Z3263,(R Z5023 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5272 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1178 87),(R (R Z7444 u30 30) u94 94),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 Z2311 45),Z3859⟩,⟨⟨Z341,(R Z5626 u38 38),Z341,Z341⟩,⟨(R u91 Z1389 91),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u113 Z2602 113),(R Z4335 u36 36)⟩,⟨⟨(R Z590 u16 16),Z6174,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1647 u30 30) u64 64),(R u126 Z2979 126),(R Z4706 u48 48)⟩,⟨⟨(R u84 Z923 84),(R (R (R Z6950 u30 30) u83 83) u94 94),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1988,Z3434,(R (R Z5064 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5432,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R (R Z7532 u30 30) u83 83) u94 94),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R u109 (R u107 Z2419 107) 109),Z4070⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z5724 u36 36),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u91 Z1440 91),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u113 Z2708 113),(R Z4440 u38 38)⟩,⟨⟨(R u109 Z663 109),Z6478,(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1674 u94 94),(R (R u60 Z3077 60) u64 64),Z4936⟩,⟨⟨(R u84 Z1033 84),(R (R Z7098 u30 30) u94 94),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u109 (R u107 Z2139 107) 109),Z3496,(R Z5126 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5466 u39 39),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u91 Z1292 91),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u113 Z2511 113),(R Z4152 u78 78)⟩,⟨⟨Z488,(R Z5762 u38 38),Z488,Z488⟩,Z1507,(R Z2783 u120 120),Z4549⟩,⟨⟨Z755,Z6690,Z755,Z755⟩,Z1774,(R u126 Z3189 126),Z4990⟩,⟨⟨(R u87 Z1082 87),(R (R Z7239 u30 30) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R Z2206 u110 110),Z3591,(R (R (R Z5165 u38 38) u39 39) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1133,Z1133⟩,(R u107 Z2241 107),Z3735⟩,⟨⟨Z283,(R Z5608 u36 36),Z283,Z283⟩,⟨Z1336,(R Z7696 u64 64),Z1336,Z1336⟩,(R u113 Z2550 113),(R Z4228 u39 39)⟩,⟨⟨(R u107 Z547 107),(R Z5827 u38 38),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u87 Z1606 87),(R u49 Z2902 49),(R Z4626 u38 38)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6851 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1888 u104 104),(R (R Z3315 u120 120) u124 124),(R Z5030 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5279 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1188 87),(R (R Z7456 u30 30) u94 94),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u109 Z2321 109),Z3864⟩,⟨⟨(R u87 Z345 87),(R Z5637 u39 39),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1399 91),(R (R Z7771 u30 30) u94 94),(R u91 Z1399 91),(R u91 Z1399 91)⟩,(R u113 Z2613 113),(R Z4350 u48 48)⟩,⟨⟨Z603,(R (R (R Z6260 u16 16) u30 30) u94 94),Z603,Z603⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z2996 u124 124),(R Z4910 u78 78)⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z6992 u30 30) u94 94),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,(R Z1994 u110 110),Z3452,(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5437,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R (R Z7537 u30 30) u83 83) u94 94),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R (R Z2482 u104 104) u110 110),(R Z4096 u39 39)⟩,⟨⟨(R u65 Z437 65),(R Z5732 u39 39),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1445 91),(R Z7850 u64 64),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u113 Z2718 113),(R Z4452 u48 48)⟩,⟨⟨(R Z693 u16 16),(R (R Z6570 u30 30) u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u113 (R u65 Z1714 65) 113),(R u45 Z3121 45),(R Z4958 u38 38)⟩,⟨⟨(R u84 (R Z1037 u83 83) 84),(R (R Z7141 u30 30) u94 94),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,Z2175,Z3505,(R (R Z5141 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5475 u36 36),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1305,(R Z7651 u64 64),Z1305,Z1305⟩,(R u113 Z2515 113),(R Z4166 u78 78)⟩,⟨⟨Z500,(R (R Z5769 u39 39) u48 48),Z500,Z500⟩,(R Z1514 u94 94),(R u87 Z2828 87),(R Z4554 u36 36)⟩,⟨⟨Z774,(R (R Z6722 u30 30) u94 94),Z774,Z774⟩,Z1781,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z5005 u39 39)⟩,⟨⟨Z1096,(R (R Z7257 u30 30) u94 94),Z1096,Z1096⟩,(R u43 Z2224 43),Z3615,(R (R Z5178 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5261 u39 39),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u94 94),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u107 Z2269 107),Z3765⟩,⟨⟨(R Z296 u72 72),(R Z5612 u48 48),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1347,(R (R Z7701 u30 30) u94 94),Z1347,Z1347⟩,(R u113 Z2554 113),Z4252⟩,⟨⟨(R u107 Z556 107),(R (R Z5846 u39 39) u48 48),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u87 Z1612 87),(R u113 Z2934 113),(R Z4647 u38 38)⟩,⟨⟨Z883,(R (R (R Z6855 u30 30) u64 64) u94 94),Z883,Z883⟩,(R u109 Z1918 109),Z3325,(R (R Z5037 u39 39) u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5286 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R Z1195 u83 83) 87),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,(R u109 Z2325 109),Z3880⟩,⟨⟨(R u8 Z356 8),(R Z5708 u36 36),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 (R Z1410 u83 83) 91),(R (R Z7778 u30 30) u94 94),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,(R u60 (R u56 Z2639 56) 60),Z4368⟩,⟨⟨Z616,(R (R Z6316 u30 30) u94 94),Z616,Z616⟩,Z1660,(R u107 (R u91 Z3041 91) 107),(R Z4915 u78 78)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z7005 u30 30) u94 94),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,Z2038,Z3460,(R (R Z5095 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5455 u36 36),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1273,(R (R Z7588 u30 30) u94 94),Z1273,Z1273⟩,(R u49 Z2492 49),(R Z4124 u78 78)⟩,⟨⟨Z459,Z5742,Z459,Z459⟩,Z1466,(R u113 Z2726 113),Z4514⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z6586 u30 30) u94 94),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R (R Z1752 u36 36) u38 38),(R u126 (R u109 Z3141 109) 126),Z4965⟩,⟨⟨Z1042,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1042,Z1042⟩,Z2179,Z3524,(R (R Z5148 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5487 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1311,(R (R Z7656 u30 30) u94 94),Z1311,Z1311⟩,(R u113 Z2519 113),(R Z4188 u78 78)⟩,⟨⟨(R Z507 u78 78),(R Z5782 u48 48),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1518,(R u87 Z2833 87),(R Z4560 u38 38)⟩,⟨⟨Z810,(R (R Z6755 u30 30) u94 94),Z810,Z810⟩,(R u107 Z1818 107),(R Z3234 u64 64),(R Z5012 u36 36)⟩,⟨⟨Z1102,(R (R Z7262 u30 30) u94 94),Z1102,Z1102⟩,(R u107 Z2228 107),Z3632,Z5212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5268 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1146 u94 94),(R (R Z7414 u30 30) u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u107 Z2275 107),Z3774⟩,⟨⟨Z300,(R Z5619 u36 36),Z300,Z300⟩,⟨(R Z1355 u94 94),(R (R Z7734 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u113 Z2558 113),Z4328⟩,⟨⟨Z579,(R (R Z6068 u30 30) u94 94),Z579,Z579⟩,(R u91 (R u87 Z1616 87) 91),(R u60 Z2950 60),(R Z4674 u48 48)⟩,⟨⟨(R Z907 u20 20),(R (R Z6908 u30 30) u94 94),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u109 Z1931 109),Z3357,(R Z5050 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5293 u39 39) u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R Z1200 u83 83) 87),(R (R (R Z7513 u30 30) u83 83) u94 94),(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,(R u45 Z2336 45),Z3885⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5712 u48 48),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1425,(R (R Z7788 u30 30) u94 94),Z1425,Z1425⟩,(R u49 Z2682 49),Z4430⟩,⟨⟨(R u45 Z634 45),(R (R Z6416 u30 30) u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1670,(R u60 Z3067 60),Z4927⟩,⟨⟨(R u84 Z1029 84),(R Z7056 u16 16),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R Z2047 u104 104),Z3467,(R Z5117 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z5459 u48 48),Z176,Z176⟩,⟨(R u91 Z1283 91),(R (R Z7600 u30 30) u94 94),(R u91 Z1283 91),(R u91 Z1283 91)⟩,(R u113 Z2507 113),(R Z4140 u78 78)⟩,⟨⟨Z475,(R Z5755 u36 36),Z475,Z475⟩,Z1492,Z2770,Z4530⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1769,(R u109 Z3150 109),(R Z4983 u38 38)⟩,⟨⟨(R u87 Z1070 87),(R (R (R Z7206 u30 30) u83 83) u94 94),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R Z2202 u110 110),Z3564,(R (R (R Z5158 u36 36) u39 39) u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5498,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z7678,Z1321,Z1321⟩,(R u49 Z2525 49),Z4210⟩,⟨⟨Z512,(R (R Z5795 u36 36) u38 38),Z512,Z512⟩,Z1582,(R u56 Z2844 56),(R Z4569 u48 48)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z6797 u30 30) u83 83) u94 94),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R u107 Z1830 107),Z3258,(R Z5016 u48 48)⟩,⟨⟨Z1111,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1111,Z1111⟩,(R u107 Z2233 107),Z3665,Z5216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21771 ok21771)
