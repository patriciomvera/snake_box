import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s25653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 786499) (lf 57349) (lf 57349)) (node (lf 104464276177038) (lf 91270471270436) (lf 104464276177038) (lf 104464276177038)) (lf 8412634141899923931268) (lf 16040960235)) (node (node (lf 84122371432581) (lf 102266661453876) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 936845490522554404) (lf 26941055131685) (lf 26941055131685)) (lf 112713566560397) (lf 1693418338862825560)) (node (node (lf 113809185431687) (lf 1728696) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 9003002017000365523092) (lf 3359031)) (node (node (lf 7822230218758660702340) (lf 936838891842076684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9076653868811560468630) (lf 778319) (lf 3375481))) (node (node (node (lf 1597587) (lf 9664462864) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 96768432144426) (lf 11611185285) (lf 11611185285)) (lf 12101532535098123534404) (lf 15906676909)) (node (node (lf 13624254603) (lf 12483035194) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 114361558712362) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898083468) (lf 3260675)) (node (node (lf 1225005488064806920) (lf 1098994318696153126) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 8929061901273685835922) (lf 2023635) (lf 3424585)) (node (node (lf 10671546503) (lf 936856484028383244) (lf 10671546503) (lf 10671546503)) (lf 105015911211163) (lf 1925315) (lf 10939990040))) (node (node (node (lf 11074117765) (lf 11543085084) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 130853695766576) (lf 15637733541) (lf 15637733541)) (lf 119311039013001) (lf 202317522370664)) (node (node (lf 42334217805837) (lf 14161117196) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8560172052492199690288) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 936862535504150670) (lf 3457297)) (node (node (lf 936845489248239752) (lf 130856045379694) (lf 936845489248239752) (lf 936845489248239752)) (lf 101716973625493) (lf 14564368585) (lf 3473749)) (node (node (lf 972861642219094152) (lf 129751902421006) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 15638241445) (lf 11544059948))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (node (lf 828759099600830600) (lf 13960200254) (lf 828759099600830600) (lf 828759099600830600)) (lf 15772278987) (lf 16443662517)) (node (node (lf 918828891447050372) (lf 1098994317085540366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600039) (lf 130855843856494) (lf 7449600039) (lf 7449600039)) (lf 1990867) (lf 3440927)) (node (node (lf 29139004497941) (lf 78074720927756) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957911) (lf 1810587) (lf 3309923)) (node (node (lf 12550627467) (lf 13959856148) (lf 12550627467) (lf 12550627467)) (lf 46734412161093) (lf 16577847527) (lf 13087752250)))) (node (node (node (node (lf 1138821) (lf 83572547584016) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 12349374500) (lf 352291) (lf 352291)) (lf 5302198343) (lf 16040943787)) (node (node (lf 110511187370117) (lf 116560312827956) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251173) (lf 9002812838871671652388) (lf 3020251173) (lf 3020251173)) (lf 114912724033677) (lf 8255266875)) (node (node (lf 711647915559436422) (lf 15839420524) (lf 711647915559436422) (lf 711647915559436422)) (lf 102816619602099) (lf 680007) (lf 3178813)) (node (node (lf 2080579607) (lf 936842190377009164) (lf 2080579607) (lf 2080579607)) (lf 12416622745) (lf 1585320401457348696) (lf 3473785))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 107763548586026) (lf 125906229502117) (lf 125906229502117)) (lf 114912455614661) (lf 1957999)) (node (node (lf 11476885643) (lf 13422559304) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577771) (lf 1062963872678117418) (lf 130304007577771) (lf 130304007577771)) (lf 12322848423038629232654) (lf 3547567)) (node (node (lf 114908697059469) (lf 1044951123838697520) (lf 114908697059469) (lf 114908697059469)) (lf 7852171315) (lf 2023575) (lf 3391821)) (node (node (lf 1253401) (lf 9003074034455920082956) (lf 1253401) (lf 1253401)) (lf 104466155389082) (lf 8929278100447367282850) (lf 102265520603164))) (node (node (node (lf 13221798021) (lf 12214255644) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 13960101938) (lf 12416508041) (lf 12416508041)) (lf 8560262138234951729288) (lf 1990771)) (node (node (lf 81000834017453136398098436) (lf 950367282910494732) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288686607) (lf 1062963873080770608) (lf 3288686607) (lf 3288686607)) (lf 114912858317001) (lf 3424531)) (node (node (lf 10134659219) (lf 1071986461069115487) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 761939) (lf 3490135)) (node (node (lf 972878684850651272) (lf 936845489046159374) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228309023) (lf 16443547845) (lf 12080930868))) (node (node (node (lf 40133852274697) (lf 113260301500446) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432230536) (lf 129755526299716) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1679437) (lf 1103514964915290292)) (node (node (lf 1140973575) (lf 950356288330924052) (lf 1140973575) (lf 1140973575)) (node (lf 11142328842870677880846) (lf 1044949475510779966) (lf 11142328842870677880846) (lf 11142328842870677880846)) (lf 102762974726248130400632900) (lf 3178789)) (node (node (lf 46731190509573) (lf 93467883945996) (lf 46731190509573) (lf 46731190509573)) (lf 135802102669479) (lf 120960373571738) (lf 3309933)) (node (node (lf 10478164980977407000588) (lf 134150351650836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 97926681079912863791333380) (lf 15503777959) (lf 13423370312)))) (node (node (node (node (lf 1138823) (lf 94567664025616) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 129753378816036) (lf 1400995) (lf 1400995)) (lf 15503794375) (lf 7315742797)) (node (node (lf 13490069641) (lf 112162400469046) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964941) (lf 1098979475154960420) (lf 59926403964941) (lf 59926403964941)) (lf 130306960629957) (lf 16376496348)) (node (node (lf 927828394321764486) (lf 950356289404665892) (lf 927828394321764486) (lf 927828394321764486)) (lf 133603213615283) (lf 581655) (lf 3547567)) (node (node (lf 3691241495) (lf 8707655913298387664908) (lf 3691241495) (lf 3691241495)) (lf 4228341803) (lf 1892581) (lf 3219847))) (node (node (node (lf 2483200005) (lf 112160387203096) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 130853293113386) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912455614601) (lf 909391)) (node (node (lf 15944059559947) (lf 116562057658446) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390243469) (lf 114361558761520) (lf 97318390243469) (lf 97318390243469)) (lf 131405666967751) (lf 3293449)) (node (node (lf 97316510998665) (lf 116011631575108) (lf 97316510998665) (lf 97316510998665)) (lf 7852171301) (lf 729173) (lf 3408207)) (node (node (lf 1261056275853262868) (lf 91268994875406) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 3959857181) (lf 7315693637) (lf 1597468))) (node (node (node (lf 4764803079) (lf 13422362652) (lf 4764803079) (lf 4764803079)) (node (lf 15637815461) (lf 134152364916786) (lf 15637815461) (lf 15637815461)) (lf 5302231115) (lf 16577880243)) (node (node (lf 95117487743109) (lf 1098994316951322636) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485351) (lf 1062950679075455026) (lf 7449485351) (lf 7449485351)) (lf 114912791199944) (lf 3473689)) (node (node (lf 12013723795) (lf 78074452492296) (lf 12013723795) (lf 12013723795)) (lf 1098979476296204436) (lf 680011) (lf 3375457)) (node (node (lf 1946378251) (lf 1071971070053826574) (lf 1946378251) (lf 1946378251)) (lf 12819292319) (lf 1892455) (lf 12214255651))) (node (node (node (lf 9740205143287027277830) (lf 100067101294636) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532266470469812234) (lf 16376266868) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 12249052438445024641036) (lf 2023667)) (node (node (lf 2080497675) (lf 1071972719723921428) (lf 2080497675) (lf 2080497675)) (node (lf 3288702993) (lf 1062963874422947908) (lf 3288702993) (lf 3288702993)) (lf 134704738771093) (lf 3326245)) (node (node (lf 117110136283283) (lf 107761535320076) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 6510321693) (lf 3408241)) (node (node (lf 10551960982613777399822) (lf 828759098391920660) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 112713432342661) (lf 860261) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 109960827043856) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608674) (lf 96768163708966) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 15503777927) (lf 15906726093)) (node (node (lf 2885787659) (lf 109963645616186) (lf 2885787659) (lf 2885787659)) (node (lf 7315267629) (lf 1071971071530221604) (lf 7315267629) (lf 7315267629)) (lf 8117504253868195217548) (lf 16510730430)) (node (node (lf 26939175854093) (lf 1062965521542905892) (lf 26939175854093) (lf 26939175854093)) (lf 6863008549520194945170) (lf 1777863) (lf 3260741)) (node (node (lf 10268893319) (lf 7231979437793722482700) (lf 10268893319) (lf 10268893319)) (lf 8254873651) (lf 1925351) (lf 9663963152))) (node (node (node (lf 10000343173) (lf 954846690329395224) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 107763951239216) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 128107668906181) (lf 7449976937)) (node (node (lf 24740957921293) (lf 950356287525617672) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 936853187909369904) (lf 792728653582860428) (lf 792728653582860428)) (lf 113813078204559) (lf 3260685)) (node (node (lf 936828446616682632) (lf 1062965523690389572) (lf 936828446616682632) (lf 936828446616682632)) (lf 134702591025331) (lf 6510288921) (lf 3539279)) (node (node (lf 101715094462613) (lf 104463134605326) (lf 101715094462613) (lf 101715094462613)) (lf 173726729928748) (lf 6778560549) (lf 116561319460892))) (node (node (node (lf 13355786375) (lf 786460) (lf 13355786375) (lf 13355786375)) (node (lf 12416589961) (lf 15570763880) (lf 12416589961) (lf 12416589961)) (lf 99740291179273090748661770) (lf 7852564565)) (node (node (lf 774698310208405636) (lf 950350790370050062) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 8781713126461723738162) (lf 2886000655) (lf 2886000655)) (lf 696403) (lf 3440925)) (node (node (lf 15944596496403) (lf 13959757832) (lf 15944596496403) (lf 15944596496403)) (lf 11437512784544503578646) (lf 1007643) (lf 3490145)) (node (node (lf 10671579283) (lf 96766955749396) (lf 10671579283) (lf 10671579283)) (lf 1614019) (lf 16040927463) (lf 918841538581725238))) (node (node (node (lf 110510650499207) (lf 113261241024556) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578930204834) (lf 6494019616045590200356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912724082885) (lf 16577781943)) (node (node (lf 5301854223) (lf 11409186858) (lf 5301854223) (lf 5301854223)) (lf 11879686289) (lf 9003002018649834406084) (lf 3408175)) (node (node (lf 117110136283269) (lf 130851279847436) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651925158) (lf 14832804045) (lf 3506545)) (node (node (lf 105014031999119) (lf 114361558532116) (lf 105014031999119) (lf 105014031999119)) (lf 117111747289221) (lf 128108541542600) (lf 14227767363))))) (node (node (node (node (node (lf 90117) (lf 1597536) (lf 90117) (lf 90117)) (node (lf 855771350710796430) (lf 93469494558756) (lf 855771350710796430) (lf 855771350710796430)) (lf 8412670170696942895236) (lf 15906726091)) (node (node (lf 9731907717) (lf 109963242962996) (lf 9731907717) (lf 9731907717)) (node (lf 3288703019) (lf 8560081973902582349860) (lf 3288703019) (lf 3288703019)) (lf 130305886871693) (lf 206716105719896)) (node (node (lf 113810124972175) (lf 14161576004) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 729159) (lf 3408183)) (node (node (lf 954862087049461892) (lf 8707601870102859120652) (lf 954862087049461892) (lf 954862087049461892)) (lf 12416639157) (lf 778271) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 10200776728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 97867943788586) (lf 15369347237) (lf 15369347237)) (lf 12101460469257547055112) (lf 130307497500845)) (node (node (lf 10403045515) (lf 112163608428616) (lf 10403045515) (lf 10403045515)) (node (lf 7315234829) (lf 7231979454286396899370) (lf 7315234829) (lf 7315234829)) (lf 1695823) (lf 3293443)) (node (node (lf 1225005488064790536) (lf 116010826203184) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1482805) (lf 1728663) (lf 3457353)) (node (node (lf 12282224791) (lf 8707745985290935238668) (lf 12282224791) (lf 12282224791)) (lf 102816351084699) (lf 1925283) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 918828887084204060) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 134152230699056) (lf 12416589991) (lf 12416589991)) (lf 8560262142083443769540) (lf 202317522370608)) (node (node (lf 80999653353768227677749252) (lf 950349690724188172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 8707746005082144538672) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1071971074416656526) (lf 3490065)) (node (node (lf 1204243) (lf 1062977069569114216) (lf 1204243) (lf 1204243)) (lf 134702591025317) (lf 14564368537) (lf 3539285)) (node (node (lf 972878684850667668) (lf 130851414065166) (lf 972878684850667668) (lf 972878684850667668)) (lf 4228341815) (lf 16443613413) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 102265185058846) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 127556100358206) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 13893197963) (lf 16443547861)) (node (node (lf 918828891648401540) (lf 14161182740) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449403407) (lf 1062977067757174888) (lf 7449403407) (lf 7449403407)) (lf 1728659) (lf 3473695)) (node (node (lf 46731190542357) (lf 936826797213990924) (lf 46731190542357) (lf 46731190542357)) (lf 135802102669491) (lf 1728715) (lf 3178861)) (node (node (lf 837756402512576650) (lf 127553281785876) (lf 837756402512576650) (lf 837756402512576650)) (lf 46734143692805) (lf 16040911047) (lf 107214866743354)))) (node (node (node (node (lf 1204357) (lf 774698303697944592) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 104464611000356) (lf 417827) (lf 417827)) (lf 6912860231) (lf 15772246187)) (node (node (lf 13490004101) (lf 12080382004) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 114361558663204) (lf 59926403964965) (lf 59926403964965)) (lf 130306960662733) (lf 2007277)) (node (node (lf 7600770206283894702214) (lf 15973638254) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 100617462112403) (lf 974931) (lf 3244349)) (node (node (lf 3691192343) (lf 8707628891700623392780) (lf 3691192343) (lf 3691192343)) (lf 101717040857240) (lf 193520556818524) (lf 3506553))) (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 13960036394) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128106595147973) (lf 7449960527)) (node (node (lf 13624500363) (lf 113263388508236) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 1071971071932874794) (lf 95119232770189) (lf 95119232770189)) (lf 12322920488879339945998) (lf 3178761)) (node (node (lf 97316511015049) (lf 1062965522348212272) (lf 97316511015049) (lf 97316511015049)) (lf 29140480991253) (lf 1108004269683425430) (lf 3440973)) (node (node (lf 13745439023113) (lf 81373390077966) (lf 13745439023113) (lf 13745439023113)) (lf 102816283967642) (lf 7852597349) (lf 286748))) (node (node (node (lf 7231862348606289805445) (lf 954863182198259740) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 127555295051826) (lf 15637733513) (lf 15637733513)) (lf 8560262142083443769480) (lf 7852679219)) (node (node (lf 95117487743115) (lf 1044951121422778380) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449485355) (lf 1071971072335527984) (lf 7449485355) (lf 7449485355)) (lf 114912858316945) (lf 3375385)) (node (node (lf 10403094675) (lf 76974940848136) (lf 10403094675) (lf 10403094675)) (lf 1098979476296319140) (lf 761931) (lf 3359067)) (node (node (lf 1269787) (lf 114361558482958) (lf 1269787) (lf 1269787)) (lf 105015911309471) (lf 16443547813) (lf 12080144436))) (node (node (node (lf 9739988966106397196292) (lf 116558836432926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 15570960488) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 42336231399437) (lf 2023543)) (node (node (lf 2080514063) (lf 116010825973780) (lf 2080514063) (lf 2080514063)) (node (lf 11142328850567661961230) (lf 8707908142365311565886) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 102762089264516544363790356) (lf 3227941)) (node (node (lf 46732801187861) (lf 96766418878476) (lf 46732801187861) (lf 46732801187861)) (lf 105015642841255) (lf 1810525) (lf 3342701)) (node (node (lf 1302559) (lf 6567779561946705330196) (lf 1302559) (lf 1302559)) (lf 97926681115941660810297348) (lf 9076870068535266164902) (lf 13690830883)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 130852890460196) (lf 1466531) (lf 1466531)) (lf 13490512007) (lf 7315693645)) (node (node (lf 13490135177) (lf 113261912113206) (lf 13490135177) (lf 13490135177)) (node (lf 3288703013) (lf 936856485638996004) (lf 3288703013) (lf 3288703013)) (lf 130305886822541) (lf 2023663)) (node (node (lf 927828394254614662) (lf 116010826104868) (lf 927828394254614662) (lf 927828394254614662)) (lf 102816619585683) (lf 974871) (lf 3178821)) (node (node (lf 3691175943) (lf 9002803818478277361676) (lf 3691175943) (lf 3691175943)) (lf 8254906427) (lf 1925349) (lf 3416479))) (node (node (node (lf 4630683653) (lf 113259898847256) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 134151828045866) (lf 12282290311) (lf 12282290311)) (lf 119311039013061) (lf 16040943823)) (node (node (lf 42332338626571) (lf 13825212494) (lf 42332338626571) (lf 42332338626571)) (node (lf 130304007577765) (lf 1044936280431722544) (lf 130304007577765) (lf 130304007577765)) (lf 114912858267791) (lf 3326217)) (node (node (lf 114908697043081) (lf 127557510299752) (lf 114908697043081) (lf 114908697043081)) (lf 7852171285) (lf 5973385241) (lf 3440975)) (node (node (lf 10330573011789929414664) (lf 93468018163726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959791645) (lf 7315693605) (lf 112163272884252))) (node (node (node (lf 9597689991) (lf 13690830876) (lf 9597689991) (lf 9597689991)) (node (lf 12416491657) (lf 12752191550) (lf 12416491657) (lf 12416491657)) (lf 5167996939) (lf 1108019665060905138)) (node (node (lf 112709673787525) (lf 950340894765252622) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259855) (lf 1071957878330212402) (lf 4228259855) (lf 4228259855)) (lf 114912791199888) (lf 3490073)) (node (node (lf 12013756563) (lf 96766150443016) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 1007699) (lf 3408225)) (node (node (lf 3959660571) (lf 90169885884436) (lf 3959660571) (lf 3959660571)) (lf 105015844192414) (lf 7047274567) (lf 12215148598))) (node (node (node (lf 9740205143287027277828) (lf 102266124582956) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102815948431499) (lf 129757942218856) (lf 102815948431499) (lf 102815948431499)) (lf 12249124496039062568972) (lf 16577880247)) (node (node (lf 43432789794827) (lf 1098994317488193556) (lf 43432789794827) (lf 43432789794827)) (node (lf 401453) (lf 1062977069367787624) (lf 401453) (lf 401453)) (lf 134705007206597) (lf 3162407)) (node (node (lf 99516071190661) (lf 13959790604) (lf 99516071190661) (lf 99516071190661)) (lf 105015642742935) (lf 6241820749) (lf 3441009)) (node (node (lf 10551960982613777367054) (lf 936845489448812564) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 125908377215173) (lf 860233) (lf 13826023502)))) (node (node (node (node (lf 1335435) (lf 112159850332176) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 104464745218086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486430125394151096454) (lf 15906726061)) (node (node (lf 9597722763) (lf 112162668904506) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 114361558679590) (lf 59926672416781) (lf 59926672416781)) (lf 8707800064226900869260) (lf 3162371)) (node (node (lf 26939175854089) (lf 1071972720797663268) (lf 26939175854089) (lf 26939175854089)) (lf 8929061901273753084066) (lf 2023641) (lf 3293509)) (node (node (lf 12282175639) (lf 8560145011103226118156) (lf 12282175639) (lf 12282175639)) (lf 8254873643) (lf 1990887) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 10603446300) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 13960085552) (lf 11879637157) (lf 11879637157)) (lf 119310502109321) (lf 7449976881)) (node (node (lf 42333143965709) (lf 1062965519663857672) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 8560145030894435418160) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 131405532717199) (lf 3293453)) (node (node (lf 7674638247921714299016) (lf 1071972722945146948) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 99517816152213) (lf 729161) (lf 3375445)) (node (node (lf 101715094446217) (lf 107761669537806) (lf 101715094446217) (lf 101715094446217)) (lf 173726729928732) (lf 15906709733) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 954875276826345500) (lf 10134610055) (lf 10134610055)) (node (lf 15637881009) (lf 15839199340) (lf 15637881009) (lf 15637881009)) (lf 13893214411) (lf 7852433461)) (node (node (lf 918813498284261508) (lf 950356287928270862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436199) (lf 1044939579503476798) (lf 7449436199) (lf 7449436199)) (lf 679955) (lf 3522845)) (node (node (lf 46730922074131) (lf 130851011411976) (lf 46730922074131) (lf 46730922074131)) (lf 11437512780695877238806) (lf 104576584825608356753915930) (lf 3514795)) (node (node (lf 10671579275) (lf 97866467393556) (lf 10671579275) (lf 10671579275)) (lf 1630403) (lf 16577798375) (lf 12482723875))) (node (node (node (lf 10268778631) (lf 116559775957036) (lf 10268778631) (lf 10268778631)) (node (lf 1053936882281627786) (lf 936842191987621924) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 130306155323595) (lf 1693418338862825560)) (node (node (lf 87420906365067) (lf 14161362986) (lf 87420906365067) (lf 87420906365067)) (lf 11879678096) (lf 8117540287063797563540) (lf 3522863)) (node (node (lf 810731505810817156) (lf 134149814779916) (lf 810731505810817156) (lf 810731505810817156)) (lf 9076653869361651925142) (lf 1810645) (lf 3178869)) (node (node (lf 87421510402190) (lf 1098979474081218580) (lf 87421510402190) (lf 87421510402190)) (lf 125907840311429) (lf 1925227) (lf 14228676692))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918844288233209928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 96768029491236) (lf 303139) (lf 303139)) (lf 8412670172895966150788) (lf 15906726059)) (node (node (lf 110510650499205) (lf 112162266251316) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 8707655926492527198244) (lf 26941055131661) (lf 26941055131661)) (lf 121510062301381) (lf 206715971502168)) (node (node (lf 113810124955787) (lf 1728720) (lf 113810124955787) (lf 113810124955787)) (lf 92484965266054652776169490) (lf 974937) (lf 3424567)) (node (node (lf 954862087250813060) (lf 8560036924712169029644) (lf 954862087250813060) (lf 954862087250813060)) (lf 101717107974297) (lf 1585320401457348696) (lf 3424633))) (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 12349423658) (lf 12148056197) (lf 12148056197)) (lf 12101532535098123534344) (lf 15906480301)) (node (node (lf 11476787339) (lf 113263120072776) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 8560145027595900534826) (lf 97318390292645) (lf 97318390292645)) (lf 61028197556295) (lf 3350935)) (node (node (lf 79724190736521) (lf 950367285326413872) (lf 79724190736521) (lf 79724190736521)) (lf 3557187621) (lf 2023623) (lf 3490121)) (node (node (lf 12282159239) (lf 1044949472155336716) (lf 12282159239) (lf 12282159239)) (lf 104466155454634) (lf 1990851) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 954857684640038940) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 12349489202) (lf 11879637129) (lf 11879637129)) (lf 7969930299079227113608) (lf 202317522337840)) (node (node (lf 81000834017446539126980612) (lf 950356287794053132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288686631) (lf 8781532981377116962864) (lf 3288686631) (lf 3288686631)) (lf 1071971074416623758) (lf 3522833)) (node (node (lf 3422724115) (lf 1071984268823871592) (lf 3422724115) (lf 3422724115)) (lf 134702591025301) (lf 14564270233) (lf 3359063)) (node (node (lf 7969822186296669536392) (lf 936838891976294414) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638576148511) (lf 15906676933) (lf 13087637548))) (node (node (node (lf 7305658333200028598407) (lf 109961766567966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881714614408) (lf 129755123646526) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15772246155) (lf 16443547829)) (node (node (lf 1171471) (lf 950349691261059092) (lf 1171471) (lf 1171471)) (node (lf 7449600015) (lf 1071984267011932264) (lf 7449600015) (lf 7449600015)) (lf 1744981) (lf 3490079)) (node (node (lf 46730922074117) (lf 81373255860236) (lf 46730922074117) (lf 46730922074117)) (lf 135802505339063) (lf 1728667) (lf 3244397)) (node (node (lf 1946329101) (lf 129752305074196) (lf 1946329101) (lf 1946329101)) (lf 55531042086981) (lf 16040911015) (lf 13422362659)))) (node (node (node (node (lf 1335429) (lf 9663905808) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 13959987236) (lf 1351843) (lf 1351843)) (lf 5302181895) (lf 1071986469458493610)) (node (node (lf 10268844169) (lf 102266795671606) (lf 10268844169) (lf 10268844169)) (node (lf 3020251149) (lf 1062950678135930916) (lf 3020251149) (lf 3020251149)) (lf 121510062301325) (lf 2007261)) (node (node (lf 927820697673220230) (lf 16376291444) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602945179827) (lf 778311) (lf 3277117)) (node (node (lf 2080563219) (lf 7231916387398939181068) (lf 2080563219) (lf 2080563219)) (lf 1531963) (lf 193520556818520) (lf 3539321))) (node (node (node (lf 2483134469) (lf 102264782405656) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 127554758180906) (lf 1368103) (lf 1368103)) (lf 110514274869385) (lf 7449927759)) (node (node (lf 7453250302387237781643) (lf 116561923440716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 828760199782613040) (lf 130303739125925) (lf 130303739125925)) (lf 12322920488879339913230) (lf 3211529)) (node (node (lf 114908697059465) (lf 1098994319367241776) (lf 114908697059465) (lf 114908697059465)) (lf 64324987412501) (lf 6510288981) (lf 3457357)) (node (node (lf 1261021641035644936) (lf 936830095883141134) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855786745484361882) (lf 7047258181) (lf 1335324))) (node (node (node (lf 1006706695) (lf 12482723868) (lf 1006706695) (lf 1006706695)) (node (lf 12416589989) (lf 129754318340146) (lf 12416589989) (lf 12416589989)) (lf 8560262142083443753096) (lf 16577896691)) (node (node (lf 112709673787531) (lf 1062965519932293132) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228259879) (lf 8707908134668730171440) (lf 4228259879) (lf 4228259879)) (lf 114912858284177) (lf 3408153)) (node (node (lf 12013707411) (lf 7010393326728413020168) (lf 12013707411) (lf 12013707411)) (lf 1098979476296319124) (lf 1007709) (lf 3391835)) (node (node (lf 2080612379) (lf 1044949472289554446) (lf 2080612379) (lf 2080612379)) (lf 12819325111) (lf 15369543845) (lf 13087703092))) (node (node (node (lf 9740205138888510980100) (lf 10603986974) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 15839395948) (lf 1400875) (lf 1400875)) (lf 59928551661581) (lf 974963)) (node (node (lf 43432789811215) (lf 1044951121959649300) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328850567259275278) (lf 8781695118660283990078) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 102762974726248130400632852) (lf 3260709)) (node (node (lf 99516071190675) (lf 12349177868) (lf 99516071190675) (lf 99516071190675)) (lf 105015642841239) (lf 6510321749) (lf 3285391)) (node (node (lf 10551960965571011592206) (lf 828752501322055700) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 97926681115943859833552900) (lf 1908841) (lf 13691805772)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 134151425392676) (lf 1351717) (lf 1351717)) (lf 15503843527) (lf 7315497005)) (node (node (lf 1138699) (lf 116560447045686) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1044949473765949476) (lf 26941055082509) (lf 26941055082509)) (lf 130306960629901) (lf 2023615)) (node (node (lf 1187857) (lf 950363985986175012) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 103367511432038938879508502) (lf 3195205)) (node (node (lf 10268893331) (lf 114361558466572) (lf 10268893331) (lf 10268893331)) (lf 3959840811) (lf 1990885) (lf 3383707))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 97868346441776) (lf 15503646887) (lf 15503646887)) (lf 128107132035269) (lf 16040911055)) (node (node (lf 42333143932939) (lf 14227865684) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 1062950678941237296) (lf 130304007577741) (lf 130304007577741)) (lf 131405666967695) (lf 3195149)) (node (node (lf 114910844559501) (lf 129756533555308) (lf 114910844559501) (lf 114910844559501)) (lf 101716973740197) (lf 6510288969) (lf 3457359)) (node (node (lf 1261056275853262856) (lf 96766553096206) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 3557138461) (lf 7852564549) (lf 113260637044764))) (node (node (node (lf 10134560903) (lf 13825064988) (lf 10134560903) (lf 10134560903)) (node (lf 15637880997) (lf 13154844740) (lf 15637880997) (lf 15637880997)) (lf 7181295691) (lf 2007157)) (node (node (lf 112711552868493) (lf 14161133582) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485327) (lf 8560145031993947045938) (lf 7449485327) (lf 7449485327)) (lf 114912791167120) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 12349145096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 1007691) (lf 3440993)) (node (node (lf 3959676955) (lf 91269397528596) (lf 3959676955) (lf 3959676955)) (lf 565315) (lf 7047274535) (lf 12214362166))) (node (node (node (lf 84122371432583) (lf 109962706092076) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167038635) (lf 130857453863016) (lf 129205167038635) (lf 129205167038635)) (lf 12249124504285601153036) (lf 2023655)) (node (node (lf 5301723147) (lf 14161313828) (lf 5301723147) (lf 5301723147)) (node (lf 401425) (lf 1071984268622545000) (lf 401425) (lf 401425)) (lf 121510330671253) (lf 3162411)) (node (node (lf 117108257235077) (lf 127552744914956) (lf 117108257235077) (lf 117108257235077)) (lf 135802505322663) (lf 6241820701) (lf 3457393)) (node (node (lf 86441664369572064459407374) (lf 8560081965106489327636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 117111478853765) (lf 15638257865) (lf 14227767331)))) (node (node (node (node (lf 1597579) (lf 113259361976336) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 13960003622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1646665) (lf 130307900154029)) (node (node (lf 10403029131) (lf 113262180548666) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 1044949473900167206) (lf 3020201997) (lf 3020201997)) (lf 8707854109071898132620) (lf 3195139)) (node (node (lf 26939175837705) (lf 950357389050527782) (lf 26939175837705) (lf 26939175837705)) (lf 8929043885775664726162) (lf 1777815) (lf 3342661)) (node (node (lf 10671546515) (lf 8707718963693170966540) (lf 10671546515) (lf 10671546515)) (lf 105015911276715) (lf 1892547) (lf 837759151089598488))) (node (node (node (lf 13221568645) (lf 927828389891653660) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 127555160834096) (lf 12416508069) (lf 12416508069)) (lf 128106595131529) (lf 7449944113)) (node (node (lf 42334217707533) (lf 1071972718918615048) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 8707718983484380266544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 131405532684431) (lf 3375377)) (node (node (lf 936845489248256140) (lf 127557510496360) (lf 936845489248256140) (lf 936845489248256140)) (lf 134702322573477) (lf 5973286937) (lf 3391829)) (node (node (lf 119309428007061) (lf 13959806990) (lf 119309428007061) (lf 119309428007061)) (lf 1423169371576303644) (lf 16443580645) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 94568603549726) (lf 11208351879) (lf 11208351879)) (node (lf 15637815433) (lf 15973417070) (lf 15637815433) (lf 15637815433)) (lf 15772262603) (lf 13724904574675183108148)) (node (node (lf 7527046280383705464964) (lf 116010825924622) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449436175) (lf 127557308973160) (lf 7449436175) (lf 7449436175)) (lf 1745107) (lf 3359007)) (node (node (lf 46731190509587) (lf 7010528434717234380808) (lf 46731190509587) (lf 46731190509587)) (lf 11437512784544503480342) (lf 1810643) (lf 3539297)) (node (node (lf 12550660251) (lf 12349243412) (lf 12550660251) (lf 12550660251)) (lf 1663171) (lf 15638257863) (lf 12483584058))) (node (node (node (lf 110511187370119) (lf 11543511084) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 8707628904894762926116) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 114912724082829) (lf 206716105818216)) (node (node (lf 113809185431691) (lf 14161412144) (lf 113809185431691) (lf 113809185431691)) (lf 1466419) (lf 9003002018649834406036) (lf 3162419)) (node (node (lf 954846693886673028) (lf 6272631652368769122316) (lf 954846693886673028) (lf 954846693886673028)) (lf 9076626847213796245654) (lf 1810637) (lf 3277173)) (node (node (lf 104464276209814) (lf 1044949472692207636) (lf 104464276209814) (lf 104464276209814)) (lf 8412670172896167502018) (lf 7449976939) (lf 786467))))) (node (node (node (node (node (lf 1106053) (lf 954875284275494988) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 97867541135396) (lf 319523) (lf 319523)) (lf 1630279) (lf 16040943819)) (node (node (lf 10268778629) (lf 113261777895476) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416811) (lf 8781442902787499622436) (lf 59926672416811) (lf 59926672416811)) (lf 130306155323589) (lf 8255332411)) (node (node (lf 113810124955783) (lf 15570985064) (lf 113810124955783) (lf 113810124955783)) (lf 92487031319405306755432466) (lf 729111) (lf 3506487)) (node (node (lf 1237015) (lf 6494019602851450667020) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 1585320401457348696) (lf 3449251))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 104465013653546) (lf 99517413499013) (lf 99517413499013)) (lf 12101532535098123517960) (lf 1067481769849749676)) (node (node (lf 13624270987) (lf 116561655005256) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 1044949474168602666) (lf 97318390292621) (lf 97318390292621)) (lf 12322920488879339946054) (lf 3514795)) (node (node (lf 97316511015053) (lf 116012436815920) (lf 97316511015053) (lf 97316511015053)) (lf 3557187605) (lf 1630359) (lf 3162443)) (node (node (lf 6715326495144419672198) (lf 1062963870664851468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466155454618) (lf 1990819) (lf 918841536568459288))) (node (node (node (lf 13221666949) (lf 12080021532) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 104465550524466) (lf 15637815463) (lf 15637815463)) (lf 8560226109437932765320) (lf 202317388120112)) (node (node (lf 81000834017453136196747268) (lf 116010825908236) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259883) (lf 1044949474571255856) (lf 4228259883) (lf 4228259883)) (lf 1071970524325265550) (lf 3358995)) (node (node (lf 82814444134824463330082835) (lf 1071986467847127148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 134702322458773) (lf 119311240331416) (lf 3408215)) (node (node (lf 972878684850667656) (lf 936842190511226894) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228341791) (lf 15906676901) (lf 12080021539))) (node (node (node (lf 1122313) (lf 112160789856286) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 13960249412) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8634004080183119200394) (lf 16443416757)) (node (node (lf 1140973579) (lf 950350790772703252) (lf 1140973579) (lf 1140973579)) (node (lf 11142112670088564097038) (lf 1071986466035187820) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 64327135043605) (lf 3522847)) (node (node (lf 46732801155093) (lf 90169349013516) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 1663131) (lf 3260781)) (node (node (lf 6241361933) (lf 130851816718356) (lf 6241361933) (lf 6241361933)) (lf 46734412128261) (lf 16577781927) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 127554355527716) (lf 1368227) (lf 1368227)) (lf 13893181639) (lf 1941613)) (node (node (lf 110511187435657) (lf 109963377180726) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315234859) (lf 1071957877390688292) (lf 7315234859) (lf 7315234859)) (lf 130306155323533) (lf 1941725)) (node (node (lf 927828394321764490) (lf 950350791846445092) (lf 927828394321764490) (lf 927828394321764490)) (lf 102816485367955) (lf 974919) (lf 3350935)) (node (node (lf 2080563207) (lf 936845488911941644) (lf 2080563207) (lf 2080563207)) (lf 4228341811) (lf 106994141370981130044981282) (lf 3187075))) (node (node (node (lf 4630618117) (lf 109961363914776) (lf 4630618117) (lf 4630618117)) (node (lf 3691307015) (lf 129753781469226) (lf 3691307015) (lf 3691307015)) (lf 128107132035271) (lf 909415)) (node (node (lf 1155085) (lf 13690994764) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 936846590839504944) (lf 130303739125901) (lf 130303739125901)) (lf 114912858300559) (lf 3227913)) (node (node (lf 114910844559503) (lf 116011228921918) (lf 114910844559503) (lf 114910844559503)) (lf 3557072917) (lf 5973385289) (lf 3359055)) (node (node (lf 10330573011789929414664) (lf 90169483231246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959857197) (lf 7047258149) (lf 548892))) (node (node (node (lf 2617319431) (lf 954865381221548060) (lf 2617319431) (lf 2617319431)) (node (lf 11879620745) (lf 130853829984306) (lf 11879620745) (lf 11879620745)) (lf 1663051) (lf 16443662515)) (node (node (lf 112711552835723) (lf 1071972719187050508) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288653839) (lf 9003056039848619868208) (lf 3288653839) (lf 3288653839)) (lf 114912724066449) (lf 3424537)) (node (node (lf 10403111059) (lf 936825697433911304) (lf 10403111059) (lf 10403111059)) (lf 1098977826827436180) (lf 761883) (lf 3318163)) (node (node (lf 1946378259) (lf 1062963870799069198) (lf 1946378259) (lf 1946378259)) (lf 12819325087) (lf 9003074085041038983332) (lf 918841538447507508))) (node (node (node (lf 9740205143286557491204) (lf 98967589650476) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7181131819) (lf 15973613678) (lf 7181131819) (lf 7181131819)) (lf 12249124504285601153092) (lf 974903)) (node (node (lf 5301739535) (lf 1062965520469164052) (lf 5301739535) (lf 5301739535)) (node (lf 1450033) (lf 8781713133058793504830) (lf 1450033) (lf 1450033)) (lf 134704738771141) (lf 3309861)) (node (node (lf 117108257235091) (lf 104463000387596) (lf 117108257235091) (lf 117108257235091)) (lf 135802505322675) (lf 6510321741) (lf 3375473)) (node (node (lf 10551960982613777399830) (lf 9002749779680795328532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 117111747322053) (lf 860263) (lf 13825064995)))) (node (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 93469628776486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13893165191) (lf 13429720636300764741676)) (node (node (lf 1006739467) (lf 12214599734) (lf 1006739467) (lf 1006739467)) (node (lf 3288702989) (lf 1062963872275464228) (lf 3288702989) (lf 3288702989)) (lf 8707854109071898132676) (lf 1958079)) (node (node (lf 9346855575561) (lf 1044951123033391140) (lf 9346855575561) (lf 9346855575561)) (lf 133602945163411) (lf 1777875) (lf 3227973)) (node (node (lf 10671562903) (lf 1062950676525318156) (lf 10671562903) (lf 10671562903)) (lf 3959840795) (lf 1876163) (lf 89619861569552))) (node (node (node (lf 9463472261) (lf 10201333784) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 12349472816) (lf 15503515783) (lf 15503515783)) (lf 114912455598217) (lf 131407344877774)) (node (node (lf 15944059559941) (lf 14161084424) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 1071957878195994672) (lf 130303739076749) (lf 130303739076749)) (lf 131405532717255) (lf 3244301)) (node (node (lf 792713258540826760) (lf 134154580066420) (lf 792713258540826760) (lf 792713258540826760)) (lf 101716973740181) (lf 794713) (lf 3490127)) (node (node (lf 1261056275853246472) (lf 12349194254) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 1423169371576303644) (lf 7852564517) (lf 116559171977244))) (node (node (node (lf 11208302727) (lf 14227767324) (lf 11208302727) (lf 11208302727)) (node (lf 15637717129) (lf 1704120) (lf 15637717129) (lf 15637717129)) (lf 7181262859) (lf 7852679253)) (node (node (lf 112711552835717) (lf 950349690858405902) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 8707718984583891894322) (lf 4228210727) (lf 4228210727)) (lf 114912656949392) (lf 3391773)) (node (node (lf 1220629) (lf 104462731952136) (lf 1220629) (lf 1220629)) (lf 11437512784544503578662) (lf 614427) (lf 3473761)) (node (node (lf 3959644179) (lf 93468420816916) (lf 3959644179) (lf 3959644179)) (lf 614467) (lf 7449927719) (lf 13087719478))) (node (node (node (lf 9731907719) (lf 112161729380396) (lf 9731907719) (lf 9731907719)) (node (lf 837764100167843978) (lf 130857722298476) (lf 837764100167843978) (lf 837764100167843978)) (lf 12249124504285601103884) (lf 2023607)) (node (node (lf 5301723143) (lf 14161330214) (lf 5301723143) (lf 5301723143)) (node (lf 3288702993) (lf 1071986467645800556) (lf 3288702993) (lf 3288702993)) (lf 134704470204565) (lf 3359023)) (node (node (lf 117110136316053) (lf 129751768203276) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 6241755165) (lf 3482023)) (node (node (lf 105014032031887) (lf 9002812830075578630164) (lf 105014032031887) (lf 105014032031887)) (lf 125908377247941) (lf 15638241481) (lf 14228414548)))) (node (node (node (node (lf 1335443) (lf 116557896908816) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 130853024677926) (lf 12148121765) (lf 12148121765)) (lf 57729259970569) (lf 15906676941)) (node (node (lf 11476770955) (lf 116560715481146) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 8707664936990316838954) (lf 7315234853) (lf 7315234853)) (lf 8707854107422429315212) (lf 3227907)) (node (node (lf 1225005488064806924) (lf 116010826121254) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 8929061900174174208146) (lf 1728711) (lf 3408201)) (node (node (lf 12282159251) (lf 8781505939988143390732) (lf 12282159251) (lf 12282159251)) (lf 105015911276699) (lf 1990891) (lf 10200834072))) (node (node (node (lf 10000375941) (lf 837764092583575580) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 129754184122416) (lf 11208532105) (lf 11208532105)) (lf 128107668971721) (lf 7315726385)) (node (node (lf 42333143932933) (lf 950340894631034892) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 8781505959779352690736) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1071971074416656582) (lf 3440913)) (node (node (lf 936845489248256136) (lf 129756533751916) (lf 936845489248256136) (lf 936845489248256136)) (lf 134702322573461) (lf 729113) (lf 3424597)) (node (node (lf 828746454143238280) (lf 127552879132686) (lf 828746454143238280) (lf 828746454143238280)) (lf 173726327210012) (lf 15638241477) (lf 11543085091))) (node (node (node (lf 13355835527) (lf 98966650126366) (lf 13355835527) (lf 13355835527)) (node (lf 15637880969) (lf 16376070260) (lf 15637880969) (lf 15637880969)) (lf 13758980235) (lf 16443662549)) (node (node (lf 918828891648401546) (lf 950367283044712462) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228177935) (lf 129756332228716) (lf 4228177935) (lf 4228177935)) (lf 1728707) (lf 3408159)) (node (node (lf 15944596496389) (lf 8560090965708674318344) (lf 15944596496389) (lf 15944596496389)) (lf 105015777091763) (lf 1810635) (lf 3162467)) (node (node (lf 12550627475) (lf 104463537258516) (lf 12550627475) (lf 12550627475)) (lf 1613893) (lf 15638257831) (lf 12482797626))) (node (node (node (lf 13490004103) (lf 100067638165556) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 7231916400593078714404) (lf 1417261) (lf 1417261)) (lf 130305886871749) (lf 206716105818200)) (node (node (lf 87420906365063) (lf 14161428530) (lf 87420906365063) (lf 87420906365063)) (lf 32439284441139) (lf 9002984002601856041108) (lf 3309875)) (node (node (lf 954862087250813074) (lf 6493992581253686394892) (lf 954862087250813074) (lf 954862087250813074)) (lf 9076653869361651826838) (lf 794719) (lf 3252619)) (node (node (lf 104464276209806) (lf 1071971070456479764) (lf 104464276209806) (lf 104464276209806)) (lf 7822338331541218279556) (lf 7315742763) (lf 1335392))))))
set_option maxRecDepth 524288 in
private def p25653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20425ebc641094e183c5eb4c73884231c6287868298df0f4460e4be3881e13345f14c6d8cde1a0a600c543180131ae057847498d3034c01144eb89b213aa633c1610aea2ece32d8bb298cb15d40b18bb298c710242124c61987e1af2614c5771851317e32387850f0e1dca62ec20d0695316e345849a98b301140be4c578afa15ec43b83e110f531562b086908d4700143a786a289f30f3427c4bf18ae207342c18bf09803199c6004c53874a07845acc21116b131462dd85a8989f06240d844fd89ba15ec27e4c4d82c206c2625c1e108be15a2624c4d902ae13b2623c87701be311605d8972988719ac337852b033621c2582c5831609310629381c0987730ec3c446c58e221b1261fc7950e5d2d8e01b80d8836f08445b141ad836e141c0d645878ae215fc2288b130d7a1b043ca87770e5e1d5c25485030b0d30f626c853102d6196c2ba84ec97bb13745ee4ba189ba2e8261dc6450eeb1ddc3ba44f986121b621f9c3f309f12dbe26e857b0cce2dba5d3c3cf174d30e63808750981714cc6054c0189ba15ec60046fb8e221bea61bc57d0d211b661c28ba886f314fc1bc46cf8aee02ec36786d903d130d660c867e986705e40b880229863068c617c1dd040530b62f98424985715ec3484c29817607a2613c45b0ad130962b3849e975b14dc583865b17590de60d88b9d0cfd0dde1bb852906f12fe65fc867a9847066c2a181c2984315841d34c1f896a043a5dec3cd1779307633b86989837023c59c4c19966a1e0a60bc65b0cfd30560d1856118270f440fe47018f2a1c023a2c7950e8a1452608c6710cea16a21dec709077913f62a184fc981f17cc52c47358eee1cd2606c0690369301e0e68583180d302e0b181b0981307342c18537180f15c42c487510f2a1b74582c3c916090bfe33782fe980b14dc2b8858898070f3c5874c0182ee13f25ffc53b17fb17cc3414bfb95fe008a5fcc50f08492fde0ec802297eb14d42c34bf38ae216125f8c58503121d740f786e78e221b9a382c7870e092fbe2b885390b0a2fb60d88beb8eaa2fa63c386ce978315fc0ea85870ea21e540c483c717812f0e5e186dc97cf12d431b465389c2194a5f2c3cf0d312f8e08184c097c313742bc84fc97bf137427e4bdd87de13e25edc4cb08b612625ecca4114420b6c50c4bd7889e127a5eac0af026d2f4e26e84f88eb31d6c3ac4bd1829a0c625e7c1c903612f360d084130a552f2e2c180eb03e52f260ea8bc78b060f1c0f74bc586120e9a5e1c7950ea12f0636e81ee977f076c07d81fa976714cc26c8bb2977b0c241bd4bbb822e07a25dcc1dd161e0e9c0ce81a306392ede1e581a3161d1cf6207844a8e3f1cf43c9871e976b136429684ed166e2c1a5d9c4ed03622ec639e87930d992ebe0cd81c28dcb1d6c37246d78f261b5a5d6c67f17571d643ad878a9753066c33b837a974f065c5874ba583c211942b44ba383b607f210dc03504352e862bc83ef09f517a604f8b588bcf17a42f3852a973f167c2d18153063d2e763c586d38eb61b4a5cdc12701b12dd62ef8b7481c702a42b440df81be00240714b71876e1bae5b886ea9733181413c4b958b7e2e525cbc213172d1db602d852a8e1b1db43864b97829a0cfc5ae4b95885617e25c9c0a504f51c6e3a7871a97231c2c1dc4b8f8de61ba2241c483092a15a25c6c41108952e2e0a68b89807e05ea5c3c5ff0c2d2e16209802297070f5427383ea9703084c2cc859f0472004c1904b7f8426004400c82390b360c825bec2050b6e0cc410c40c3812e04640614b7b8a8214aa5bcc04709ee060a59fc047167d2dde0f081df00452dd602e82388d6b1e4435a4b738f2a1e0234dc69b00091a7634e800496e31dfc385440587b2124c2024b6f8a8213f2248c49108fe15a237ec78f0df91b560da86a98d521b525b6c3d908091df6031852a8e330f541f6865d0e321dae3b6877c8d4b1a943b546f38f1e1bca5b5c3db00be12f42f1841a96d3180c2b44b67834a0dfa5b2c01904e60c7a5b1c60504f52d861ec80490b9a100237ac3d90092173420144a18f1e1bd224dc4a10abe126a35dc74f0d752d7e35b87178efe1c5a5aec64f063d1d963b28b5b8efe1baa018c5b3006208725acc60904f52d5e35e8b558f2a1b725a9c5d9162d2d462ec85f8822316fc2fc410f821e00440884b4f8c9e0cf43344b4d86720d7c1c54b4b815615a25a4c0a50c0a09f25a3c7890e471ddc391443988b61302215c439085614aa5a2c6090c6d2d0e58c82031683076c011444d8822104c11c4447889a14642234b3f87b213dc2e48404967b181c2b44b3b8a8a071259cc545038d2cde3a98b358f261cf2056c1db01592cce2ba84eb166307a439fc73f0db31e1c36c4b2f8ae207a42c38b2d8dae1e4c3a94b2b88a211c2594c463098d2c9e4b3824d12d51cde106820f04cd1a9e3538736964b0e240bb81c49647103c22d84c909812c8620784c4963f182413e4b1d8b36167c58dc6370d31072636e87950d9506fe0e4851d037d2c660ce81d904052c5e2de85f8962b186430f85a8962702ec08f4b118c3618842d44b0f83ba07f217fc2ff06b12c360498448961714fc33f4b09811a0702583c57f0a5a15b42c44b05832207ba581c57f0a721632580c56f0afe161629c858495ff0274050856895fb053418e4afb840a086a57cc03f01b5) (q (ReplayFast.packedGroup 6 0x134c2078cd9089221c42f68c6c8f2b15f43ca8449088a33d426488789a132fcc3a88b550a7206240e681ed022e1d6a683c3df08e130d661a84ec978321d40348bc09a0b15045d08bdd02ae19546794d03808610025d8cbb109d90016386800499bf068c33b83d106f5108e29e86550a020f7c66f84229a0308d433c85ea99ff03ac0f64cfd802605ea67dc7350dc533e632a8c4899ef14e40b38bec99b333641e88677096a1a6267ac12d102217b431882f50c8933ce0d885130cfd33c62bb86d70e3a07a42ab847099df17dc5b64ced987a196c61a4ceb962a33a622e8496861b19cc186865299cf0fd422246c789b2112c223840707be1b1c59a84e899cb33445ce8c6c99c700640bd4cc1833e3302670c0a516b1337e28881b4978317cc213842507be144428781af0cf6055c5e04cdd8a7217cc21384250a22143c0d784e70cf5336e307864299b3068c1e8820296e719545b94cd7967a12ec2334cd5881e13024e8c0ef13a11e56203851f081e15a443c844f0f29334e22f849899a3062c0da4ccf881212a2666c03d07fd2fe62f98bf899970bd40904cc788ba15a23bfc1a50efd316e5ee83ef18b532ce0c481cd03d9328e5aa87510b1132865838b3709d12fde2b88589039a1d445aa81ec97db15b432d8cb097330394255471f89d62cd43a985888d4f15cc1f0871f09d506ae3538778825b209c43e8b030ea230fc09681870a22062c0c4887110ba0f4433b820101ca040c43c8cc70d3104b6096882710fa2c0c29c8bec825b328441387c10f8a06ac0338077010604b45fb887d0a722e620d5c827108205844378ca30356062c6598954994721f44138ca3108133260ce802297ef061c0c4885d177e2fdc0fd4cc78c5212b2662c6310eed330e2f98a6a99830c2c0aa4cbf8b92100265ec0af01ca04e260ccc1909d132ee22d84be994b18c42564ca19942295c4ac825f012232945354cb988a212a265ac557095132864138cb510f6019c43e8ca1108132de07281ec996b21f4413884102c615b4413853914ae16243a98755166a2fa427681b10cb6062c4378cb3870621c2658c589166e13b2657c19d02a932b62f2823899572cf431b4ca98732156a653c15702c22f7c333886e99472fcc3aa8be90a7e302c0d88ca310f532962f988748d471a8c3934ca197e61d545f487290ea61c743a88c3f0ae214fc65181b10a22144c33f86830caa17b42f98ca110ea0f7c2a08bdd192621dc43c845108de18e42534ca38af614fc0ab816117ae21bc43a86670a822f7a650c5ed0be6111c43a4bb1976206ba638cc7108492d9e1198b66980b027c0704b33966619ea5f7c5f3084d2f5e3948b1d165e0f7c5e0c6550a012e665cc81b4976b01242e6822a97332fa45924b6597560c12599c50f08412cbe2f98684964b1d541824b1d8e421ca42f98c728f2b18c4253479388a2129a3c8c047080111ee23d85688d3b1a74356478f807200f427d4787834a1e1602c852a8eff067c01147778b022f5a3b0c57f17dd1c662da87188ebf1364599475b8afe2cba3a7c65116391d3629c8bc08e9715b45da421b8b72086a3a4c57f18091d1e1088b988b1b006c5b24031840a00c2183c543164907c62c181f0860b15fc2c6420b84160c1a138c20b06090826104827087d30f541f443eb87aa0faa1f6c3d507d908661028218843b081410e44a98b0212a2276c4d909d913a626c84e88b1715fc2c541f58b0607d20f6c58303d907ce2c181f2895b160425644a78b02129a255c5810955085e10282168a2b1d6c28a46c38eb61b0a392c75b0e491a7e3bf869e8d5f1dfc357469d8f221a7238ac7910e291cb63bb872c8d831ddc36041478f0e051a394c7870f091b263c986c88e3b1e4c394455b8f2a156a350c7950d411bde3ca86f68e1f1c3c38e46b18e9e1ac22c7c78f0b1d11663c784588d371e3c34d458f8ebe163a393c7610b1d156e3a5855a8d931d342ad45158e921452363c7470a2911663938458828f1b240a346a18d8e051a002c6a100091a7e34f800484631754103c20704612fd62bf8bf4993f06440f7c58303dd327619c864f02a20d8418e4bdd8a8215e45ee4b0b8cde2c2a1f9c57b07e531de2a28c7697a3084c5e84b75841e2dd25c9c211172517a610885e8969308445a44b4f8b962d3a5aec21316b91136107844c993717945a24b1f84222c7a115c20d04550ff61ec83fc88070f64201415589c6055211cc20f047109de10882768a03137428044fb89ba13ea27fc4dd09fd119e1ee846687ff0f641ff440187b2100220dc3db083509f6108827c84f3084413c427b842209ea18fc213063d0c861098320863b084c18e431984260c6218dc21306352bf61098afc98630f2c6184c998ce2194a64bc19503813256208852a9927103c266844a9923114423745858a7215fc0da8beb0b091b5629c86d5160d323e22d849c8dab1b543ae4c8d977e008a645c4cf088932260c5835c87e7137433183f29767059c5d94c87881e14aa496c4e712591c7e38f842097e715fc5f9468198321a02642c0fb01fe008a36ec7810f2a1b7458245898afe1622641c85d190307345824c7f8cde19fa63ec309069131ee1c28177184531e62c1818903dd2dce0ab8bde8e5f2dcc39747218f0e1c82388cbeb03591b6e38886da98ef065c04781c098eb2eac3414c47988e) (ReplayFast.packedGroup 6 0x35ee0758d7985ea047a664c1a119912f3e0b18533039a2f3a6bbc2210045145628a86829aeb14fc0348cd09adb06446b645d38ba61a8a6b9c4670ad135c637287069adf0c944e94d6d878a0bfa5e7c191179e327a53cc2b916920b0a4c3ca7905260a2414e898694f335b44bf828d14f135b6141829712f935ae2cd86689ad3172c11548398a6e20e26b3c189179e31e26aac04716d920e6298853f107110be21f842f0a5517762ee85db0a5534f62b684ec8dd708641dfc6eb077d29466aa8a50836734f40d94d55865235526b2c5c7056e08aa6b1c18b05fd355e0c581b094a3355c5284d618cb615cc61a4d5f87c213aa6aec5f318d9356e33f8bab0b11356629f872917d21a0c28981b09aaf0c9450a4d558662281a4dac2af036d258613a85a886f3062c1bc495192c2254408e89b49aa715c40e6829703d12f2e049838703362ce259bc1911795061659b8c3c82ff0614005817e9aa302ec3ad4d4f82c61d825ddcd0509592ec62ef82388db706240e6853302c615d45d884ed0e761d0c5aa86db177607b26a6c1610ec1352e02080d89a9302940114d47839a2c145aa875117e5351632786689a87059c0d84d41813e09ea69fc3dd0ad134f603384469a7703e40f64d398c6212aa69bc2f501d6048269ac45b093d34ce294820297970f245e54d318c1602ac13d4d2f83aa34b61e381f085d309b431482e89a5707745e24c5986122f141a6834b02963162694c0410455349e2fa85f70b5134962e18d238c0216a2393c7270e360fa2439c0ed10e612aa690c1d5078e31e268fc21d1a331c3c3784d178c6a18cc2d44d138b8a100267ac1db020a07ea677c1cd03dd310e20d852a965b1114677844a8d031a042744b258e521a0a43ec389038d145628a878a90ef33d40f6487588be127a437c6e70f19210659685889023026c06c412d8a4a112a035c87d00d62c9442085710a6e16243aa87291022195427b812d165e21d2096c86f025a150c26e809318862ce2437c12d070e344c33f4811825a01ac420887d0ae214dc2c487550af6150c5e983df1a2e01ac0968c0110de2c940ba854307e608ac408887194be0cc45044811825a01ac420809310fa15ec2b885370b121d4c2a18bd31a3221dc1ef87550e521c741c388710cde1a0c2f6881110f3183c348481188ee11bc05d84511022324c43c4d1d899a346e20784be9a3304b403585430af62f4c1ef884110fa15c429b85890eaa2f7468bcb1d10e9342e0cd81c6964b04b4035857b0a8621f427d8bdf07be195429b8d0b10ea17cc5998b249a2b01ec0cc81c09a1721f403585370af604b42a18bdf0caa2e8443b856f0b121d5439480930cfe19bc438838703362cea653c55508e92cce39487211665320e228855a98af146c29481c0838714a40e14bdb8ace127243dc5c90805217620487928f8b15b429683e10e3d1f0e08080228f83100c2e2849c8d6b017411c4427879a1a62078c6ab01e21a6a035c87d10f614b42b68c8310ea17cc0358811084e055c5fa8753166a13ac62b84ed0caa1d5c3ba8ca6884f21f443d8c8310ea1f0c2b68bf50eaa1c8439485f30a5a04b40df8067084e1094287867b0caa139c32d886f13c6095c1a8406b90fa21ec64188750f8615b45fa87570eea1d4c59a85f30a5a04b43e087c517b6055c5f684eb09da21044378c570caa05b40b9808d00d621740cb8bbf038e008c28c80ff03f608042b386910d2e183c26386410c6221e2035c52d0ada2fd43a98b3509d60f8443b8c5707be045436b81cd03d201ac35a4bdb90fa21ec64188750f861efc09647c38ada2fd43aa87290a5a34542b68bf50eaa1ca4296812d070a342c59747bf811a06fa35ac879015e2f6a1f1c4ad02361912079c3150ca5031628c8527038901ae2f981cd0a5a15b42c487550e421d4461f812d03521f0c3df84090842109465283e3009a03cc03586ab0d5a1a6c35a815d018a1d6a68acbfd1a2719bc4384d1188b6131a652c4091949343e2e68b6c9a1b19bc5d64d0b8cb621ba684c529038d341639a875699ff065c0e34cf58a2212a2641c12d0a8a21f443d856d0a5a210404985890ea21d4c5aa8b35187a21bc1c481c70336065c641887099bb133c222813b07e203340114c438a4e310c66e4cf1878a075464f4cdd889217b433d4ca78d22183c5e0c2f50c8d21ce2ab81ec904f103c269479587be19545e9412d8f2a21ec413887d0a7204b4408884117e61d54394872117d215ec5e0887d0f2a21ec2bd8827108204b44088bf30ea614e43e08541194e337443b80bb19b21d6c1ef81cd03a62f4c42e88730cbe199c1e78bb899bb21f4413884117e61d545f487290f2a21ec29c8d0499b302ec67847959082209c0b1887d0ae214e4096881117e61d4c3aa8757166a1ca43908be90eea13b4275865507be1e542b081cb0ace1d6c05780bb10ee1a4424c860f19b204b440884c910f218c417a86428f2b209c420812d102221f45f9875517d21c84394879519b321d40348cdc8f2b209c420812d102221f45f9875517d2311c438875116aa1e5428e8c1310ba06240e68cfe988f062c6054795904e210443e8bf30eaa2fa40b185390f2a06bc6688187031221c4609885c8f2b21f441385391082058c2b8812d10222fcc3a98b3509d60f7c3ab87750eaa1ca43a88c3f00ce342442e8795188e))) (q (ReplayFast.packedGroup 6 0x3aae302827c9d2f147428d837d1cde3a5a573c41300fe1122571cab515c618f45734e8784c63a1c135436f86de0db429545c38b8617142804ea98826112a753c5c704553a96080813e81bb027c06e4ea384e60ea2750cb55166d3a7e33787290e0a2c2c1ac865505fa0d3274ec417098d3a6e2088b7a9d33103c5bd4e978466008a0d9c3df09ce06ca74ac5370ade196c65042f181d60bc408f4e938b2208e2748c5370b121d543948be919e5209e2248827088d3a3e2e28d549d1b103c71c4ca187c23282745c4c3098e103c26b4e8996960ea2743c0570471281e2c98a069d0b08341a44e838cb613b2735c78f0381396e32d8e6a994f18c46ce81ab0c852ece72d85131765317e62f86828a9b15346534bb38ae62eca740c92b1287250c31e89469cff0e0c10f82609cfb0f6c26f852a9cf718543214e798ade2fd273bc4dd0af62bfa73ac0cb01a2008a64bc54302de325a60cc531183139ce28b8523038105560ca81548387146c0e14e7183320192737c213041e0df2620c519188139b62098064982f151404981c08f7314c460b47b791ba14aa039c4d90ae61b22038c7b70f72008a000c071000201ca70fc19b1c3d19f633e85050d0939ae2b985310be60f8460ccc190d0939a60cd808d1ccf0e1c0e34d8f87be363a732c3890f7d398e1a883490c9e0c82730c19900fa070272fc0931cbb0e240df4cd5899a335272dc53f02ce358272cc5731abd31360c58c4c97fb14d45fe4ce58a7e339266bc55f19ad2fb629b8bec8d4f14bc3534b2f8a6a2cba569c60515a506760ce81fa99a30f345e246a18a7e31b226dc53f19a1051e26d814688b3136c35043d787ae116271bc5c91c6d381e2318e069bdf027c6f74d2b814a09da609c1a31825086e1e58d2a840b081410d4e578a5a1c7e2b6871e87e715041f94e55862232626d1c4c50986105c6d14e5397ea1d5c3ba864686ef0c24112837696f713745bd44a78812129a728c56919af029c66b4bbd8cee2ef2727c1dd1c0939360ee81fa9c8701a46654de3899e390a57ac0931bc52bce5798ac70c762bd2725c0e500ce04da724c56f1bb9378e1ec83db0a8a112256bcde315ad391e10a829f13150e861d085689c8b137c1ed8e418cee3902721c3d907b6023c2a284449c83066c2954e3f83460dfa569c2a90c4d2a3e5698325151d38f63f683e10ff50dde1bb823316ee0e9a71dc21f069538e607e8463098138de27b84029c6b14c42764e33832207b25e1c58b178607c2718c53f0cde062c63687810e020d6a202c0430b8a1012717c21304220eaa4dac09f136938b630685a89c5700340704e29848a0dfa325c09f04ed082e325820a8d631ac4377427190d60f84432414382861bf41384cc182da3302713c0a50571389619a83a69953013403644d1883a13421cbc3971951081e02782069c4704540874e21822a036a70fc385038d187630e85a88217026c0854e1d814a2c7a70dc1cd0ae207a270cc5370609385e016821686af029402e811286ab0d5c28983549c2b0d2c27b83489c27009c57d406380c601742604e118c0a0aa45c94be78c0217945f34e0f805a2bea706cb61080200f41354e0b886e2d82704c64f0639381e08280ac9c0b15f42b4443d887a16fc01e84029c0713b439f8c289c03052c05180229bff14d41824dfd905e2f744184dfb80ba2e826fcc5030a2216245e181ee8103150c0408175038137de13c827d013e0b0a6fac03d0b7e10f42004df395be2ac431f8adc9be318142e382ad0c4d29de53b8a410c7e29d26f7c2ab008203826dcc5371b720c126f6c7750ead36e66dc87569bd715ec2be8b6c9bd310742fc4de78b960d0c3344de58016036a6f1c28d0512260256bc989053a29ea53ec351029a0c824c5c98b051a0a7453e498b93160a244c14a9f95ae0e4454f4de1801200640be4ddf800e004c0be4ddd8a6e356a6edc015002e30426ecc38f072a2a926ebc6c50eb9375605d81229ba725a414489669ba3182413c4dcf807e060a35ac5e50d693736255854b0b11372e2b785889b93041c08280229b8f010c04d80da9b8b027c06d4dc38a7201a41828beb19a13706107820d04c936fe02285009b1f17b46c74dbd808a012427d4c7598ea16226ddc5930c6d2e8611c86750bca1a625b9c72917d22dca5b2c53716ca2ff21bcc54117ba2e8432a815706f136e63ba86429b6f14dc6dacb550ea20c126d9c1e104f515462a884a6836314fc0d84b738a7e2dcc5854db18e522ffa397c72f17fd2dce5b981b086f319bc1bc4dad97a636b45ef4daf97be2f4c0a68dad808e05ea6d5c40f096a112a6d4c5e70471369e26a8d9f09a5369658c8da504062d0c2b384170981369629381a10982368e23180229b43159c1014d9f8a822e826cec4511a71180e30184669b3716642fc4d99807e010c27d4d5d8a7e3572642cd87190a365e6c3820103fe06845a04d95810601dc0114d65808235926c9c09b021936460ee81fe9b1f147429384489b1b2c2c5d58bf29b1706246a74d89882e35be08084c0940f167c33449db93b60c9c6b749db93b60cbc5034d8783b206740fe4cb18ada32c26b6cd1907d132be0ec8cae8dcb0f140c88d6d03aa1c1c37281f49b0b06246a64bcf87922f3a6c1c4b509a536060c587609aff00dc06d4d7d88a212aa676c53119d935c66b68d7119e1) (q (ReplayFast.packedGroup 6 0x2c0408a86d51f5e03c27a4c0af1e9103c60c48d4d0f961f1c0e68bf30ea22d540f6875517d214fc3b081b502be056402680f100d93ebe0e6818917e61d445aa81ed0ea61b5c7d78bf08dab06246a6888317e2062433386d51abe0f244474b018a7e07345808fb3116a058c7cc4fb3831207345f98bf10ea21d4c5aa86d703da03947d180911b663ec670d80af026e0be403583b30182226a6d9c1631dcd2c066d9853f039a2c046d98189039a2fcc5f887510ea62d5436b81ed1f463b947d7c09101ca15ec3338b6f02ae386c05781370d220bbc30782e51b713eb60b187c49f5715ec29f8bf30daa2f5c3aa4f9b88d601ca6d9c1891a9a2f261d888a0960322a44458f9b16dd1b560ab87608d5f06240e68c7917e21b8445a8be91815014642c86af10461ec43d68bc910ae15b467b8b07108e1d443aa872917d201442f986a1109219dc1c1874d160221320b2c19f0da901465aa84d90a7e062408a858310a2133c0488d2112b2313c0b2805099d7024417c8db2979314fc0c487b10f5a316442885f3060a1d443aa8b55187e1ca45e486a11092109c3148ceb0996215420480f9095933ae42885f30afa29ac2ec85f9162e0fdc798850097932f244264c598afa133c0488bdd07de197c22385f519d6349a5d9cbdf0a0215045b046af90a6208c42c8fab1f5a1abc42b4b01977a314c0cf83cd0dab0be462c837716ce1a2c73a82c28d5f2c043aa87291766211c7d7885109b20e345f48751187e14fc0c481150b061b54627816500a213341ddced510a901464238a5707060eec424870b0cde1abc3a2805100d93ebe2b7853f0be61f1465086a102ae19546af88489f5b2c043aa8be90ea230fc29f81890f621eb42bd8c4f02ae2f5c428854107e62f7c5b9865f10923b542138d1710a93eae429856f0e9a21327d4c4cb1f4f22cc7d2c2f31ead3e8e1e388989f43116c6c44f3f8ade185479f4f9f94d607b452b8f6184b63d827cec5c516d93e6e0ab8f999d96359a7cbc5431a2a13ec1fc80229f2b195463f4f93829a3e4602281829f1f16cc10c47c38f8613027c6cf371da53e2e3078c369c6f011c71b4f89846601927c3cb111cea0afa7c2c53b0af62f5a7c1c66f17fd314e33b8c5290df33c4337886e8dfb2e745ff43bd8dfa0ef2437c86f17fd3e063148ed69eff13ec65f8bde9efb10246ff8f7b8ea230fc3c94f358afa03543128f349ef3008c5bb8aff0ad2029c09c4f77826e050426681129eeb055c3ad4f739d12008a3c7c54502ea1e3a722c19b0cee0f347b8869909ba15ec2a18e450a562ddc2f1841b096e15a27b8c213041e0e027b7c5431cd112a609b80e509513db60c3838918353dae1c186b49ed307340b08d6681e7197c0794f6785f204fa7b2c69714c13d8e1198e6c9e47084c10883a49b67133c7914c2b8cce30aa184c30919a20f346d983a49ec3039409f4b47968e2ffa7afc0671ebb055c0df4f5b881210841ef8cc49833310460c84449eb3325c0114f57881203e47974f55807e05f2373c7390dce07b2629c3cd19a20c2462986989ea7087c17c82c29ea314fc33785149e9f367c1a28bdc8873132c21c4f4d81f235f2683c4511a0d362e4178d8b114d3d2e3378b649e9304dc0608f4785f201aa7a2cb0510553d0e582888e9e8319bc6ee42eb8c620baa3b6c05f0ed93cfe1798e529e7b014c0114f3b817625b23e0c7c109313ce60438173037d3cde2658e389ddf3bbc0f84f3588b6132c24e4f338b5e0872798c1571ab130661ef8c18975f0e145d74f2f8c6206aa796c5b904393cae02e8108977b0e0c5de4f299b32036a3c7c3f50f1e36646de804a9e4f0c2466883a504222dda792c51f0ad13c8e06a81409e4310243bb4f1f8a9e1622787c4d90cde064478741ab8c8a06ac2564f1d896214aa78dc18903d93c6623684209e2f17cc29d87290d0a143c5ff4f15816a1a8a771c53b1dc53c4e1f08f0a9e231b143a14f0f88121452786c3891d7d3c2e298857309d13c260cc8eb69e0f3bd42b44c958cf2325206ec2ab01b9109e33b84269e0b066c1c381c49e07019c0df4b2d881e13345964f018336024c1c38b3a9dff2e142244efd870e1efa77dc6650cc216a2340c5310d013be62e286909def055c1a84c6b85760ae43078c6a9deb3a241d48ef38c16119a1b0c3610a552e161ed8b849abf0c241c1834c8d4f15cc2f98d5f0d4e2cd4287878317fd1e562f988828d0b1ca439086850f2a108205ec0bd1de3185423a4eef96ae047a776c0e5023d3bae58f82c09d6b1fec3fb88951d6a008a774c53f00d217cc0da8b9d0cf93b9e1e3889e9dcb0f1c4404ee38be6317a770c5bb0bf13ad61c1821f05f23ad276fc45100e53b4e76980229dbb198c5ef4edb8cc618843484ed9899a2c8276bc5f30c893b5607c8d9c9da71dfc11980770202105c0324ed181f207d467d8d9c9d9f02442254ecd88a230fc2ad85090f253b2e1e388a095230cbc5484ec98ac6131a763c239082a179426345978b2e16742fc4b7584c22dd41354ec58136014c0844d0f8092343a761c6150c8d3b060228ea69d7f087c1a84a7d94fa0d2a75ec09b02113aee0a6831e9d7302ac13e4eb788262dea75ac0770466098223bc20d04220ae2239c4730a9611da556c32715593ace28d851d06f93ac613582610bbe2c5a757c14d066e0c72756c14d074d) (ReplayFast.packedGroup 6 0x16243a88b55160a14dc2c4875116aa014404785451c3e30041c48f3918362cb40c38d3b11251b5676888b28d9b0ecc0354573832a05b40e043098a2619bc35681ee82bf01b40e68051180222a44538b070ea22d540af88a900a201b40e68c01114e2c1c3a88b550ea61b5c7d181f101ca05960468e6502ae3ec20afc4f91e8501b6028858300da1364298885310b221442b9808f0a8a372c70f87510ea61d544248b350e5206443378745080e05942a2808f0a62057a0b2c051011e151470f8c6d1091057e2f684491cca0f7c0ab84ea81e31954724406d9802215a028c0f102ca057c414806d00a2073441b85370ae216243a887530eaa1d5c5aa8b350e521dd461e8835061217cc34185130cde07bc0f6882b105a109c365c6290d950c263d087a518b220ba0b2c05101e2057c1d8882882bf0144078815f106a15d429881cd106e16243a88b55061220b47a287a10f4a0592184c05101e2057c41a85310aea20dc2c487550e5201b42be86cd105e17cc18485130cf619541d986910da3189403546cd81e201b4028815f106a14c42ba88370b121d445aa81cd078e07c40728b2301f220ca184c5310aea20dc2c4875116aa07345e3415f81e201b402884690cce37f42f9853b0f3e1e8c3d087a50afa20dc2b885890eae1dd418483c10d22183c30c861f02be1902184c53b0ae216243aa87210e521d4c36b875116aa13940e681ef03e237e4289818f031a1094210867b07be00a42da850107da055c3898e1b012e1a6a0dac16309d903c60c4805101e206d436683091a9e222a184c18918cd06d60788051036a0c2436a88b4861301b4028830901e206d4336806b0ae22fcc3a987550dae1ca42f986a1112a058c70d8d530546394a0dac30900a201b433b866d00d6314c0da86af876622820dacbf317e21d5c1e087750d3218a42f9864105321912078c30900a2062407886af1f56222c44b866f03691abe0788051061214fc0c481cd0d5e109c31486dd111605842f98d671ab21b843b986d08dbb109c3148189039a2fcc5f887510eae2d543ba85f30da307b4365c2d30c891abe07880510a7e0734357888b02c23e62357c0f100a206245f88d4d1dc903c6028806d061215f40e686670cda03c462986910d5e225c33786dd17fd1abe30f86190c1e2fcc5f887550eae0f0439487750be61a8432087d70fa6057e3148c110d3103c6184815f01e22284437889681e3014407883088d5b0f1c446415f80da014418486ad1d96057a336c62501aa3d4a0afc1cd18f21b843908729064617cc1c1866709ca14fc2348a5f1ace2ffc0af850f0cda1c6421046ad8cee199c2be8bf317e21d5c1e087750d3218a42f988790c810c260c4806d00a20c2435684cf0d5e024467586d118a61b343658bf318ce222a368c0910da21b2c5f986d5979e225a368c8b51a8e2252366c8b51a9a2222365c1630aea06240e687510ea62d5436b81ed197a07a2357c05106121abc0c486cb1a9e3b2a365cee70d5d1ab66c588a8861301440c4806d0612133c6cf8bdd02ae199c62d876101aa222c229c3b500d50c260c4857d039a22a45f98bf11a9a1d444418b550cce3e8c34886250c320c247a141b58a7e058437e8c4e80db014403688370a6e20c42bb85890ea62cd43a88b550f421e940e681b5106a30f441484531e8a059633b83cd177a314c1c1816488a701b402888370a6e20c42bb85890ea62cd40da8835187a20a43a88c3f16aa07344168cf110560e0c229882f1cb232840ab86550be63cfc75f806a88a720b41e38ed503e220cc07284cd1eca2c821bbc421078e37e20dac05100da20dc29b88310aee16243ab87750ea230fc5aa81cd036a114c4178f450af6109c31485f306ee1904331887888a707341f98f4506ef1e843d28677084e03cc68b8ed5106506d629b85770b121d54394875116aa073441681b5105e0f1c0f7851317fd06d6678882b0cee13742a083c703de07c40c380f9190e20ca05acaff01c101de0ab8b6e80db14fc0c48051039a01b403b80b5115e22d40b183e11cb21d7c39d8743015e03045aa86a900d607b40d782f91c9502d60c48d4d016a22247d68884816b14fc1bb81cd03122fcc3a88b5503da03943aa8be90ea61b5c5f883c11a9e06d403380b50792225205ac353070602d21bbc1cd03122fcc3a88b5503da03943aa8be90ea61b5c5f88db306ed01de29f818901e222bc03b888b02c2313c36886a90d961c8c3c680670be631c203bc0f108a617cc45788030a7e06240e686ad189e359c35486cb07821e3403b80830d423c9c44b46ad915e17cc333857b0d22183c0ab85011abe0f7c44b86a10f061c740f2847288a703c4229853f039a3e62229c6670af614fc0e681570a020f7c7658c79163a1b821bbc189035e019c7d840f197e61d540c4876102ae3e12036c53f03120144078806d115e22a445a809102c61b32036c53f031201440e6811517e61d445aa806d03d902d605a8e1b015e04dc17c806b18a6030444840b582ae058c3fd87f7112a0ddc63e406d97e61d545f487530e3a15c46a78761036a22b43fa87f902be0564026806d0d561ab434d8715016a114c23884750b620faa078c53f031203c445788a901221b5444581610d991b56048853f03122dbc0ab86cd989e1b2e2bb81cd0d961b345aa86d703da07a40728f4881e3)))) (q (q (ReplayFast.packedGroup 6 0x150c2be85710b123c5c3aa44a98a76160c4248855032219bc2f984090d0a14543aa854917e903f607e81388613325c2a1857d18822c245f084fb030e19541ec84a90ae21eb41848f371f2d12a629d85891f0a1d52184c53b1092215433785f30812356c2a4851482cb07bc080853b083a01b42be80511cd23bf428c854302ae05942b980af0be60c24265845b197629ac24e85d91dc10c262f985710a7616243ab87750eaa1c843a88c3f0ae602bc2be86a7030a395c44383df081233120f7c051011a01440368c01020215f40f785f30712399479c866d02da01ac7d487ff100610742548199038e14647d288b308b635ba0f7c051020214ec03681ef0ae216243a986d71cca055c36e8e1a83df07bc028806d1802040429d85830f62212442b87ad032219bc26c856d17ea1d443a28407081221541c48e651e72132c22d8e3902da1f0a0f7c051011a0144080806d03de17cc37284cb116619b418446e5870a06fc0b98c01083a15f437281410f820bbc22d8f5711651b961c281bf02da387c28b80d5019a01ac2be81eb09f2078c2b4845b1f4d07be0f78051070a06fc0ab806d020214ec2b885730b121d4c36b86dd8cda01ac1518d530d8f17cc72946a78a7615f445885f31eb515ce2b888411c3507be0288385037e05cc0b6819b0d4e387c28c806d020217cc0f743099f4a01aa0f7c7b11cde19b47c6806b1f4a2152080c05100da07bc080808f099e0c242b986dd1116225c45a865b0a6231fc3c18b35187a1b1a36ec573061201b408084cf00a2023c0f785370d8e07342b88ceb0b1201ac3a8875316aa1b5c36e81571c360ed4057887f0272064465b46dd8a8a023c60b87bf1882061c2258f6103d915ce0288bcb02010c260368101099e01446f18545011e15cc36e87ff0612399402846dd8dba07340288101011e01b426785370ae216243a8875316aa1b5c73281571c3602bc09c80e51eda07b236ec0510202023c2a2857300da133c6f187ad1cca0c260b983891836148c0cc802308be033470280a30271040608081ef114e22a418481ef114e014403688510dba22a45838753166a15b429b84ed0caa15f427c86911132189436646c78a8a160c423884910ae216432d81910cde14c42b68c350d8e055c2f68c188dab0e2479c44a98046117c06687c08613220c0c2885083df0144036830903de378c5ee865518b21ffc3e987ad0a6e19bc2b88d5a83df0c24080c8a9111e14dc603885080db07bc4578101095207bc036888b1cb622d2365c52303322fea254c1ef02020c2402885430af6216444b81cd1e2e1b843b9866f0a7617cc34187810e0206441e481f506ba0b3c1718ed686133dbc02841ef861207bc25486cb1122343445646cb895207bc18481010ade3a5444a85370b121d445aa8c8110ad12a60f7810100da14dc442887f0ade19bc2c48db10ea907be184810100da014425481ef115a214c0c2c185160d07be028806d02020c242548e9510ae073429b856f0b121d5c3ba87550e521d445aa86770be61a0c28981ef03da0f0436586988953221444487c502ae3bf2184c101061212a47a58890895314dc2b781010b1201442bd87550a863c5a1e2c66f17f90eee2b88c7486130144080857b0a86066c26e85370cee14ac20385f30776214c2b88308877714dc2b783098b121d542a18684820301b418488af1152222c42c83bb112e19bc08088b50a6205ac6b0410180a201b445788590776225c0c881cd011e222c3ff88030af6325c1f9878f0202008c2548e7711420f1437280e50272133436a410183220f2476888b3020233540cc8eb708c2376a254c57b09ba06443ff88031ef2133437e43bb97960142184c051011a14dc036805106121c4c4488c0710a50c2629b806d00a215bc389830907761c540e685890ea21d4c5aa86d70952055c70d80af018201ac17c813701ca38cc38c44a98ade14dc2c4875116aa014460b8b0509511e365ea8b2a8e2b01b438a815702cb059442b471990fe2fb444a47158a6e15bc2c487550e52014460b84a90cde211c3dc885689531d543948753166a21fc44a865b1e16363c33e43bb9106223c453866f0cb63922184c05100da1c4c2b78537192e1c541848157077607342c487510ea62d5461f86d71c3602bc060806b05f2050409b84cd01ca07b428881911126114425443bb80a2150c2b78537109219bc2c487510eaa30fc39486830bda324c1dd430980a215ec3c7854309ba15bc29b8c1717be13ec73081870caa0f6438c81cd0b121d443aa8b550e5207bc33f83c10cde0c243e98b771ee51c66724866f10911c562a1857b111e19bc724865517a62f7c0238ef908011c4e5e58e691dfa220c2a1815717da229a0b2cbed108d057e44383b1113901b6028815f02ca01b2353c51b1a11059673288af180222d429d81570d4d057e036853b02be07342b885890ea22d54582806d00a230040b2889511221f1436ec1571cc905960af806d00a20234028838509f215c429d85890ea61b5c3a88b55039a1b7444d816501ca34b236ec5710a7616243a986d700a206fc0ab8e1b015e30040b9816d0f8a03040358165043e0be47138eb482bf01b40288c011cca055c42987c510ad01b603681cd00a230040af808f0a8a387c36e88af112e06441c48f39165a1bf645983c91da11b760e685370ae2) (q (ReplayFast.packedGroup 6 0x3d2605d8d7a9e8b0f3c6c84f439b7a35a2630c77d18c13c467888dd49e7307340758f389e7f117424f4afd8c9e2bf257cc09b15f114262b7850893f700a44fd4f3985ea02ec77741f3879207ca0c0c5070b1100e601c81809a27121c6894f3783762cfc2244f318a7231320dcc1bd037214aa797c01d0042078c5ea4f2782ce21ba78fc54317a53b2e50e82d9137908c61478230970700cc5c142319e3e280c7658f26809f013c1184f2785322882792c01101b13c7e3078f06841704d417d4145828a082a5cdc09b17353c3e38786b300dd3b0e7618969051e25da785ca03051e2842783c29f051228ba782c03d1a253be6146829d14053b9e1468a2c9dcb093452d4ecb849a2892761c2a3051a28ba75cc28312d114f613f80de852314f414d8291144114f65178285147d0a1e4b58977050e25a2212c4250a792dce0c58b729d6b16e41f58d199a320812752c05d021936fe0248dbe9d4733242954ea18cee0dfa74ec63b0c7e251274ac16309d506d62ba81b49d1b15d40b181e8884715dc05d8b2a835b108c0ab81ac9d0b15ec2b44e838afa1c62735c087038939860ab8c289cb734fc2c54e5980d2048a72bc60708cd394e2b38561099e0fc406984989b8f12246e349fb8b5a27ea725c1dd079e0ea2724c57907de125a721c38901262ce271cc9871c670ae403547118e2216220d7c117035d38b62698bdd09a9389e00a801b0219380e270831e9bf7065c0fd4b5f81de3cba55fc0a702192af64b5811712a52aee55d8abf0c722af2063cb5f018d37e633b852a80b310c402c841a979f14ac59e8bce8d9706543654de38be62b1a68fc1db03f52a4601a8d1f07d127b64f6833315212e3e0118b771d4521e62be887895e3009c1038b8f15f50a862d982a11c1d2a4e5788a970b622a4a578c5b90b662bc21ddc5370775331e66385a880fb066403e8b389a6734cc34c4dcd819e035c01146e79b961b9c3a8472787aa1c9a2e1c5c30a022f7c24985411a051196232860c9513137c27085631c5927de4ee833314bd27be21a83fc8c4f09fc31349eb853e00c22ffc38f072a289a104c5ff0411262e4c5832f06620c944fb498b93160c9c1998a88931727ac19489ee92fb262c151828f12f930363268651069d07ce07c819103e514f629e8c0c9b67066407f81fa99a7023c2a2857907de367c267878f088a05bc5c280cd19a50a2e1458b869b1f10442244afd867e2bf26c5c461098d35be00980190219359e0038013030632ea5e8c31917a205440e04d618296078a42dc56d0ade15c442d4d5f8bda31d26adc4cd1d4935662b88e1b0dae1d4c2c54d538a6e2fda63ac53718e92f0e0e68bc29a8f2c4c69fcdd7023d2eae29b85f317ea2eac33d4d3d89c613740c14d3b8a8605d4735431b8c9e0c6a4c1c0a504f925fe4c1897e9a5b0f3c686c1dd1e0d10962838511084934260ee8be519c20ea2679cba11bf606841014c83897e130c20b810893070a4c14f829d132125fe4c18299054625fa4c1ca85052e260a630c5e718852c4e2b7858a8dcf16042b78c828957114407784ab18c22c4a36ec14b02f514266518b36894b142425286c88a9f1b743a8854f0dcd27ee20f83e88d6b0dac35a49ed93f60cc44f64cf18c0a2e4a66dc5710b11335e0f981f10a0e3c7a36ecc3f16aa1b720b2c6e302ca1cd428184ac8dcf162c182854b0dcd33162b38cd6997b14b469e415583be05523dfc52d0f7d14be2978e5899771514730419d83b206725c0c60b1d712dfe1b5839d16fe2e0413e4bd78a762f5a65bc5751c0532d629f8cf2966714ec5994bb99e462ee263ec45d0c19319e05785488dcf141c373454f8a9e162a373c0ed0dce12aa28ac0ed18ce162c1e087510d322d5461f86290a29319e2c58c670ea127261ee83d9093d258e4b1811d139131e627184e1063931c622d8e9c98cf30fc5aa80ed03e607c42888cb490df14dc4374c5b8b8e087c313471587121c5261ac4cd1d192fbe1f08bee81bb010406e4c198a6e313a5fdc38304d52fe6048826a97e315bc65180fc97c315146434bd589be34fa5e7c5e30c6d2f1e2f98640977b127c24d845b09a92c7603d8f04961b1384334415586260552584c2131d092c06265845b098521e6312869090ef196c63f48738a8a2c32437c56d1d05210624d84f70d211f0e0c481b08f7f15b427447b989c61384190471988b63c94263471581262cea389c5410885156661f8b550ab2155443b43f987f213ea37ec5370be60c143aa8f3117ad1b9629280648dbb03b428a46a785ee3b0a342c06917f1152622d84c9061212743148cda8a2b21cc28884ac895303ac72140fd83aa03f2184c45b0992346a0fac65b1e2507be750875082cb1b8c5aa87350ea2373207ec0eb1a5901b6028808d03de01b444580fd116a196c08085f310b230f459a87830cf903f6080805100da17cc2a18859039a39a444b81910cde2ffc3c0878916aa1c043ba83c903ea0d7417182cf0c8901b607e816503de040429d806d0be60c2426584a9039a15c42c48b650ea2144c5aa8f9e8953215c4248d0d108d0c262f98309095206145b2866f112912a629d858310ae21247878854861314ec2c1887f110e3c3c44440fd82ca0404036857d00a2160c2a18c97061205d428a87b10f5a12a4265845b1b12008c06680fc8a2b01b4080853b00a2) (ReplayFast.packedGroup 6 0x24ea37fc2d511ad051610884e109be051235cc56309ba157468786f5086a12721dec21109c2137c30285c70b5105163028c508057238c10a88fb042200ac0a28ce11c3a0bbc05782c3077a0e3413f893103ca1bfc166802b1262085447d8ce104fe38741c683230d72245237fc323121e1ae65b88216877b17947b58d2506a105160f283bd052e00ac498821511f60c8c37f80c30d6e1ae45ad870d1c2e244c487814510170e341db46ff8646237446b88d9042e0514376838d0e1a0eda1dec2cf11a905162f28b1f00223e62015c92f042a23ec10886091f4e00ac0a288ed050a338415688d2828b0a5c1a182110c120bbc26f84dd09c6147c28b81e5028a0ef410f884504f60b3c273801111be343c37a82f504a6337440543bd859e23820a2c21f19c100ae14b892f047a085447d8343066a0c8c49088e7123a07940158e1d071a0ef40a2402b83ca0a5c499838d0056248448e88d9028a030c35d86fe9267087c6e8492f926624bc10a88fb052e01ac108860909c2137c11485a90bca0b3448f4933842a23ec10886091f4e24cc7d482ad1f553ea6304821109c2137c6708dd111ba0e74167834d123e172c7d44fa789c2137c2ec85c10b51234e31f88ee850b0b3c4694215850a08547d38fad066a0b1c48ac6971229085610a826d05de02bc71c4fad858e1a5c4974931805a00ac47248ff86d632b2142c28511fd20fe49b84e712610a161ca856504da0bf41d588e3050a09b417780af03ca20fc10f82b89a4b138426f8d249f5718fc49a4fa98bca16a27d3c2cb12153e9616588fa9f47137428f85170892112c2448d0e9f2313742718f909f3f00f47ce4d238bb2348a01cc1bb00713e661c182389a47138426f85bb1a453e5e30086369f1b011c0be4f3d806e137c271809b1e793e162718f549ef7145c2b4429b852a0a6c48c42fb84fe0bea7bcc22906953dce04d8f2a9ec7147c25c85689ea3004c00c81088d631ac40374ef58d4a185a779c5d715e13b3633b83d29d8b05340be4eb58b26164422d863718393a960ee83a69d3f0bd43cd43bf877e0872286c09b025212d475244a58a1a1292684c3cf1a1128f601a8a3c8fb314b43ec4d578a7e355a74ac0351d69383e2998e949ab701e46ad428b8b660a2a650c2951c1d0fb62b78ca0865b16e41f64145865a05126e3c1291b8d3a460928ec4836b14cc0da49eb865e27aa5c1c5b51705335e0d28cd6998b158c6624e8981563bca342c53b0d09393e0c58e9e836714cc0d94e3d8abe3bd2420c57b10812fbe2988bee9bdb16047664d6d83c23a2243bc53110ed03ce33980f299af01fc7b143ed806a0fb2658c6451bda2c1a651c23900c21df25e1c57119452c6e35e86c116aa1d5c66b4afb832e02046424a77806e2042539c71b0ed2185a51ec5b91ada081250bc5b315f50fe62bc83f88fe70844004801d014a365a3f1ca6d08da299a3e7c5b31c251e9e53b87a70c7618f453947a7947e18e451e432b865629122d0c5a1143e0b2c50b45a185a20b14518454f8ae22f0a05bc575016e05a40f440178f9e005c3f9806d10061ec43cd85370a9e03b45fb86290322109c3eb459d89f204043e68c3d0ff5005e00b87bd0f4e14a42d0859d079e2c6a3d3cc030f79005e3d380170fc52f5634a81fc95eb17cc63a48078cde062c3a2434797a60d1c27d480582c23a423ecc16319611e9e3de87a70f9f005c3f047b38af62f523d3cbd50a6e0f7426f8e4f0af638f43d988070e921d4c3aa8b350e522fa461e87cf04361f643378c4717fa1a0c3d38af5100938f61e781dd0b42167471e86371a6538f63f985371b961d4461f80e51afa18a459dcbe50a52300a4d9c1cd03e1143e1188a3e8a0b15bc282850f1ef61622010c08f1675003e2a0857b07b2003c0108e3d09f526c64d889b305b6270a60dc19718352bd62f68af49e1715147204e3d93a22f4a716cdcb1a0a217253ac18b1ea12746333817a8b2f1c74595410189be0f6c2a18e40802f1fcc00b879b02021e944018d750a6e165c2a185450ff61fa458384090ea61d5459a8721084238f43d88c3d0f9a1c4e33686cc8b2f0f6c26f8e410fae19bc2cb41018e2604043eb866f1006165e7bc8c7482031c4c3f985a10b3a040420e85970c6e18c453a4101802e1e6c4e881010f7927462d0859d1e151c4e00b879b07b216841ed859d0bda17cc3f48091100611242a087fb0ada1c4c3eb86370e9a31bc3de47138316353c3d8401790061ec438987a5002e27446bac5ed0be62bd43f449d18fae19bc1dd40178fe604542d084df07b600742ce80171c821514086863713a11c4e40187b10ae204540d48f73100614dc2b885890eaa2fa4394811507b20f6c6c68d75188e1a8432a87e90ff617b4716871287c714ec2f9840907c53de62b887b09ee71f5c3d2801d002e04343a687bd1ecf0f44723c1a3040132862968ca0948f17fc523497d9c8e25f24e8c63113a1328e6518cee93a313544e84f0b8c6e31ba5eac1dd17a93c1e7838f0a9cfb068c73e4ee78af62f4a631c0911ecd2fae773897487c70f8c631494b8232252a0d8c18b03622fac2c5474f8e9e0c727b7c66f18e92ec61308bb104d53db62be8c269ec307ec2b38be2884b01a42f98bff0f121e2c39186d308490c36330830c9eb7159c24b437b8ce60c541bd4f5781d62fda7a5c1e512e5))) (q (q (ReplayFast.packedGroup 6 0x2edc6344a7580a221aa4a2c89f116a0b9c41a83b300d60ec4444857114ea068c1e88bf9103e0bd405d820101ca25125fccc6f0c520f440d1830d0ff61fdc66e88b10a0a2fe266ec103194718d4319820316223bec62a4bf996ca31d445385ed0706087c17c8bf894eb20d445a8bf30ea22d54690886a8aa3160433785f317fe10243c08a75187e15425afcf6514dd1186230860c85e30bc4075818096af02ec589875d0d8a35ea59bc545011e2cb24e4cdc5057523e60cc81c691df28ec53687f98c7e29aa3fac0bb0ef703ac5ab8d7a8e8b0f2479c47138176351a34dc567074d03060608ef088af039410043158be60c0e20482f516bd0b9e42b8095862a22b404a830308ae0b9a137c62518de0f440cb86771ee215f406a8bbf1392304c1008b1f190a159c13744578d9a0e34637862907a218942be87490ea21d5c61f877508ae207c17a8645070e17cc5d488a71e022e5c348445798de18a41e887fb0fee065c79a8c85182608044588e5301ca12b420488a684df211424f8e53025e09ba173c3150d9a0c541818095115a115c40f8895032e0b9a0c9c5530d121a8c0c9840d0e890b9e33783c305cd1526453865517550b9e17a85370c4a15f43a487570eea1d5439487530dae1d4437b81d30ae20ec434888890caa087c1c4867b175617b445387150126055c13381e9045a02bc160854904da22c407782e688af22542b885370cde16243aa872919d62ffc4534303862a1b34456831510d61d243a88b5501fa34bc40f80f91e6a22c2137c6f5057908be08e8a36812b22b418a8095106a2fcc3a88b551a4221ac1e881a30762222433b8571071a1a64389881f07660bd45d1820100d62c7c0728625043e396c0acc0af0581025618a889511de0c8c41a8bf303161d443aa87010e522fa43fa87f90786363433786a109b6355c1ac835d0be217bc0128159060608bc32e81d30ae20e342bf877b0b1e1a6c2fd826f0d12025422b827d11f2156a477c3b111110c5618a88568c3336d459b4315862a227a229c0f919490c5630c8315174e21aa18ac619115a328c27c888908a622242be83cd10f20e1c5d48313062a2d3c3348eb50b9223bc6e789309947302444a4c8d85ea02e472d461990ae227c30c8bb7106a31a629c886b03122fdc03680eb103d31460668c68981709a4712826491e312241614619915a215c41a8895113e15f43fb87fb17ea0f3c7258d8d0caa1a4443c861f0c32304468488f10a4630ba5facbf30ea22d54640886a922b023c48a4bef81d612a45abcb5719652afe74483a08d73017c28f85691ec62afa196cd190659059e35c816710452f4e6c4845b17791c4629c8710977b001c00880e09727146428d85ea96e32dc4144829314412dc6502828314052ca61ed83dd097e005a556c53f1ed129ce00d8e2a948f160476f49f1955a27c2339c019001603822d3c4dd1d090c5e2d3867300460c5c3294a3187c211ca140c231145e0a0451f4a2f846228ba140c2811421288e05481fa8a0315ec2804a1f9e862f4a4f7c15303c5279e2e58d2893cb0bbc08d896293ab179c36e8d72936319bc5d54921878e24824a3c9d705ae27524a2cd3f1605250e31c8974928327944f3863913c524fe0bb81be927324e417189b09277193434c49399462287c16c89c2895718c4255493580323792499c105165124c6504832f13b924be29b8c7e8bff291c2ff83911445248607581d51b6e07c248ec6250afa2ef248dc57910e924562a28c928d9f058c3678c0a9227195443c41818d7a1b045aa8757030207b2487cf5f17dd23665f48e4f02ae355a148c5b114e6236213dc17f1d8a0d2a13cc27b1a6209e40f08568850f0a4414346ad8d5a0f0c1e488628d5b1ab443048f184f235b413d48ef8c3e127a473c57b1db923861c48e6a91bf30cc6cf48dd879e3a9246cc5b1005e0fa246bc0a50219234e4ac89bd023628ea45eca3b12b204744b948bb849e121c37a8251089521162be849c908715e4613483f8af2323a3f1c7e312e51bfe6d6817e8ddf001c67e46bb846a0dfa35cc16b02c220d22f3c00919c5177e6d98c8c82cf059c42b443d870e2ea21dfc5bf0b7a2f4a168c57117e90a562f38ca2850b01746d4421589c6380a0a2c385038903263458350805700ac290821511f60a14064868b06a20d3c34c84e109c60e741af832081930c8c1428931052a051410b86ef0d7600ac17780af05861ae416880af0aba158c26e863b11e225040f285df1086032424f811d087a22f2168c93109ba23bc0f2893f077e10f416888bb08d2047406443bf927216e41df46b980561ae44a145df89ba11a4236893b05a316fc4f74145850a00ac48d81450c7a245a14dc4371999051614281450056235a0a2c2850056246c10a88fb028a177c168890e852b0a54142821511f60a6c13f802b123633c437f4285850a00ac41f8845128a18fc4a34845907e0a1401582ef0c763a0241fc2850056085447d851f0a420ef42f5823d0d1600ac10a88fb0a420d345bf86988d7300ac74e4285815e0a1435c802b107e234c12a8934907f0a5c057855d050a158c35c849f005620fc0f288f10c7623ba41fc21f10850a16345821511f60ef42ef82ad0c0a084427084df09ba0a5c12a8d270dea20fc4738b93050920fe26e81e5107e211246bc91b0c762462469c46d0c76) (ReplayFast.packedGroup 6 0x20c41f28d9d0a0a1b9c3c980f501ee19ec34386890ba53e2e06a849f0ace07f272ac7a507a219dc34c862903463dc4186887910623e2c1018e5518a93e2e07281031afa20ca6ebcdd118dd34266848dd69cf7311c4484dd780d6375c73d82f307662fcc3ab87750eaa2fa43948fb9111a22647c4cc471f6e355a73dcdd71ca62fcc3ab877500d631bc31482f3076639ec3218f8b1135375e03583b310590b461688dd71cb13236077857119193c962d48c1d0c12180415d4ef78caa3bda6d9cb3b1f5e392a175c2f505d536966d98da4828f075c0a34db7834a3e225e9cbd31e49340e2498d02832716040c9461d8b3218724eacd3d13a90fee2c883fa9877138c61d45a58ade36da18bc5a5062d22ee45d8d0e852311b4148445381f2114a044c54501110bae07782ea9f7710842738baa9f73357476b888d0c5231ba7dbc15716de0b9a7dac2f30c623b5a15ec0d10579051e1808146984b15846124cb1842608441d687dc8d0b18c465844ff9746008a0bcc1790a8213fa0d6c0690e521c845f481ad0d093ece3378cec9ef321fc6ab88289ad716446b54089870a066c0b98089038934666188d1899f713940b18f7883ab0754426445388a633ec6974c2d8a7630b27d8c1cd10c51dee05c877a9b37164c6cd495592aa25b408b89b6845f2554117896c9f5f33846c84e6d986a39b27d6c6310aa12e662138c310c522e62644c66f1911399e0cd8e669f570b9c42b4a7b85ba29ea1b4c1890a722fda06fc48f01bd0d9e1b383688633054418c4fa98ca62c426d9c3db07ba36ca7d3c60504f13e6622385469e4b001c79246e58a521b92088c3ef02213e1e04f82ab1a951e162ec8ef080ab01543c240d984fe03627adc5611eb53de60b3882897b715845ed4f6b832e080a063c4d518e2135a031c45b00c5026604c80c69d5b18245a28c3504f920fe5b0883f0de92afe7448abf1d593a1e664820284c7098c2f28e869ed31dfc1be4f5f8082012424f4f5989aa125a257c4af0742260a7a4c41d08013d0e08a81089e6f18246a0c2a71a81037e09a82b501bd3ca621a8b6086d30da429540c7805e031c1f44eff9d6a0ae2681c5c51a053bd617a880e9de312d45a245d18ba216cc5784ee9915e22d41f088a89dbf21341e188489dbb3b7407580f910393b7640780ef10d13ad63028b811d5b038c13e497b973e15a24b8cb810ad125964b2897109ce25ea752c06d10c509c613888669d3b203c05d88669d0b05ec36e8eac921f05346e7452f921e14ba053c0a70b4d38fe26e8e3e884b10942898ee89c93116c7244083800e08840414e81821a067273ec1491b5939d605d88128d7719e435d4e6d8efe3a62735cc551825395658885e50706338a729c6550cce1f64173427b843e09ea71ec41d09ad35de73a8b111f0e0b0c1398d7698470e1c6114e0f81023d626d1cc7702de2e126c7c0e50e25246e05785ed12363bfa684cf45180614a468445f9885e17e2650c61b1622349c6c7427b84f63afa4a5c56712952ca65948da294ef04bc6c14125824a29da60fc5751c1d2af62d78ca087f3150c1fc4951825e307a0dec1bd1e6d252e2b18e3c900f14fc403411b92a22af408d894a9c9f2e1422540ed81da3bba71fcaff1e5105160cd81449c5b3bd4378415582de0552715c5a90cc60fdc78f4e25896614aa70bcb111855380e0818ed887f305d41fc461d8af231f430e8f429bcb18c43224dc59ade2c622c3c0ef0b0d36de6828d7c89ff0fd427f4d059a0a162a6dac049088d36ce26080169b430e240468cfe97c315745f046238c460d2a6c4c6651ef135ce2ae8563093d351e2b282029a7f3d5401f801901b5020e0418bb080eb066403a81c699f3089c1a8462399f20d221fdc57d162a0fec24b458583360e1433b8e6f07a2080408180170b091876311861c9a53198472a48e182e62382355c1a307a219dc6718337070118b6316858f0d55349600b8e7d17c6151a68ccb19063933f60818da117c533ae12d824719c719dc1e88e3e99bb2f941e78529185d0eb61e781dd0759328e2918afe98d306847364a23963e38745114c4388fa12342b44c3b802606546214b658b362d925fcc76505152fd60778d3896cb167c31b4b0182062c0221cc1030871129e31884a694eb0f4410045859cd2146477e8387011a066c5df86d502da321474b802306d6152607f806485cf161445a82e70a6e372c3ae86c514ea2d9440f82f50176047c07280ef116215247a2889e8a93065c29b85710ff61fdc0e983b31aa201ac0ab83b111122fd444a866f043e0e2438a854906a12fd61e88c6f061a328a5b2c1970a6e1fec3fb8ba7113e0ecc035808d05f22d944588103040207ec09b856703b239d420b8697098d2d9617c808d032e0b9c6e58751187e1fec3fb86311b3a38b407288a703f604dc7218d6703b239d253ac5371b961d74362886b128a3d2440f494580da21aa3b0cc3b0cf912ae17a84aa8b0b20d44a288950cde062c45a82e70ae22fcc6c68d4d16ca1d842c28c7508d21d443ab86551112229c0ab80670bda1c043ba8bf9113e29d45fa83cf1c962cec6018d910a3a06846c1873d11ad2fd641a8bf5112929d645a82e7106a19bc0c58a7503ba0f3c46e82fd06b60d641168c0b05de0be403582e11cf52fe61d9806b043e0d3c17e83c306b125164a28835116a)) (q (ReplayFast.packedGroup 6 0x7ec7708c5480ef18e4565403f83f639c45a0400580ee00140b081fd0435001600281fd071601dc01f882b0cde20242b8874919da1d5441a87290af62ffc6ee882f0caa15046fe8bdd057107f603b803f176e304c0e581fd0a7205845f983b10eaa205c3948be9196a35441da865511360af643c806a857338fc79d415987de112203bc00500ee21fc4148bf30eaa2fa4394815880ef001401f8bb71102068c1e88ba304023054637867710522fcc3aa881300ee06b44418eb71d32043203bc82902fe222403b8cfb1b06278213dcda714ad09d626e8842828f37143a740fb88b21a8a01fc14701f600fc0b0821b876235346c081871806223201fc00501f6051c4158fb30cde20d410d83cf04ea040c6178b190a3a149c21c88310af600fa13ac21b03ba051c07d882b1f6620d433780050ae22bd44178ddd0a8219542bd85a71b5e2f7474483ac81f7051c0d183d10cee31bc7b8862904ea077461880e501f6040c00b827b17e61d4461f82b90b4e15ec2278e5718b22e6437e88a48573051c637862904ea077461880e5020609ec5f98753166a058443782e684f720cc3a485a50ea21d4c4188c3f166a30f441a84dd0af215a42278d3884eb31bc31486770346051c10d816117e60ec43a887530eaa30fc59a872917d235347938cb50a22227c32a84dd0af61bf444c8bdd0a82321c44d87931139086e0a381fd876220b20a3c00510522fcc3aa872917d207f45db800510522fcc3aa8be90e52051c0fec87f02b33de46c686a1188e055c32a88890f2a15042bd8bde828f00144148bf30eae1dd43e487cd03460f446378629028e221c0818b190406159c0ed8be3163e220c5e38ed70c1e0bbc1798ed300d6088415e4147800a22040028c6f0c520f440d18147110a115c2d24147800a31bc31483d1034620a45f98751187e1f243e6807718b2220c2048457095901de17387d912261b3201fc0f11b590016684827f064600fc1c680770436394c43c815905ce058c0a38d810009051e01f8d0900ee394c43c815905ce07f40a341599a520f3c0ee8e2f0f6605620fecbf30eaa2fa462341479a1200fc03b81dd1c5e0f3c72988791c9609d413988dd061e086c6798d290fae22440a382e702b3169c70b894b0cea18d45f241478fae38bc0b187c505f236544478d27181500165f98753166a1b5c3e887d5102a225444882f502c6307c614871307ce0ee40e881cf01d2001203bc03f1a121e843d280771012392c7a28d291676300c13980e500b6235c25d84b51a2e33241fd82f50e2620c203bc7a50f4200fc0ee8d090ae2086c415866f079e23747258cf3061e09cc17c8d951abe302a01fcd09007e01dc416888d17e6062c3378d8d0ea21d546c08d4f0caa1c043948be902ae0b9c35084db0bda019c07382fd06b20d6c116821f04ca357417782f91132205c1bc82df0e26226a073c21f069d01de01f8d0903a6039c5f9875517d2051c03b8d57188e36340ab82e70caa2dbc2808c2b10f2135c6818f4a80ef2fcc3aa8539102a056417386670af621e444881ad1aa201dc447415997e61d545f487530dae1f640b18655185221e473d41479a1200fc0e980e703fa0b9c3338c2b0af6137429c8159028d07f65f9875517d21d4c59a871d0dae15c43ec8c1f1d1a311c32a80af10f22244235821f05f23d4c635861b02c61f144478bf30ea230fc13e8c35112618c46a785110f25051e10f82f91dfd039e0e98d090a6e051c40480e70cce15ec6158879106205646a880bb12e6055c5b784d681cf0b9c0a388090a6e074c2b88d09007e1d243a987550e5207f46a8815d0dae02dc3ae86c5105619bc3d1879f17fa01be17a87131baa03a4073869d00dd07f6415866f106221e40c9c6551bb9051e29b81d31a12087c17c8147106a1374333857b18563bfc0acc0af1eea170a0a3cd09007e20ac29b85710b121d54394866d10620be410f87530e3a1d4433781d30afe2ff441781590ae234242aa8c6b0d0e30fc3d1879f03a62e045f188330c6236743c980f50a22102c0a381fd0c1e184c1618193015e05a43ad41fd8d0e15542a6846f017e0f940c9414782ba051a0acc073148e113c5f18832807f05641e886770d3220b40fe8bf30eae1dd43ee87e1061a068c68482b90706087c35d8ebf04f62c4401f80091dd507f632a86670fb2227a0acc3d1034619dc7b8869903a60c34684815917e6394c3a9875710f21b5c59a877505720b9c0fe8163183e0f7c60a8c1304022e8c34885651b0618841ee8b111a2e17642f1810d0a56014c7cc43dd8fda30a43cd42b99a120f4433b86990c52068c7b8830d09ba15ec6158eb50c1e0f7470b85e519c61aac1c083350b860ae4177864287bb003c5e387e883fb05645f98753166a1b5c72983d1034619dc7b8869903a60c34684857105ce058c7468c1f015e0f7c1ee84ff162231540fe44ff87a2068c33b8f710bca178c67186ab07020cd4185871100ce012c2a484fe87bb0f74692415987a219dc34c8629034634242b885370b121d5c3ba85d31012080451182f501ca190c72d821f0c1e05622e9c5370ae216243a88c3f0f4a0f440d186771ee21a641868d091caa1954332868b0d1a345c41985d30cce20d22e9c5370ae216243aa87290ea62cd43a88c3f0f461e7c34c862903a6342426c84ed09d205a40ae83df1f16) (ReplayFast.packedGroup 6 0x5ac65b41c9899239220d7c1ef1c3106b67898ef70f8905a60b0853f02d1056634d81590749062603f8ea8818b01ec47c408789ba04042a180231c82021c0ba80c482e7178c5bd416d86822eca0b4cc4f039232ca0aec48711e100763288eae80330074008800900323c8c5c74159892e26d424c4121835a1d52078c53903123d5a074c2e505a63b5a05ecf031a6d02de2f98fba81631d545f487530dae1d445aa81cd02c6062465981af1d1902065918b3680df3b141a8400587ca19643df4001800a2e9c00080050a6e01bc40b87490ea61d54394808109ba150c05880b71132103c720888d18fe195427e8ee717ba055c1ef8cd9113502de000806f102e0bd43a487570eea1d543948ed70c5231bc1e2888c81630204000806f102e227418a8899000a150c00087490eae1dd43ae86c50ea230fc17a863101de04842c384ad0c8a019c44d84070bda0562040c00100de205c3a48753166a1c7429b87e10fbe1f6c65880050ae2227c61e888101020bd4058889902ba055c0b9816d09d63724591889b1aa20f9c389855703a2073c07480bd0d3e2e42058c00100de205c04082f50e921d5c3ba85711dae1b1c314860f18de22343378bab0caa1a442af857d1136363c7454081800201bc40b87490ea62cd444f8c3d110214dc0028571113a020420e815d02ae13ac3a4875d0d8a1d4461f82f517ea18c40778c8d08aa36e4148811e8103000444e806f102e0c5444c406f800214dc3f08cb1000a065c2b88bbf0b121d4c3aa871d0e5201bc2a1808115f60f44446866f17fa31d444c85ed011a334c6d182b904c2112444d80af1a0e2272037c571000214dc2c487570eea1d543948753166a00143f08cb1113e30f444080170b0a226444685f30cde19ec6d08e650daa195428c815702da1f14037889b18aa10e4307889d0c622f1a037c1970bbd005e0cb8e4280030ec42b88537000a02c400b806f0b121d5439487530dae05a400081d3102621fc1d9866f00d6024c05b88851aa2055c07884fc816f1f242a281d31b3e0fbc5ee83f902ae05bc32a81e90cf6189448d406f82d2005c058841d000214dc0e9800503520b9c0fe874907621d4c3ae87cb0f8e1b5c36280b705f201bc44242f9800205a41d8887f076609be03587490cde1d543948537122619fa0fec8131f6620520b4c0170162000429b81d3071a00140b482e7070e3c040ab83b1102635444428bdd172e337a0b4c0b1000214dc0e9800502d20ecc1d8806b1e02055c6a8874b122622120b4c01700020ec440940178162000429b8005032e15c45df8261002e05a40fe82e70b121d4c3aa871d0e5209bc6ee86830caa17b45ee83b105f10ae663b816f032e02041308017011e306c5df8e0f057203fc121813685f331dc0b781970102098400b808f18362efc2a287c9110e221470782b901fe2b9c12183df0f1909be047866b0cde3adc3e98e0e83fb00040588169000a31dc0ab819704c2023c2a285370ae207f42c48bed0ea21d4c3aa887f187e2cd4394866f09d61a0c1ef85ed0892111c20384cf0c621e4c44241fd910e3ecc449416997960012058c537000a15c42c4875503fa02c4173854304dd02c605881fd0ae214dc2c487550e521d4c59a8001187a3e0c43f40b18ae214dc0b4858900020ec440988830eae1dd417a80b084df15ec78b41fd800207f20b4c0010a6e00142b8816905ce150c2bd85890eaa3c5c0fec3b1110505a600081690a6e15c42c487530eaa2cd43948c3d10fe3e0c4414169800a00042b88e691dfa14642a1815705ce05a45f688830f8a22120b4c537071a10e42c48bed0eae220c44387751f6a09bc03540b19f0231ba000c169000a02c42a2841d0a6e074c1c68197035215c460082e703fa055c0b9838901261d243a587510ea61d5c1d986cd0caa195c32c8c3f0dae2cd43ba821f1c76115c0f484eb07aa0f7c43c83dd104e17b42fb85f505f229f43dc8671190e17e42958959080e00046a8811d1156191c322862b052100063cc881b103a00043c9862b0c590be6413821f061a328467583ac83fb0014058815d832e1c52037cd5102ba01ba090c2f501de04820b4c005016215146d040b1800a05a40bb82e702ae07f42b885370b121d4c36b8b35197a195427582f90f8a0f5432c87570eea13640e985f30d9a09fc43c881b0fd602c217cc1d310320ecc614806b10f2228a058c1e901620c0a0fec005071202342c281970d9a0be410f81fc82d3001460082e709b20e242b8853707ae16243aa87290ea62cd438e875103a60e342bf833d0976195465e87bf02d213fc1d9806b043e0d2473187b90032002c0ec854d0ab6113c34685688a9b0f5434386890cfa17bc2f985f10fca163c39386e908d202ec2a68a1709ae036c4c044ff8ae220644d88814867b001460082e707122c242b8853707ae16243ab87750eba1b143a98b35071a065c0d483d118de0c3466f86bb0c5212ec32a868d0d16199419e8cbd0f7e05a40ae83d507be13fc3228ed71aea20643f28efb1a2e01bc30384d5092e228a27fc3d105de3a7c792806b1bae0a0225dc0051e1a1b321ebce6500090c0e2bf82f506062f0432285fd0c2e18bc3b183d70b1e1a1c3644457842631721d6c9c905850ae60118b850a9109860818f60843716845ec403f832e00fa0fecbb116ea09ac7588261046e))))) (q (q (q (ReplayFast.packedGroup 6 0x18342a48022903b1a5c0ff480384420834401481b986230bc58c8527063a10e45b2481187862282357c6af10b1200e34b85a8879716c45c3437f87560ea41e58e0880ef01dc1bf863f15e51c9e22e8e0485f31efc24b427f84fe0be2035c72700d5082e13f820a87ef0fdc03542b9857201aa2aac55500d5020e041806a801f003c035401b803601aa3fdca7900d51c46388806a875b0eb4035415d82ba01aa00cc01900d5039e073806a8fef09fc6d947ed84fe2d8a365c6cb00d51fae13f8fa68cff19fc03547e99e1a01aa329c65300d51f9667c806a8fc3362403541b784fe06da05ac27f016919ce13f86728fbf09fc53947db84fe2f4a3ebc27f17791f5613f89e68fa709fc6a5427984fe09e2092c27f02491f4679a806a8f9b2474035464b84fe192a3e5cc6300d51f2613f8cf08f8f09fc5cd47bf84fe2ed23decc6b00d51ece13f8d308f6309fc6b4466d8cda01aa3d2c27f18a51e8e13f8ea68f4309fc760474784fe1d1a3cfce7f00d51e6e13f8dd08f3309fc670479584fe2d623c8c27f10211e3613f8d2a8bd309fc2f4458d8b1a01aa259c4b300d5186e30d806a856f0adc03542b3856601aa110c22100d5089e113806a845709fc11542ab855601aa158c2b100d50ad615a806a855f0abc03540d781ae01aa156c2ad00d50a96152806a85530aa403542a7854e01aa067c0cf00d5087e10f806a84ef09fc13b40e184fe0382161c2c300d51886310806a8447088c0354229845201aa065c0cb00d50346068806a84e709cc03540d581aa01aa21ecc6f07a2065c5db8d870402040c5b2831f08791e1e68f8022868f23ec141828912210be61a382f88eff25ac14c89768ec70a8c52d474f92ca0a3451489d709ce28ca393c21f07060d2225dc6090961003e00784ba8e23003c6e646e7801e372201fc00f007d1b360078e6c8d97003c7d446c9801e3da234ec00f1d451a6e0078e868cff003c6bb4659801e331a30ec00f0c39194e0078e1687f7003c1fd4651801e3142316c00f11bd18ae0078d948c4b003c77d460d801e3322303c00f0d9517e60078c588bef003c74b45df801e1dfa2e9c00f1c01173e0078b768b53003c642459d801e365a2c3c00f1a4d13f60078d1689bf003c61944bd801e304225cc00f168512de0078b148967003c58844b1801e16a2011c00f0045115622a829f0546260223bc5270a3a322a195c9dd06562822233c925125a23a222bc21512f5115654b829d134d070e0df81c3033638a21f0c23114d90f6e3ff87c907b61e843d680011b0a1eea1edc7ff0a6e1f2410682130f5a06143a487f70eaa1ca4528865518fe021c3e943d98cee083c10983d103460e0215dc211041a11dc4c3806a85030aec140806a86ef16446dd4101801e08446a440b19116211c000806d10bd02263948d5c801f003c3d887bd0002200a007c7b100da02c42bd83d90f36003c78f81010caa1f5c33788030ae23772007c0b10af6003c3d287e90112200a058c7b10ff60ddc3f6857d100600043de8f2f160e1d443a980b116aa2cd42ce8c810fad0dde3fd85750a62200c00085890f7a1d4c3aa8b350e4202c422a80010f7a07342ba853109be0f6c785859d0fd21f841f085f306ed02c640180010f7a14c43d2805101621e6a22acc070fad0afe52f84e714a90a1e14382bf00d5106e42d858a87ef0aac1d243e7855e3012160c2c112fa01aa090c18b1a8502260908dfe81030224040437f85de115457941558c2a22ba043c6770336021c1c38e6e810f2f2c2a1810107ce30042bd84dd1c82066c04384171c8a0dfc20d8697096212dc2b4843d07ee054c0aa43f789ba15ec2b48c0102de358473b8b5d1d763c7c2ca8791180215ec24e83f708ae01ac1d788470d9a2202232c8a1078e21b220dc0870336040426e85431c820f9c24c841706fe106c2bd8c2302de008c59484630ad202a42328f1f1a2615ec0808499010e13742a18e4107ce105c611816f0046118c2b480a90d221196331865f0d1611942d4441b87ce13742a18e41082e391424c857b020212f425984b91ec638040518c8309fa239c7bf865f0d163cd42d482770c190dfe63783d116d62d0a043c49909ba150c720819b0836017c53a808682ab2d7427e408782aa0e1c043415589ba150c72084990836004433b8c3b020215ec0f185a702aa119c71584dd0a86390424c841b002219dc61d81e30af632ac34c87870cbe194c1af8d0a82ab19dc2a184dd0932066c6308c3b1802167c18f838706f9021e33b819b1cde15ec26e8155079a0dfc6b68233010d0efe2bd8663077e0fdc2e745558af63b6a2a6c7ff00021eb227fcaa7153a0b644e6436586ca0d8c1d244bb84222582256c3a906be0eaa24cc49909ba150c0cd8c948933066c600859b070e19e411a837d093201ec1f38c231c8a3aea24cc3870a86342a1d7c3b5075e213222bc57b0d1618942008f1e80ef2b1c03b8ac888ab18f457b43f9939604644ca43e78af6066c69d43e587ca0a7c14e897687cb259c1518a1087bb143c1418a2e87af2b044fa84e7159d0f561ea8293053e28fa1eaca050532284219ec96b0526259a181c5c116a10be65da8a1e85cb3be46e942b983c209cc1d54261966a1b5c7468f9b183d07f60488f7683df03ac077883c8037006c00680db08ed07462ba8c3d02d62cc20e7c5310cb6) (q (ReplayFast.packedGroup 6 0x230414b88fc8eff1dfc51f829712ed1dfe151877e89230cec7c9446791f60a0c233447f88fe121c24885a700561f02480c1750a860312463cabb118e18fc31d8aec918f231c57548f3963e1a621c0c913070123ae16d8a0091d3251c4ef48e38c722b8246dc9bf138618e44e048d183460f446378e1d0401233e0b582e69193004c6c9819c918f18f457748c59d5e22e61c38b8a9007208c000883683ab07540e98fb083ab075441d417582ea200a425cb9f04f91f561e887d480970344025481b8296373a404c4d51eda135a1bec67706f91f560d1881a8f870b9c42541cf839a073a3dbc5df10351da6011873f81522d2a24cc6630cbe126425841bd868a0f6c5c281bc83d302e41da81e9039a217a38dc1b50e7e3a32387c3c1183a1ab237ece331d6a0b0a358caa312ba107c5524027804e1ac470946b3841a084414045c1869e303419045ad933e266c31c899c87972024410880d10de203c6c2881307961d545f487c302c6207c2bd81570dfa2dbc40c4495861a12ca1e5c80d0e9220821dec03b1b690d0620c8e708633080c68c8318852704d429e423185260a5c14e8910839314cc3048601050104a65ee868b03910376126890081331f54158402b8056240426e84e11bcd00ae48082550056240426e8d0f0132094c0198fa30929026601584dd057a343a019c51f0a2e133c767402b81ba00ac1a089008057037428f851700660d0c0158099089209444914099805603740198343049e248a015c0dd005600cc1a183bd0796231a019c0990066243204cc2310132147c28b825105621124098853c806708c404c841d0b5a23a44928b8300661c3c35985c10a7a04544ba8091025222e465488da8b83157415b86908b5b08c41e583bd91f60a0c1de43cb813237ba1dec21f01b908c606e8099041a147c28b85ad08920f2c1de85c1118a08c46918df11f4a233a2e0c4dd005623a40f28856877b145c28f85ad07790f2e28b851f0b5a11242e080dd01321edc1e5809901ba145c28f85ad0892170438d876908cd1ede38d846711a21da61188ad305660a3447d471b85de1da22d6c0dd049e1c6c2d684670ed31da401588d08e370374127871b0ed21374173476988ce00ac1e545ad89ba215a1e5c8bf09ce232206ec4e109ba03742e5866881bb03747c885ad01321374049809104a63eac1e58847110a33ec73a88be8e3723cc0f288d08b5b145c28f84490b82138426e86691f22145c28f844904aa13741e5894311110f2e49b833311d50ef6128844881bb359428f851701ba11242e084dd09c219a411840dd8132083428f851704ae3cf4221813301ba23ec129823f0a3e148429185170f6e0b6448f42318aba1a4204cc23112ea133c20e85630a3e157428b85ad093e0ef4224809301310ef612883cb11f617d41de45ad846225d4267848f0b5a09447c388de8b5b25d4247804104620834271851f0a2e112412788df013e2b9c01143e991f60f2e1468283118908c62b1855d04621b4424f4231841a13742718711046232ec03e83411acd08c615588fb056e25d42678469083a13742718f550132242448188e3116e16c401283e90e361da41e540999206083426e84e30076095c0be890711c616b411880991f0e0ac479e88fb11fa0b2446a4099920611a42b1855d093e230415688fb03ca0262118c231092925d628f8517088a095c22148bb89ba2c3224ac4dd0a3e145c46082a3051a0a5c48488fb11fa22ec1278e11116e235408b8251116e240c28f8517120e112420f8818846308c40208f870f2223ec46a828311fa08ec16c88f6846308c424a8980846325d47c38231121126064da88fa8527231414988c292ff054c0a5834c9147173c05185d31146078a2f4c5e909850afe15f89d7050627624bec8fb0506249a17cc7a305f125ee3478b690906189a03cc0790a8e01524bac909053e23d24b4cd870dce1672014c41f13f600a47874963944a0a344b6496186763aea4a5c2a312591fce58787f30c19250e48188e309ce2432144ca2b0512283249cca0f053a25d2496c94312f124ae506829f14d9247628c851d00c924664d3828d1551125614488f481b314f406c849515fd2336466829d123109de3d983a101c71ecc071827692370f7448d829705260a0c5018d6512d1246e510828d051225ac6b28a049227085429546039d12180c14048f9845a24e2041cf47010514ce6fb8280824314cc09043bf8c3e0efa1fdc59507f500d601a8f2c913f083c44f44bb842212ea00ec363003923c658483da8c3b084c32784b08b47168c30e43fb801a0fea161c97f0585239e06584de91bf23ec141828f1255213e173884e914b035c452430f861e0c4c1c547d3850e1f4c14048d786761e821fcc3f915610ebe1d78958914b0884161433d914a0a5c19e48a5867a0a7450248a382a60d3224dc6d10935227e04d805d004522562e783aa8bb324a42b444bb8bb212ea3fbc3cf0fed21e644b8001109121be41080011019210e4b9829d1419169607c85a4906b20d455a8ab30c722ada41acae30c7618fc572431983460c62245c2f51011025604a88b488f7122c23d481b8cee0e0208cca3b12e604644de480382de008a10bc027042d0ebe4f28963022e263a058c8030d2e20d440d8e4b075e02c240dc7990f36206c46e48358d2e083411285a88a93) (ReplayFast.packedGroup 6 0x3b615e803100fa00d40768d870216207a076c03100fa00d436882c1019e0354140857d01da24c44ed8243042a27bc621891305bd03b640988811116248442f40538bfa38b2018c07d006a1b4416080d50afa11a4076832300a60f4434b81090692398c3dc81d91eda15a46218d6f0902070c4d689cf138e27145fc803083872a4c0e18a7b1531070e10c86f10d4a070c55482dd15ed070e14587910c2d042607682bd0cc2199432a86d10582014c34b8035067232bc0848309038601c438841c38ffe077c70c41098da20b0406a80ed0502014c1c48035057a0ce4657824304b2096c34b8c7d18561a5406b80cf0afa04240e18c690e221ffc00088db0f6a03bc3cb41c3821a389c20985eb0c49042634a84d510f6151c7ad890502121ae4713869c821307ec16c860c80a715f4368807d01da0b0406780d502121a5c23082bd0cca070c75e80531e56244c00a83d3151223d448488f7116e0d4c2e841c38afa344438c841503c6007c31241098da201f40768281058207541e082ef01aa02bc3688c2b0212070c410880d1dba153a0e1c3c11dba3bba084c2ef101e20ec436886b0aea3b7472d40ed80fa00d4368828105820424076417d90c60ec441d40ed81aa02bc1e082ef0d2e0af432a80ed1262276c1af831a81db211c076885f11160c2429b8bc30ae2220c2898baa821301f401a810882172d744ed410987a2207c15e831b13b501f603e817d07121b44140807d057a05f419c83a50d2e0eac0ee82c10cce04242a38309074a1a5c06a825b0385042615e807d0cce20e43688c7d00fa0af40be83390756077416080d5074a195414080d704b61a5408587ff0212070c264830503bf1d543948b2f0fcd042e1d58565112a042c31241c3821e3b7446d417d8da200d423489dd14b628245128bf913d5042e20c852b00c217aa03ec0350da20a0417782c101ae0354057857d07b6042c00984e303be22541d48c2706260f04464869702fa0b0414080d51192138c057825b188601f4506832f128105f649880ed908e204c42f8887039a03b2085c3db057a195401a86d105820354388810b02fa070c196837f12620b421bfc65507160d9416881a5095a276c11985650c9e0d7c474852b0cd2105c02f837711f20cbc500432d8da20b0406a82bd0216070c0be83db0e22195401a82810a320b444ed89310c9e19a412c85c91c1236dc08784ad1eb613242a342d1908e20a440982e70db6217a0e1c6d1006a0a0416883cd070e070a168c2bd02161b4416080351c12035405789db00f905f615e86d105820f6c388803505020bbc06a80af1b3e05f470482d10a8634520bec0351b3e1b4416083db0e220a0417780d5015e05f41bf82d193b60b420bec6d105820f6c38882bd0cbe198c01a828102fa0e7c196837f8a862c721a2c32f15150cb66cf83db05de035405782d11262090c474842709fa369c1978a0c85a3211c414881311060b44445417d879a0ea2085c1dd06fd00d636882c101ae042c01a817d07b6060c5c48d3d065a0af40ee87270756126457e432d82fa1b4401a82c10216035c0c18b8907b61c4406a8543077e0f6c437832d0002021c15e88790caa197c337892f00e237743c088550a9630fc5fa432d903e22841d8885882fb00d40ab86d1058202bc15e86550cce0d1419f88dd02fa228445a885903a615d42988b310c4505f6000874b10ad01c608384fd18e100d615e86d10582042c038871101ae0a040be803503062de432f854301ae34f406a80cf0da22404462807b070e090c12d8ae7065a135420b81b91ce2247c34a83a4818b0f041d286ac80fb204c445885f10fe35ec1e480eb163500d636882c101ae042c0be80710e220354067857d06460d143328661067e01f471b80c500f6145c2fb803516a6099c2f284b108ba11847ac40358da20b0406a80cf065a031c7b9891f071a2974512892511d600d47c78a68924b1bb4491c70d0771247e2be8912865b3d6c1d5892280e31b44160810b0ffe0f6c00a815701ae033c1968177057a19543a58070865b035c0be82bc80e30b9c0384109802a0b0406a80cf02120b661078ecb1455042e0a5814d0756052427180130da20b0406780d50afa11a439382bd1eda310c2b48481123e042c16c834512460e1c0bf8a0d09ca0cb453349238d5a0f4c53042d985b20df411a863714ba289416e89b686fb0f4c5d042d986fa1ab41e989b9144e0b6450d491f80263a0240fc8470002222a0bec9d102f9204606e87ea8fef3b7c000881110f114362f2850d1de20b023e3c0410f8d0e860fb83a112e11e963d98d1a8ef7107471b42f18b7a1872096cb611a1e04b45bd41338266382c1614161974e05820f4c087103d05861e587f703d2058443641e983d220dc2b881cd079602e417841e98ef60f2a0b0c571017220943a487530eaa1d7436b8be90d8a0bdc72c886502c21e947c4886082c3217c0b081e8919b2a041928aae9187049c098891c88a721b445488b308a6228214fc8cd053e0a8c46149198a86366430349139ea2043c0f18c2688c318cc230484b8152212a0fac85303ea215a488c4fd193504b628d812c85bf298450e82df13790a3e48c82a3051e26223c8c5fd155503fe32f86630961026e04d879101fe008a06cc04101b1243634b821a9207240c14b828d1441240e75c896a8f83))) (q (q (ReplayFast.packedGroup 6 0x4c47a3825d0be624e22a5c9b9022e25ba2a3c41f041d08c671c82310fd5149e10f838a8a1b01fc107450b89c61a721e5c40f041d04a6094820e83d30f2c406882110de203c3a487510eaa2d5428581e9102e0f1c6778513179636c410741e98a16203441084f9102606140f4450b9042203443787490ea22d5440781cd160a20521bdc21f04c90c4e0cd83cd1e4619dc1c3837b0d762ea45b383130cfd129661f80f91e9a32e42ac84a489ff372c2cb8752898b19540ab82fd01cd12661c58268890306a402840b18cee0f4463780b11826076c4798012887b0a0409882c0882b0e3429943d982963d521aac4dd00561bd2199c355142a0ccc4e9435586620cbc4f44335864a257a190c08f041d0c1610f838306a10c0e049820e859b0c2418282bc82cb07342b8816503da141c2888bbb0b110a562a0808519cd06ae380835d06aa142c1cb40e398723222063c21f04d502b667183350fa901a60d588790cde083c5a3820f0a7617cc034838d015a21bc18a81df052a0b341088b81060615842b281d903b6038c58f84c3098e3a2c06384070e2210841ef87cc860707fc34b8e831d150b3614a820f015a21bc18a81df035617cc16683030c1e207474184d71d1613142af85630a32149c20b84150d2236a458b84fe8607083c056886f05ea06ac43c866f1dc50b3614a820f015a21bc18a81df05ea06ac43c866f0a7617cc0ec81db059a183c62f42cd8ace1584107853b0be6315432a867b0f121dd4322862909863a2c063832d00263d7c0114295815a21bc17a81ab00d20e343fb820f0be60c0c3c487750c8a191c314860f059a0a540ec81f718aa1a6449d867506422c5c6ec8ad4852b0b34034838d041e17cc0d587f7015a21bc17a831503be0c0c3c487750c8a18a4323860f07b20a5426b880901ba004a14ac2cd00d20e3410785f303561fdc056886f05ea0c540ef83030f121dd432286290c8e183c1ec878b0eb21e0c59a87810e020a5412d825100260b041a4893515f239e4731885907f70ec440f42958fee21e42f9893d154e2ba47b682db0d2a07e41a48c89153a39e44018243052a2164297854305cd0b36034838d041e17cc0d587f7015a21bc17a831503be0c0c3c487750c8a18a4323860f07b20414166853b1702260c1538d9b07f610f425f89a5108a101c78c8348887b241c40443fb80d20e344c18d9b041e17cc0d587f703ee298a1ecc105059a0f644c18d9b125201dc46381f710110f66359810505020a1c11080db0dce15f427181d9184d0b363c682fb0fa502b60d588790cde083c29d85f3015a077c204842107be0b34072872f19490b3610788790c62154440184090be637ec2b083030f021e2461f877510ba37941a482f305990c0e1078f8310f102b60d588790cde083c5ff8069071a0f641a4810303561fdc43c866f041e1e043c1878b0e021c743ac83031006062c6b18c8906b2207c11682fd015a39e420387ff10b215dc1d98f47043e0fec49984c71b1609f422787bc87f71a4c31986350392189436543d996021f44058879b002502b6081820f0a7617cc1c683491cf2108461687ff10b23ba41ef8067076613742bd8c2b0cce3ad42808ee7015a247426f43038206083c29d85f3032e02346fd8cf50402159c34b84c7160214642038c41082e0d242108da11cf20f6c0ba8ee8835731bc10785f300d20c0c0ef8409062a21bc314838d07a20f640d1820111a216a407281ab05de0bcc06882211c710c0e63783d1041e17cc034838d0c6618d41818e47096a29aa181cceb06063b8429942cd81aa1dda0e1c5f3041d01a6034886f03862e9c40188dd05fa0f3c10785f307f618a421e8103186230bc43c81870cde357471887810f121c043ba8359059a191221ec20f07f618a45d3880303be15445db887887f72e9c4018c6f19ba21e40818fad03bd01a610781c3174e01a20efc1df10a901a65db880300d221246e1885880d317cc034800119ca225a056c1030196118c05643bf97ce14321d5c58508790ea61e781dd1eda116c7a2852109c6138434c86e709fa12d41fd420f915221441d4888f0756083c04384f9114e0614441420f841e21944548851105e01441b480eb10310eae42888a9041e21943a4875111322d5407e806d10310ea64548851041e3024432437f88a21ef21bec2f512a500ee01b803b05850c760cd819506390d264298001115d0d060cc877c86730794460432d841a0844009431b952a245c23d43058c6618d431242df8c6a12ca16cc9a90532264a168c8bf053a239203ec0af058500c66b5834102e9004e009807d0062123c144428b89c607644bd420f9152000442841df800222ca085c00107663a92084c01305f62dc2076ce39091e0a0203ecf070025007e00f891b0025007e009801f006200d609a828880630b94009401f85f6004e15e803100fa00d436882c101da199c330810b00260c2c03540138da20b0401a807d00620af407686670cca198406b810b09c6007c0098109019e0df40ef834913de310c39384bd0d321ab47b2410b8caa035c067828b041e1c4411983210bfe042c450428b83be23c473181fb8bbe3a820efc655067217fc450810b0db21edc427879d0fb21ea2085c84d0ae23d0444641099b0e042c08483390bfe070e45080011099042e6c3820f113e1672084cce31cc5) (ReplayFast.packedGroup 6 0x3e7c345802b0c42150430d83db09ba01d425e852a80eb39f45ef40339bea00f401585cd06aa343c7058deb006601d410f8253014102d673e8bb2814307a401582b3056e0fe456e8ab10d1618f45d98ae10dba394203ac09116c100ce1278e0b1bea00ca020c60900ed00ce1298df2805700cc015877f00ea027c05080410fd901d6015803311be0284020815515fe1fb2015c0d30e8e00cc03a804102aa02d42e380cd01b200ac1f48c4b174a189a015c1e10b8e0aec05280ab0ad2147c270802b0b3a135206cc1b701a700cc03a8902819b00cc03a804103d2240c3e48118816b00cc1188075936a01040198075019a004a050c0b501420104069834d0a79034e050803307a902d608580a1816a00cc0508902816b0284019877f014200cc3e4811a8143010429e80410066028405a80cd891e25f406c40b5808207a417b80a10066143a050c0411f0d01d629e80418066010403a83dc813737ec4014075808204ac03a803305b101d6020803300ea0f5461b83430b0a28da03ac12b0066034c0208c370f620f52020c12b00ea03340db80750256187c06680410136004c6b282530c56138c345897f12f501d60958041006e03841f380750b8e0244019825704a63834046809d01421f5c3398125013605543458aff0b4e148c7aa855108ce251203ac03302aa0d1a020c12b013601d4020409b865a1f7a020c0b5041e010400985f30256034c0aa848f0066187c681868b013604b446b813f00da20ec1d98ea5112a0e9402e890c825b01b42e1886b057e09541eb828314590106096812b006603840208b70825b04ac0198009019a165c09580cd0066027405080b5041e05546b28c5b16d223ec14185f31b36176205ac12b096e04ac03a812f0b7604ac0198155025a08340208d65005602d412a85f5019a120c2fc84771672026c145412f82aa04ac0198447091e26d45b880b5805602d2096c03316e104ae019877f0066055448187c10fd5042e019833c81bf152c4ab40dd890e3e7203ac09f036d00d62448b6c80670bec01a803307c200d401981351d8500d601980df0026094401a80df05f600cc009824f099e111c249812a806b0bec01980df002604b4112824d047604c4107824f01ba0cb401a82ef02aa1a2c10588d70456070c243812f08f601a403a85cf02163acc35683d30d620a344cd8999083e2532085c6af04fe042c03685f3107a1a147d54075923a01d2115c0dd0926120c4bf8651118601d603a827f1bbd082e3458131041e330c01980df08d2082c24385010e9e025442b413180660bcc06f412d8066037c0098d650f7e09343d087a302aa1a2c6df847e825728ac146897281bf037c126815501ba02d4019896281bf00cc09580df051104ae01982e4824f148c6a3403385f604ac09a89b5125604ac6a08155136a1a4432582fb024e04c4019821101ba08ec6f780410e4e173c372867e82570554095881102aa04ac09687b3036e02a47bd80090e8e181470882fb04f2169c2918e4d045621f46f082d1067201b441d422b9a7a39cc16881670d7104b617d824f01220972095c03307ca09341288763129625da019c1551e6e182413c80dd053e0bec0aa860904f203743ca80a9006a2d941bb84bb1e6e2b4c019820f0be60c6c14e88ca806b055417d8035042204b409584cd041e08ac304827901ba0a7c69185f311960a7448b422b85f604ac09780350f66055426385250a3e09dc34c412b85f600d40968155045604ac70885f708aa20fc12886d9054629b2115c7b30982130c319851f04f104b63d98127026a17a201ac2fb02aa04b409a87db006a0cb422d80d30026194417c80dd049a38144bf868b07c100d60968155006a037405ac041016900d6096803505f504b6096825105c904b617d812d099a083c2f98bea825b0bec1478ad7041a093412785c70386103c6498447077a1474096868b1f420a4c59184390455070e0e189a5051a2a9a23fc9f70e9e2222179c25100250a4e0098251088e124c1de847f02ab0554057868f07ca0a4c347815505463b92149c155015e1bd20aac68f0afa0554364868f0afa0a4c1ee829305b337bc1ea415585b20bec16c82ef0af615f42b5855f02aa215c4298859160e18543a987570e3a1dd423a8a310c86114410786291a3a21520aac5890af615f40aa8615115a15ec2be856b0a5a155c347868d02ae259468783e485b315ec2be868f05861a3468782d90e320bcc4c881550c2a0d244338853115a139c6ac455780022c1c2b9875b0ea6219c2ab871d01811c664c6829913451bd6347877e8db326844a789a50a8f111c2a346c9925637bc1f045898d1e25da0e7c8b5115e073c43645098a6e16243a98b35187a025443585090f851aee2a2820e8d7320a4423816311111ace0348695085d19fe34c868d04ed15260ed8b850a9112de0218493080a39dc07043118892083a145c3d90621026e347828b013604fc24787d701c2328c2a8431f903e0c7c4c5434d936a004a188c68b096e0d3418889ee8c1b200c41245f78f321e92115c8a3045508c6347823082db0d0c0b645d1864a29322d4ca0506620cbc1928a4313b22bf451a459d89fa131a09ec13d023207a209bc3d31d9a1b2208dc137023607a21a8c35106c60d3a2cbc3e701c21a3c1a3c34715fd161614c8a5a8aa306743c3425d841e)) (q (ReplayFast.packedGroup 6 0x3d1c10f8089041e0244092886908a236743de80e502360abc6158c4710d504961078f47186a13346ad81fd1476283462386a1015e18fc74a847281132c4c044875481d321b44338b130eaa1ca403e80e9078a083a08cc6311ef903a6436886716261d5439487530e3a1d4461f85710a8a023c07488690c621e4c2288505080e140c0608f47023211242f6868282330f7c5958c91015e183c03a82c281d301f448a85ed10ce2c4c3aa87290a6e31b203ec0e9112e21e42b88861016a224c207812511222c4c3a987570e3a1dd45ab81e9090213344158545011e245422285ed07be01d408c80e51db23354314844f0c8a190423882ef0c1e01f208cc87910c2225c092889116ae07a4240882b16261d543948d530a0e144c08c4125912e21e443080b5112603a4591830901ca18a409240e98056083c0348861039a03a40f480eb05ea2fbc41588970ae21c4c72d854f024a060444880af078218a469b87cd057a1a640338e3718ad03a60348861039a083c44b85351bfe12043a887550eae20ac5aa87290eea04642898cef01d207b206cc5ed0be6036402841258ae2162c3ab87750eaa1ca46a985130a0e0da441580b5112607ac08c81e901460bd4389887f1dae22440948508823302d444986830bda17cc06cc915041d02d631880b48147336c3ab877503d203ac17a8bf71dae061c050ce43041d020660082e70aea2284000886303aa2c1c3a88b550146028434c83c11366327c67780e5111a144c07580f903d222740408af5041d02860518c0105ce22840008b070ea22d5443180d9061a028206cc8a101b230041738b070ea21d4c01582bd11362cd45aa800103aa218c3ee857519021294446889d03360e1427e82290c4206b43488be1041d0366314800110c61f74332866109fa227405ac0f902c9028e60082e711420004583875116aa218c33b80a199022232024c02b0141010602480411a1e173403a8b610a820d54106802b0a4e028c07980b506ca12b40f085cf0bbe3ada05ac20d0056003c13985df1929028e020802b00ea149c68780490b9a37ac1268b6106aa083400d80b51766197c05184b301b2046433b8eb68233006c106804906aa343c5b085cd1bd601d4020816d049a00ac29380a3016a2ecc07f865f096603642a083df024a14942078429023202bc57f8e3f00460144095886d0c1a219c43485390ade13fa095c1d9195e2cf45a6869882330a1c08c873f0c16040422b8caf022504962a08df881b3069406c40a39a1e0124020824d04aa2d842a08355041a006c2088d01192a177c092811b198a028c2d34125809217346f5835515fd01fe03f8a40816b343c02485cd1bd601040b6807516c215041aa820d00562cfc2f386ef016a325418b80a189661a42020c0411e52295a04ec041009217346f5820d00560274348861b097a0282069ca9b15420b6c57040a180922d842e68d0f1bd601d42a08355016a10aa04ec02b043d010610685cd1a1e01246f58b610a82034c1aa801b01421a2c04e8b8d01fe01042a08aff1c9e062439e802b00ee2cf40ec8e3f02261f2a020c041050d027600d80d3014209a4687820d0b9a01246f58b6106aa10a4092809d025503662ef819f15fe036204ec68b0bca03fc3048b3d16f60a1c04e814f00c2008a095c68b106904963458693106902862e680491bd60284348820d0056186c25e40a1803601246878b610b9a37ac03a8bb30d2202840158541041a2e34365833b1b5d04661d7810b827607a2050cd0f009217346f58bb3041a2d842148b7b0292042c02d80a10045042e01582b701a6006c08d40d380560acc6878b61009217346f580d3167e1a42069c02b1e8e094411d82a5056608345d9827b0cbe118427e80d301fd038652c8a5b0c722972069c4110cea17aa03ac01b0092343c5b085cd1bd601d40698541041a32ec64b81c1037e093448c80d9850e040408d40d38d162eca053c6750a5502862e980a680eb343c59f80490b9a37ac5b0802b00ea1a4430d8ddb1e1101fe4ad811d12f101d61068d0f02ea2cfc02485cd1bd6006c01580750d220acc08d80a3014d01d6687820d1cee05d2037c4dd123206543b482c080670d144fc401b807a00ac0508093007a019c1ef802b0066006c037807f16da0ffc14d85910b2a17240bf80d301b207a41d682ef00ea27b44238829111222147888c1e81b305fc21e8c3504e616344c588471d5a22244438cfb0c6227fa069c09103d235fc199810a80ff15ec26e806f07b6006c0198df5007a00ac06983ad04b2036421b843b085a0fcc03f80e10d22173c71f8b3f0cbe15a416080ab001e008c08c81510a562b7c56e85e111c504660f4832b0217211c622888481c300ac00d803d0066034c1d6857b01b210dc03f843b048a096403780e11c7e0b02070c57b09ba0f6c0708023163e25c40ec81530e1e04dc53040e18af6137439f40d9803600f465f869081a7006c6fa802b1e8e04cc477406f807a00ac03780a188021554666406f803600cc01e802b014215ec6f5866500ea01ba050c03d003602845b686650d2103361b1836080df01bc1a540a1803630aa03ac09104b20eb200dc033007a00ac3108f9f1e0a37ac26e807516de028419b8091003601fc12c84df057239dc37e401b84b2006a050cf05086e295a03acf05085a00f401586211bd6) (ReplayFast.packedGroup 6 0x5e1a48866800b01f4002854d000201a4039807501d2020c00b8cd3103e3ecc45a4083800220dc034854d16161e0c59a81b50bf222d203ac073000a01a4000807d00ea20dc0c58379116a03a4632407580e60014000854d00ea22840b088dd079e065c03482bd07522bf438a814680eb0014034809300fa0014000806900e607a41e18075017215340cb808d010607a2046c6f9166a0ec40f281e7057a222c32a83071c6a22d203ac00500e601f403a83c300d207a4000854d0d7a1bdc01580838762222c166821f1166042413682ea80eb0014034807303d235e407280ef1646077a039c00500d2000403e834900e61dc43bc86d70da61b0c03a81e905ea02ec0418803032e025404688a0812b07a47768f44811b074c1d8888b1cc21c52041c0690002026a03ac0730ef21b4c002806900fa025404186290ee21c743b78c3f069215dc00088b316ca11446be879301820394288808d00ea200a046c06901221dcc394876f0e021a842f6808d03ba0f3c46e8cf3009a0c62046c00111421fdc17f8c89011a222a04ac0730ee61ca43b8871d0ede30fc3808005069215dc034800100fa380c459863108a235f43c980c101ca144466e88a10fee0bfc048888b002e20dc3508c890bda0236116804c80e7001403480730c5218c40ef8e03000a01cc31881df0c520d24034841d0002153403e81e905ea02ec04684e50a82025441b8b3b11420ecc2bd8e3f16e625b44b58b270e56096c74a892d08e5025603481971d3215ec3c7869512d10236002834903d202ec17a80730c5201a431881df081e24cc000807d116a3ecc4458095032e02342a286470bda21cc1c488e11f3a036c4cb409583d2000441b818b16761b3c0e988a0811b0014034800100fa18e404688370d422e7404d408d8c72001400088b5069207a405d82f50c5201a431881df0aee01f433781970a8a0254049808c812b065c00088b50a6201a42078095098e2c842b185670d663daa04ac0e50cde047c59286be811b18e4307840f0c52112439e83df0d021954348855d0abe14ac2638695050a371c2d682e1130901ce00283490aee01a4000854d00fa01cc3c1878b0e3a1b4c04681e905ea02ec32285ed0136200c0cb85450126209c1ef84710846113c0ef8125116a02547d9881e824b103c2d383f31d320fd40ec86710dce167204dc53f1aae311c6268157116a2dbc445408d80e61e0461f8005069201a4000807d011a22cc6be879301ca101c09288030136065c2a285650a561a54100412580e61e0461f80050692000445987930a2235f4072857708a21e0c38e80c10e0201f433781a9024a0d741ad83c10fee0bf40938c211a1904960028069045a0b3c0488f470c8a17b40268498811b1e2c369806902063b64041c697020633542b3809b099a30d420780010a9a1a6c14a8c47116901d60348001002e01d2039c0830bda001403480010a9a01f401580730c1e1a2c30d86210c8612f417782f503d2024404681970a8a005c5d3881f17a23ecc3658e9b116902360348091005618842a6861b097a1a3c3458001106e2c2c04688b509ba15047738bdf19262f3402380411a5a275447386fc811b01a4048802b0c42153430d84bd0d1e0d242bb80011f66058c445821f009a08b4226808d0d2e32b42f281a119fa3e5a046c18b0a7e01a43378be50d321fdc1ae87030e0e1c7459a86d309d60f7c0d98449099a145c4598abf06fd01ce01580830bda00141a4806900fa19bc000808d043e30ac45a81250c860bbc17a828103d2024400b804d106e08b40c58b0b0caa1a4462a855f19e62f8c1e083cf0d2e2dfc459835d1142252456c84510e06074c1cc8072824b00140008c2b116a00ac10f83230be217bc2f6834900d220043fe807d0c2218fc04a88371616058c32a86570d22163c2af86e91f1e04940488f47009a2f8c1408c9b150d04960f480bb12ce34fc4e94095800a005c034408d80d2000440f8fb3116a15042bd86910caa2c2c401819701261e3c046882709ee305a046c197183631dc5df8c970379020e0028069000201f4350864510060bd42a281e91b4201d65d38bc9103d01367a3837a800b01f40028c0900fa001402688af0e8a07a4028807d000a06440e683c9009a22bc76888b30e8a07a464086e10e521c1433780d91f06083c03a888b06b20ca433e40758a8a00ac0468c010712020c596404d80fa00141e4866f19021b7c3708b55166a1ca43a88749009a20dc03a8bff041d01d6234809300ea02542ba85311f66222c1c480e91eba13b2074c655011300ac15e40758a8a1ffc26e85791b3e0fbc5ee81770caa222c6b8867d114217b46258ae702e901365f48729155a3574623888b041e22d47a788d8800b001403e802b04de21b2013c2a70562004a002c86710da022477a81e90e263a7458987570eea01f4002820f09ae3b5c2f98a3b12e60b7435382a7145500164368ef510ce2c4c3ae86c503d23754389804d1d3a1d545f487290ae21074002885f125e14241da8f311ede19542d585411dce009c412857b00ea38fc4b34005883a21b429b804d00ce3a744338b130eaa2fa43a98b350ae203a441283891cbe24fc0ab886b000a155c013821f141103a66ab8c4702ae2dbc435408990da219c03e80e9104a00ac589875517d23cc442f87290ea61c743a88c3f0ae2)))) (q (q (ReplayFast.packedGroup 6 0x4010886d0afe006443480290c1a2fcc3a986d7166a00ac033804d10c60754034886b183e3a3415e801704e23a74130846d186a13341cd8a6d1d5628aa034c0670112000402681d500ce0014186802b004221b4014860d17e61d4c36b87bb003221a400b806916de05e432981570cf230a436681e880d300842bd84dd00020134002830d005621b42b8801910d21eec10785550ca630ac27e82350c1e3ad42d086c680a3155402840678002008443680290c1a2fcc3a98b350caa199c0da886a80a313f4213404d800a0c340158001004221b4014860d0f7600644348cd1084e394c16f8c5480530084000802910d621b45838753166a001429683850ae200ac026805100d2019c70f406981120cfc5d7406780ce01340028001004221b42b88385005221ac2968b070ea62cd4015805100d21d743628017035a083c04781e91dea3a740914069800a0c3427c8961175d014610f8622809b0014186802b00420004014886b070a1eec436801910d214642a2820f00a23304185856712fe1f842ce86551ea20fb4026801680a31514107851700560084000802910d621b45838753166a001427c8385003221a40288009044e078c0d68f6d002d014628b80210002001400c8869005221ac43684f9070a01a40f18f6d00a2005a034c54500420004002801910d200ac014886b070a1eec436801100a2005c044804d0e2221ec3e640518a8a083c58387550e421d4c59a852e809b00ac3e8402998f60012010c005009a021c0148021039a000400288b500da07a40758051111605ac01581cf03a2116c2be86d1057a0ec405788a1093a127c21384c9096a38dc4d54051800201b40f48029116a15d40288005009a0e1427c88a108ca03f436f86e3166a1b0479c88af01d213b40ab80bc80a300140148677009a066c010853b0a62083c74c88b48053008401481e9000a013404382e70e9203640c2875116aa01441e38cef0a260eea028c7490eae1dd4015800500a2220421386290c8a0bbc1894051800a13e40404029800a19dc02680870ae206a408a80eb05ce14dc3a48d53030a1d443a9875d0eae063c5aa8b350d8a1dd44d983c10d3218a45ab82f51996028c442864501d200a4274404d8042001402881e9009a1d2407887510eba1d5c5aa86c50eea03f44168427091618a45ab8ed7106235ec107857d18cd013602881e901d620dc0b4888b01d632cc37186c10ffe008401584a90fea083c16688ae80430064026883311660004002808711622c1c3a8875316aa2cd4034889d1a5e3b7400c88b3000a0134419808711622c1c3a88b550ea62cd4034889d078e33bc0c781cd0dae057c1c2818d0a2614443ab87750eaa1c8429684d9033615c43f787f10b06008470d871f0e9600bc2da80e90cae22ac235846d0ab61a2478a85ef0c5e1902010c52d02ae008405b820e80d300640028087116213e461e8886809b0064459800106d2120476e40498a3e3b22000c001000a068c00c88b30a9a19dc03483d11d32103c34c88b50c66012440f88cf187a196c3a18b350d521e0c0268f0b0a8a024c27081270b0e36aa026ccb5106d012633b83d10d3218d4319802b061a18942598e6a803301340028677009207a42518315041e006408781a3176e0f446098c6f1746288c2b2810d000e2f3402e8eb70a8a1f541738ec5106e058c4744019809207a40268315041e18c43ff802b01de001425589c3115e1a5c07489b919ae2f2c41b8e4710da119436d816900320b9c316888a809b001433b802b0092128c0f480ef000215c428a810f137a134c26a82bd179601cc30640498092000405a807510ce18c45898751187e1e4c28887530e3a0464107850508a2128c0268b6506ee00142b880c100021eec03c860d1a9a217c0488f470f3e087c48887bc80f3023c2a280871c3e0b9c676885e80eb128c0268b6506ee012405a8001000a00ac3688c3700e62094043866d0cd101ce32a85710002394c402885e809b013402480b5000a109c0008863076605f4336885e809b01240008005084e075405a88630cee15c4318858110ce114408c8b13041e1d440158c3f1bda1a643c98553080e242c537839702fa293c42f836d06de0dac21784410099012e0158616809301cc450807507f6128c002807518de2d9403481a30cee00ac3ff804905ce05cc329404980ea00141d588030a7e1ffc03980b1115e0f4403481a30cee228440087fd0c62139403e80e501ea03dc093804b009201e404284b88097058c228857703a6307c3af873b0e8202fc61f8ded0e5a1e4c3448687073211bc288840b0c2603ea024c00500ea0f4433b8073034601f4072820303b623cc2b084e509b21ffc05888af08a215dc2518c6f16ca0eac40180691142074c015858107be012c2f28f97009219540da871b0e760e5c057846d153e2d3c160404b87a2068c1018b190a9202b4355804a80fb01d400283ab100601cc05888af1b3a1cc459a8c1f0e721bec45081d3148e1b5c034802b0c623a34236839b0726329c17682ef045a02443cf407580e622840e984a3000a21b423280f900a207c422980870dbe1b8c047854505ce2cd439a85750a620ec476a888b115e05140748c4880e700ac31884a3000a109c1bb8b65176e21b40e680f900a213e4043888b05ce19a42ba8c3d057a1cec45785591bd9) (q (ReplayFast.packedGroup 6 0x19a427785170caa15f45ae8e0900ae310c7b685f3084e19f431487810f1230fc3ba8f2110a9015e0448e0916ba193c08b866909de146c28c857d017200ac1ed856707460e7c24f801f01aa1c441198b6704a609546db8057172631f407f41178112146c28b85910b26172c00f811702a60e8c5ae41178afa3db44b8863701df0e7434c40c9816a0352063c5c90cd1027e6de8d99058102761c48303018d01fe2af869080ab0c0c0e2404f833204b201bc055009e00dc03f821b00560ab203fc05500fe00dc1be800302360a1c3bf87a7013e088c12a88fd12d628fc2fe809d0d1a03246f480b50b32176c25786988193023c064409d8112027408a80c9852228e204fc11d0c7625da02ac003023612d402a80b90249015e25a80b480ab000c08d84b5006e0a1c3bf8e1d0442388c34b80f0809f00dc11e822e8077121c7a440378006046c19e82c31c72029401b8be700ba1fec59d8f42806f000408d8e39000609943c2807f05ea28642eb8a0505860cf41be80370dd21bb4379870d040e0d4c3fd85a9101500de5be868b148500b6199814d14a1006e00088588007006c51d8003005a2d7a001c003006e28ac0278055048a00ea027c0371456091c01dc2d7143900b6001803714560b6c50e8247048a015200dc04f006e0bbc71c8a0d0006299c14482050dda1c34515803b00020b2416382cb058a0edc4de8a6114de287435a81408007013c01b801b00060a042498e3880070464001401b809e00dc00d8281000628ac1238a1d05ae0b6c5af401b800637d44ac809f006e013c1448a0d1456006c1238217143a1bb416d870d14de0ee41c88f648037000c6fa8959013e16fc01b804f0512283471c8217008610143768f4909ca1c343b5806d0d160ee453881410b6e19741098649017d000e01b804f0512283453585af00060a0471c84050b8a124c0218f49013e0864376876b0036370408b4003809e283453585af006e0a2451585f300060b044b985c5005a03bc04f821d0dda1c341dc8391023e35544f081e5108e3d940648a6f0486015a08fc037009e0a241608973141a29ac2d7802d043a1bb438683b90282084c3b58117809a13940278a0d14d616bc05d868b026e29c4014865d0c9212c2077c04f006e004a001c037009e004c01b804f05120ad45368a6b0c7229bc04f8f65006e013c1448a0d14560e44001409f809e2834198832f14e22cfc4f0400387721c2c3848b5b09423ccc001820880af0b6c50e404f94ae0934027405594d625642a38a66809f28ec0a28055028e0adc53680371456015c120804e80af1fe451d4055947600dc515823f009f0b1450e4037806e25cc02b8a0d1086013c1548a3b027a051c3fd809f0dda1c3402a83310d1629c204fcabd14d6097c52b404f80ae283401b897314da0a8402b8a0d006e0b0c04f895912e6045c4de8a6d0b66210c48286e90dda1bc4379870d0d4a013c0988b811c3a260c53785930b3e17ec31c804b14d61f8c1238a1d1de60d4c1e18a6107a60e846f5868d04b6002c02380ef063d013e4218a0d071a0ee41988325065e29c452489e114ae2bf4121825b06a628740278a6a8233096c52b411781ca045c08f409f80ae00dc161825914ad015e01b802b054a0ab451d814714da095c3fc40398002214a01bc039147605141578a6d0556283401b803b1f1e1bb4386863b14de387402ac38d077100ee1918331064a0cbc5388a4913c2295c45c8afc807300dc1538e110f8e24aa01bc9bd02aa027c10889051476046401d8145006e0c8c1558a0d06620c941978a711492278452b814d003a008c01c84f100a900ee04f89bd042226d45368155147604640a282cf05aa0b4c01d82ab143a29bc5308a0d0492015c12588ff0392098c7c7802314920e341a981430dd105564da82a71e6e24ac537823b05c628720a7c001108d051e45e8122828b0a64141829714da28ac4da8972828328ac1ca8a48827f109c098413b813e388208cc8d3023104e62ff83a5026104de04a801b013504d62ef812c8253116c0944133805214aa098c001109904be2e480ac825b00fc295410f8d76043c0e0412b809a022c27d41298796130208ac1151c7902d608a80b4824b0454269410d822a0432091c14103d1047e09c81e8823304fc0f44083810607a2040c08103d101d603a81e8821f0c840f440d581aa07a2084c4cb03d1040e09a81e881f73d1c0f440d1820607a2065c0cb03d101c606881e8802b005403840f986a2170207bc02b092903d63fb86ac81e715bc64840f184221fca077c02b0fc903a605c8840806b010c01a40db8746212a06cc02b0935030605c8844817f00ac25940bd8056155205dc02b0c3502e601586d0816f00ac31040b5883a1352058c41d07f902b620e8402814710741ff409b8896083a04ac443041d024e1fa820e81231324107408f886a083a046c437041d022e1f7820e810b0fc41074083899e083a040c4cd041d01f6218820e80f310a410740758122083a039c08b041d01b62fa820e80d310fc10740678866083a028c441041d01362a0820e807f104c10740298822083a010c59f0b4500660ce803e802f30840ac40058056194a000c0210002005c42f80050762218a002c0290056008400087bb003221a400280f300a100a6010800110d60084000801710be05ac5f6886c802f) (ReplayFast.packedGroup 6 0xc0c24f8e8517010166177876080ab000442385ed0c722a3c1bb8c9b0c121a5c45d82670e7e01cc1818e8504f900fe546832515a100a60008089002a00ac010800f054e03ec00f8655108e00c41778045012202e4234825b04b200fc0278b451ad6022c2788028809f013c2e88639064a293a027ca130c72284201fc67d0f121dd432386450bfa283c01585b3066a185c3b287ce801f003c00ac0010062211c00f89da801f15f400f8089006202e4161802b114a0354067847d009e057401083db1a7a15a440d86dd0cbe198c278817512320e1c0dd865504da00ac00a800f0832029a00ac0011ac23b7c00a80b5007e0c442f680518cfa1e0437b800105d62152027c001108e0f6c1958d3d0ad2206c48086dc808b15f405c80b50ef634d2018c0890caa011404185f30cfa0084022802b0556045c2be80890e7e195415280830212013c02885cb003e0f6c08d8055006223745c083a111e500c61ed8089004200ac15585cb008a020c0278655054a04240288055023603943c587590f0230fc08b857d0e7e088405c81130eda150c018849f089e3eac6678b07116501562be80b918ae12f43bd8f3e80a317cc29d857d017219f43c087890f1630fc39187590232102421083df093e113c253404f808a020c12b8253181d0116044804f04a602e4010802b055615f4022849f08ba116c43a8221022e172c152801f07b602d4028830300fa143425e805f0a56008c0a4812a809f008401582ab054a00da022c0010042211c00f804500560aac152803704a60162022c479005600841558117011215f45bc814b0ad100c635d8543015900860448001002601142e580210056088405680550132007c05c8847009e05fc09c805904aa00c202ac0550afa02e4032404f8026172c0108d6b0cd2193445d804f013200ac009822107b615f43038055008a007c05c8de9016a310c2958f1d082e1a6441a88950e220e1c0ec83d280bf0004423817f05ea27c2027c0b90afa004c0228021009e172c0158221015a015402f82b100cb127c22d80b480bf000401080450a2e007c05c82871886211c40d85f313c60c9c525404f8b9635ac6f440218002004c00f8021011213c4423804f04aa0162027c00100420224423801f09e2004c02c824d009d0166522832713b9013e05c813900631a5c3d34021811215f4022801f00560f6c0278059019e122427d802107b605d400984dd046e03fc06283408043000402f8013009e00ac1ed801f008a15f402c80cf091213ec0ba807b0332015432a80650062105c07f80210c5217cc78b867d0e661dcc3c4872307c6215202fc4dd009e00ac1ed801f008a02e42be809f00b2033c24484fb02ea066402a805f00d21a747128e2280d315f4009804f07b6007c0228059013200ac067848909f605d402e806901fe0316349802080d3178410d4059802602e4143824d049e09442f980b90afa027c0e38199032e066c44a80c507a62b6a027c04f00ab02e401580d501f60a1a027c0450caa00042128822808b007c022804d01163b9c32f80130b9615f409580b9013e137402a804d01163b9c009857d0256137405c802b07b60c0c0b7802901fe008422e8693093e013c3884029805201b4188405587b605ec36e813902921c9c34a8133096101160228069003e004c05c81390d2e1e9c12680e0808b024400980b900aa011404485cb0cd235ac45d864d00ae14ac02c817f0306052c6218287049a071a02bc149030501560448013005608841ed8a070026172c04184bd01220154126824f0002211c000885910ae21542b68bed0a2a059c41d81970389015600080830122004c00f857d017200ac1ed82870912211c02a825504a60c4401f885910ae2154388856d0a2a32bc41d40558002216442b8bed02ce181c02a401f80ae0244044864f0afa02e406385170a3601340338669169e007c064849f0ace25c41bb80ee8193022402b80c7009a2d3c00f851701b6310a063c08900ae024401580d7003e031c23e80c90b4e310c63c82150cee193c1ce866906ee1a62063c0c70056022432780d7003e163402b857d0172127c22e813502a2327408e8e0906e201cc133806d05e104d605c857d018e127c22e856301ae0b0c00f808900ae024409a85251702159c2b18136826b00041ed852b0cee2bf425e88470b7a0c4412c8930823b0f6c0a885df1c11031e04480570c9e022c06340d780ae02242be80b901ae047424f808b169d047606b81170112172c02b864f0afa0f6c23c845d08be12c40148b4f014e36f427d85df15f9045e2be80b90ac60d5424f40d78112015c015847d0192169c5a740c981ae033c1ed856502a6382438886770269015e044857d017200ac1ed8057022e15942b3815316ba38240f083a3073e007c7af85cf0bbe08cc33b81fb0a56093420b80c9050d045e08b84790b4e02242e48d44822f015c044857d022e13ec13a8afd0b4e021c08e411780ae0224327857d0172045c0bf8b9715fa243c248831d0cee127c00f856308b604de1ce8bcf0d3104b61ce8bb8822f00044238089017200ac5038d6b169e17cc17881171eda310c05a811f81f60b0a08bc8ed065e245a02bc0890c9e15f428b81170cd2150c02b81531ef63db408ec44f0caa17cc33e87810f1630fc3ac84a7023322cc581883280af0004044864f022e))) (q (q (ReplayFast.packedGroup 6 0x8b4006801b00620054019801114a500560718b02802300ec046808f00820024133807900ce0dcc1b583750a56138c26e80151f1a01aa006c03b011a023c020800904ce00140038063078208b4177801b00622c0c29c87510eba2d5437b86c5001a00447b383bf18dd003600b8d7b01fa186407580af026200cc16082e9084d0026002800700c600ec0478079011a019c0208009001a006c0188b030a721d445aa801d002e03f430c80eb026200cc78d8427039625441d388d501990076121807900ce00441c18bb7034619dc1c0401181ea36447258b3b14ee0214078400d8486286c4ab8a6514c6282c2ea85b315e20d4c1c5832300a1002e62a81fe8013006c0188b030ea21d54380872917d200c41e0804100120e0c019818b1616355c33784c506b100260a7838b001e0d7c4ed8b3f14a1001e01d8067011a001401180090126011426e8011000e01e44b480370552381c34a869c8013121c74780410012053c345833280131a2c008803b011a00142438e8f006e0aa406e800b000e008c03c806700820c141a78e4b026203e407a87b90a56061c004869903f2131c227801b006615fc42d841b11f206ac3a8400980b21a5c06f40078076008c24385c5000a01e404680670082004401b82a9003a03747478007001200340058f43007a1a2c199814f097a397418281a70a56138427e8048803b023c03c808d00ce024c00e85c50d16011a00ec48709ba2cfc27a801d02ee05c42e280bb005a1cdc1338e15097a14ac0308371034d00b605d8b3f0b8a090c02283370272326425e86970bd602fa00ec14f005a2944438801d0dfd004601184870b8a001401d808f00f202340338041008600d415a84dd002100f63008d8a802309941358dc71c420d9c00884631d8d008e2438125000b00ec041808f00f20234033804101f63704132826b000a172459f802316da1374279803d0cce0d9c1c5810f1a2a01ba01ec68b0009008e021868b0585001601d808d0082023c07d8265007a2fec002834f0046001c0218e3916fe2e82011c041007a00141a7803b011a023c07d826b013a099404080670046046c02f85c5080a011e6f58bde8047371c02e8e3905860404052830f1d55001601e803b011a023c02080fb04ca011c0028dc700ba38e4161810102e20372002c03b011a010404780fb04d600f419b8bfb013a09946e080810106046c0658603008e326400285a71f0a0192002c14b07b2008c11b800480cb011c2b485a71bd6377c749403d80760234020808f01f609ac1328081010601e40a7803d00ca0cca02fc05f050101960a78a51008634f45c5801d803a06e201ece390586046c74485c516920d5c02e8bb703ba08e42d3859b1aaa04b44c5403b807600f47a480bd014500f6032803b8be601041ef803b02ba022432a8b330eaa003c6ff80fb0daa109441b403b8086010408a811f09a200f4021803b00d2171415486050162046c26e857b096a12bc345857b17be146c34c403b8a7601b402083df0076010c1608e390c1e0bbc2f986470ef21dcc392872918e500ee01d82810582040c2448e2080db0104004803b00da032c16080ab015201942d380a280db002408a806580ca0222034c069008e121427a80a280d31dec023803b0d21018e020815d00c500ee2e2803a80cb17240978f490cce003a031c2c30502010c09d405f99361e9a02cc4b50249010610f800f0081015e1e68130809f00bc0274001800207d202ac00103dd014600086ea809f0004061404580021eb201fc00110a900ce000884880630004411402980021eba013c0010f55005e000883a8027142c011400f801e02e401583db003e0bd400b802700ee378c04480310052004c16181c9168a033c09483a91d223d0c0318264806302e40078017004e01dc2f1801f05ea378c2be8d6b011604ac2788094805302e40078017004e01dc00f82f50afa00ac04485cb0d2e2ae4014864f16ca2abc647838f07ee04c2014c3db0172003c00b80270112007c17a8de30afa12c4334808b19d1009e00b800f0afa02e401580210182323c22e807f004e0934152823b005235ac31b80d28053036404585f315b9009e00080b9001e0084060807f01b2005c42380271ad6022c07485f3152a0cbc4fe40278002007c009826d0172003c01080c100fe195422f845d04fa2f6c06c85c90c3a0e9c1e0857d191e014431b804f108d005e0008847001e15f405c83db002e0084128825b01b203045ed85bf0ac6117403f802700da022c042861d0cb20cac32680571729009e3bd8032802f005c12a801f05ea003c5584017800202e401588a5003e0bd4423800f0afa0b0c00b80cf0d22249c4668a810b7a193c08e832f1bd219a42ee84f113e5005e000802b019e15f405c86910b7a22ec32a801304da22942f6801f108e003c1ed806d004e281c33485330c3a193400b8b9500ae181c2ef838b0655005e24b801708b60192013c57d017203fc0888ce8804300ac013401f801e02e401580d5003e03ec161825304ae37ca00fc00f00560354091802b01f50056000884702fe276a007c0010062211c0448655004209b400f857d017200ac00782a701f600540228091005200fc02a80590c52017c032c3c100a1017e04880210afa1a6428d85290a421cfc02f81c70dde04344aa405f804215f405c808d00e6) (ReplayFast.packedGroup 5 0x25c2f685f1024e1adc02380150e2e1a7c01883eb02b6075c18084588013004c00d856f00220114004800f0c52162c3ab802b0eea0064005860f0c862f1c17782f500ea02046d280710215002e0098033003614dc2b7858b0eaa1ca47ca80190012002c00840198d2e003e00980430012131c00885671a6600d401180370092006c2b780330b161d443808695001e00c447c8c88801f010c00881970a5600f435d40098026006c2b78011008a003400480510cd619c433a80bf03263152006c4b50005002600880d105ea010c00d80330012003425f80130ade19bc3638bab0c1e195403f400980220064068800f0011006629481f90d31003e009801b0ade162c3aa8be90e521d4438080330cde00ac01b800f009a1aec7d5803110ee062c5858d5700320d62007c01101a200ac083810517aa004c019801b0ade010c022800f00e6010401d405183ee1a62025c013003615bc68240438026101c00d8b130ea230fc025803f000e1e4a008c0430066004401f804b807a0f2a008c01b002e004400940438026006c2b780170066162c33787510eaa00ac380872917d200f40218047006206c4585800302ae195400285011f56012c090814e8097064407382fd07920d62023c6bb060600ea021c0130ade01062f68f6e807b004c00d856f0b161d543948f83006500ee04d8005062100e62c58bd70ea900b602680ff1dcd008635d83031ccd0066262814e8013000c00c803b096a0022006c00d022900660068124800300340004015801a00b2009c00d0071004629b8dcb0ea22d540f9400f80263d0a006c003001e0bd4006400f802200ac007848f019e087c24680210d22005433080ed06460cb401e800d08d2010405a85f309fa010c0238a8715062a142fe8de90b62012c2cc87670032248a023c5b9040a1bb4378870d0d4a011c56683b91bd2166420a40478c2e17ec00c83b880872b0c53f8ac51f1e16cc0294041801e00ac10f801100420c8c008848f005600f42348a05147e28e42d98a90807b00ac002403b9e8a04c201bc38d01e900d666e8130805b34b40984023871a2e0200fcbc50261007627c813080330e3413e40158cca003a008c02b000a02e46b98c251eda003405a857d093e21d4007821f05822e040088c031e8a016c08640118056001400684691c4601544d78a3d13750036015801f0172035407d821f0585002659d8130800f18c401f40058076001400380630012006c0468067001a00cc0088cff035e005a008c01b008a01e404683890486053c29b866f175a18647d58017001e024c64b80190dce0492006c08d00ce399a004c03b011e0234020800904ce)) (q (ReplayFast.packedGroup 4 0xc4000858b1242053c3a987550006021c1c28b350e4202042978faa800b004c31a86330016005c00d856f0012162c29b87530eaa000c59a8721000a021c7d58001029e00741c28bf10a5e0202000c0130012021c00d856f0b161d4c59a800100410016009802b0036002c00b8003000a15bc2c5875517d21d445aa8009008a00c46908057001a053c67b8c191f56055c2bd80390059003631280f718aa007a005c01300120f4463781a30402012c31480e51afa003401f40098026010c00d856f006600ac29b866f0b161d5439480090016195433d8bab0bda011a005c013002200240cb80330036002c2b7858b0eaa1ca401586910af63eac43b814f0fd2055c3e280a08013004c019801b001615bc2c587550e522fa43a9871d0ea200ac004803f0afe00a401380310d422c2c6ab84db0bde17c432a80250d2215ec7d5816709b2195c273815b029e201c0798b2b043e103430880af05861a8c05980fa8017004c307802b001200fc2288043003615bc019858b0ea21d5c3808c3f0eea002c1e080071b3a129c3208643059e17b464480470061002e0098033003615bc2c5860f001200fc22887530e3a11d4079802f0eae1dd43a88c3f008a02ec05b84bd0056010c0088029004e1a64314868f0f2635f47be86410c86144420680e5009e) (ReplayFast.packedGroup 1 0x130036002c00b8001007e001c2d240018026002c00b801b0ade0024002813f0e9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25653 : (runProg 6 (evenMask 217) (s25653,get4 s25653 0) p25653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6691 := (m.poolC false [53, 54] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h32 h40 h56 h60 h64 h78 h80 h84 h87 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s25653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z7293 u16 16) u80 80),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1780,(R u113 Z2708 113)⟩,⟨⟨Z178,(R (R Z5598 u32 32) u96 96),Z178,Z178⟩,⟨Z1096,(R Z7428 u40 40),Z1096,Z1096⟩,Z1976,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z333,(R (R (R Z6254 u16 16) u28 28) u80 80),Z333,Z333⟩,Z1266,Z2206,Z3572⟩,⟨⟨Z509,(R Z6940 u40 40),Z509,Z509⟩,Z1412,(R u45 (R u43 Z2393 43) 45),Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),(R (R Z7320 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,(R Z1858 u40 40),(R u126 Z2778 126)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z7591 u28 28) u40 40),Z1114,Z1114⟩,Z1995,Z3323⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z6394,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1306,(R u107 Z2233 107),Z3654⟩,⟨⟨(R u107 Z556 107),(R Z7016 u40 40),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1506,(R u113 Z2516 113),(R (R Z4082 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R (R Z7340 u16 16) u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1881,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z267,(R (R Z6038 u16 16) u80 80),Z267,Z267⟩,⟨(R Z1146 u94 94),Z7668,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2044 u111 111),Z3395⟩,⟨⟨(R Z405 u80 80),(R Z6662 u40 40),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1347,(R u107 Z2270 107),Z3712⟩,⟨⟨(R Z613 u80 80),(R (R Z7064 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1572,(R u113 Z2552 113),(R (R Z4330 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5248 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z7371 u16 16) u40 40) u80 80),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u109 Z1930 109),(R u126 Z2979 126)⟩,⟨⟨(R Z298 u78 78),Z6162,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1166 23),(R (R Z7756 u28 28) u40 40),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3463⟩,⟨⟨Z471,(R (R Z6885 u16 16) u80 80),Z471,Z471⟩,Z1389,(R u109 Z2317 109),Z3773⟩,⟨⟨(R u109 Z664 109),(R (R (R Z7182 u16 16) u40 40) u80 80),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1742,(R u113 Z2612 113),(R (R Z4516 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4741 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z1789 43),(R u113 Z2720 113)⟩,⟨⟨Z182,(R (R Z5611 u32 32) u96 96),Z182,Z182⟩,⟨(R u30 Z1100 30),Z7442,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z1982,(R u45 Z3125 45)⟩,⟨⟨(R Z347 u87 87),(R (R Z6278 u16 16) u80 80),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1281,(R u43 Z2216 43),Z3598⟩,⟨⟨(R u43 Z519 43),(R Z6965 u40 40),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u84 Z1453 84),(R (R Z2458 u16 16) u64 64),Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4981 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R (R Z7325 u16 16) u80 80),Z927,Z927⟩,Z1864,Z2787⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1125,(R Z7619 u40 40),Z1125,Z1125⟩,(R Z2018 u40 40),Z3339⟩,⟨⟨Z383,Z6474,Z383,Z383⟩,(R u30 Z1314 30),(R u107 Z2240 107),Z3672⟩,⟨⟨Z565,Z7032,Z565,Z565⟩,(R (R Z1516 u94 94) u125 125),(R u113 Z2521 113),(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z7347 u16 16) u40 40) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1887,Z2893⟩,⟨⟨Z273,Z6074,Z273,Z273⟩,⟨(R u23 Z1151 23),(R Z7674 u40 40),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2076,Z3405⟩,⟨⟨(R u65 Z434 65),Z6691,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1354 u94 94),(R u45 Z2298 45),Z3722⟩,⟨⟨(R Z617 u80 80),(R Z7112 u40 40),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u23 Z1589 23),(R u113 Z2556 113),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z5270 u32 32) u96 96),Z159,Z159⟩,⟨(R u84 Z1040 84),(R (R Z7379 u16 16) u80 80),(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1943,(R Z2996 u124 124)⟩,⟨⟨(R u23 Z306 23),Z6186,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1171 23),(R Z7803 u40 40),(R u23 Z1171 23),(R u23 Z1171 23)⟩,Z2176,Z3488⟩,⟨⟨Z477,(R (R Z6919 u16 16) u80 80),Z477,Z477⟩,Z1395,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3816⟩,⟨⟨(R Z693 u16 16),(R (R Z7186 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1754,(R u113 Z2617 113),(R (R Z4556 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4803 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z7303 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z1818 107),(R u56 Z2737 56)⟩,⟨⟨(R u84 Z186 84),(R (R Z5664 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,(R Z7451 u28 28),Z1105,Z1105⟩,Z1986,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R Z351 u87 87),Z6302,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1287,(R u43 Z2223 43),Z3620⟩,⟨⟨(R u43 Z531 43),Z6978,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u30 Z1468 30),(R u113 Z2506 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5013 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),(R (R Z7329 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1870,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z249,(R (R Z5768 u32 32) u96 96),Z249,Z249⟩,⟨Z1133,(R (R Z7646 u28 28) u40 40),Z1133,Z1133⟩,Z2028,Z3357⟩,⟨⟨Z391,(R Z6542 u28 28),Z391,Z391⟩,(R u30 Z1325 30),(R u60 (R u43 Z2245 43) 60),Z3682⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z7054 u16 16) u80 80),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u30 Z1525 30),(R u49 Z2528 49),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),(R (R Z7351 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u45 Z1892 45),(R u113 Z2934 113)⟩,⟨⟨Z285,Z6094,Z285,Z285⟩,⟨(R u23 Z1155 23),(R Z7693 u28 28),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R (R Z2096 u112 112) u120 120),Z3436⟩,⟨⟨(R u65 Z446 65),(R (R Z6732 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1359 u94 94),(R u45 Z2306 45),Z3758⟩,⟨⟨(R u45 Z627 45),(R Z7160 u40 40),(R u45 Z627 45),(R u45 Z627 45)⟩,(R u127 Z1617 127),Z2575,(R (R Z4473 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5444 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1067,(R (R (R Z7386 u16 16) u40 40) u80 80),Z1067,Z1067⟩,(R Z1965 u40 40),(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u23 Z314 23),Z6222,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1204 23),(R Z7819 u40 40),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2197,Z3496⟩,⟨⟨Z495,(R (R Z6925 u16 16) u80 80),Z495,Z495⟩,Z1400,(R u45 Z2333 45),Z3827⟩,⟨⟨(R Z748 u16 16),(R Z7228 u28 28),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1770,(R u60 (R u56 Z2639 56) 60),(R (R Z4563 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4859 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),(R (R Z7308 u16 16) u80 80),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u107 Z1830 107),(R u126 Z2768 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z5708 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1110 30),(R Z7476 u40 40),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z1991,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z356,Z6334,Z356,Z356⟩,Z1301,(R u107 Z2228 107),Z3637⟩,⟨⟨(R u107 Z547 107),Z7009,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u30 Z1473 30),(R u113 Z2511 113),(R (R Z4009 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5042 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R (R Z7336 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1877,(R u56 Z2841 56)⟩,⟨⟨Z261,Z5982,Z261,Z261⟩,⟨(R Z1142 u94 94),(R Z7661 u40 40),(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2035,Z3376⟩,⟨⟨(R Z401 u80 80),Z6638,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1337,(R u43 Z2249 43),Z3688⟩,⟨⟨Z594,(R (R Z7060 u16 16) u80 80),Z594,Z594⟩,(R (R (R u30 Z1541 30) u32 32) u62 62),(R u49 Z2532 49),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1032 84),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1913,(R u60 Z2960 60)⟩,⟨⟨(R Z294 u78 78),Z6114,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),Z7727,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3454⟩,⟨⟨Z460,(R (R (R Z6773 u16 16) u40 40) u80 80),Z460,Z460⟩,(R Z1383 u28 28),(R u45 Z2311 45),Z3762⟩,⟨⟨(R u109 Z657 109),(R (R Z7176 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2602 113),Z4484⟩⟩,⟨⟨⟨Z174,(R (R Z5466 u32 32) u96 96),Z174,Z174⟩,⟨(R Z1090 u87 87),Z7411,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1970,(R u107 Z3045 107)⟩,⟨⟨(R u23 Z320 23),(R (R Z6241 u16 16) u80 80),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u84 Z1239 84),Z2202,Z3538⟩,⟨⟨Z505,(R (R Z6929 u16 16) u80 80),Z505,Z505⟩,Z1408,(R u109 Z2360 109),Z3831⟩,⟨⟨Z767,(R (R Z7251 u28 28) u40 40),Z767,Z767⟩,Z1775,(R (R Z2675 u120 120) u124 124),(R (R Z4567 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z776 u111 111),(R (R Z7294 u16 16) u80 80),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1781,(R u113 Z2713 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z5608 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u30 Z1097 30),Z7429,(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z1979,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z335,(R (R Z6266 u16 16) u80 80),Z335,Z335⟩,Z1267,(R u43 Z2212 43),Z3574⟩,⟨⟨(R Z510 u78 78),Z6942,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u84 Z1441 84),(R u45 (R u43 Z2395 43) 45),Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),(R (R Z7321 u16 16) u80 80),(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1859 u40 40),Z2779⟩,⟨⟨(R u65 Z231 65),(R (R Z5753 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1115 30),Z7605,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z1996,Z3325⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z6454 u28 28),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,Z1307,(R u107 Z2234 107),Z3656⟩,⟨⟨(R u107 Z557 107),Z7018,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1509,(R u113 Z2517 113),(R (R Z4083 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5094 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),(R (R Z7341 u16 16) u80 80),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1884,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨Z268,Z6042,Z268,Z268⟩,⟨(R Z1147 u94 94),Z7669,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R Z2046 u111 111),Z3397⟩,⟨⟨Z406,Z6674,Z406,Z406⟩,Z1348,(R u107 Z2272 107),Z3715⟩,⟨⟨(R Z614 u80 80),(R (R Z7065 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u23 Z1583 23),(R u113 Z2553 113),(R (R Z4331 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5258 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),(R (R Z7372 u16 16) u80 80),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u109 Z1931 109),(R u126 Z2989 126)⟩,⟨⟨(R Z299 u78 78),(R (R Z6170 u16 16) u80 80),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1167 23),(R Z7759 u28 28),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3464⟩,⟨⟨Z472,(R Z6895 u40 40),Z472,Z472⟩,Z1390,(R u109 Z2322 109),Z3810⟩,⟨⟨(R Z665 u78 78),(R (R Z7183 u16 16) u80 80),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1746,(R u113 Z2613 113),(R Z4536 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4753 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z7299 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z1801 43),(R u113 Z2726 113)⟩,⟨⟨(R u84 Z183 84),(R (R (R Z5612 u32 32) u96 96) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1102,(R (R Z7447 u28 28) u40 40),Z1102,Z1102⟩,Z1983,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z348,(R (R Z6282 u16 16) u80 80),Z348,Z348⟩,Z1283,(R u43 Z2217 43),Z3601⟩,⟨⟨(R u43 Z522 43),Z6967,(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R Z1462 u96 96) u124 124),(R (R (R Z2459 u16 16) u40 40) u64 64),Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4992 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R (R (R Z7326 u16 16) u40 40) u80 80),Z934,Z934⟩,Z1866,(R u56 Z2790 56)⟩,⟨⟨(R u65 Z239 65),(R (R Z5761 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R Z7620 u40 40),Z1127,Z1127⟩,(R Z2020 u40 40),Z3351⟩,⟨⟨Z385,Z6478,Z385,Z385⟩,Z1315,(R (R u107 Z2241 107) u111 111),Z3674⟩,⟨⟨Z567,(R (R Z7037 u16 16) u80 80),Z567,Z567⟩,(R (R Z1517 u94 94) u125 125),(R u49 Z2524 49),(R (R (R Z4149 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5132 u78 78),Z87,Z87⟩,⟨(R u84 Z1025 84),(R (R Z7348 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1888,(R u49 Z2902 49)⟩,⟨⟨Z276,Z6082,Z276,Z276⟩,⟨(R u23 Z1152 23),(R Z7675 u40 40),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2079,Z3432⟩,⟨⟨(R u65 Z437 65),(R (R Z6715 u16 16) u80 80),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1355 u94 94),(R u45 Z2299 45),Z3733⟩,⟨⟨Z618,(R (R Z7131 u28 28) u40 40),Z618,Z618⟩,Z1610,(R u113 Z2557 113),(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5271 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1041 84),(R (R (R Z7383 u16 16) u40 40) u80 80),(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1950,Z2999⟩,⟨⟨(R u23 Z308 23),(R Z6194 u28 28),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1172 23),Z7808,(R u23 Z1172 23),(R u23 Z1172 23)⟩,Z2177,Z3491⟩,⟨⟨Z478,(R (R Z6920 u16 16) u80 80),Z478,Z478⟩,Z1397,Z2329,Z3817⟩,⟨⟨Z724,Z7191,Z724,Z724⟩,Z1755,Z2626,(R (R Z4557 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4828 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z7304 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z1819 107),(R u56 Z2746 56)⟩,⟨⟨(R u84 Z187 84),(R (R Z5665 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1106 30),(R Z7468 u40 40),(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z1988,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z352 u87 87),(R Z6310 u28 28),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1292,(R u43 Z2224 43),Z3632⟩,⟨⟨(R u43 Z532 43),Z6980,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u30 Z1470 30),(R u113 Z2507 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5014 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z970 84),(R (R Z7330 u16 16) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1874,(R u127 Z2827 127)⟩,⟨⟨Z251,(R (R (R Z5769 u32 32) u96 96) u112 112),Z251,Z251⟩,⟨Z1134,(R Z7647 u28 28),Z1134,Z1134⟩,Z2029,Z3359⟩,⟨⟨Z392,(R Z6550 u28 28),Z392,Z392⟩,(R u30 Z1326 30),(R u43 Z2246 43),Z3683⟩,⟨⟨(R Z589 u28 28),(R (R Z7055 u16 16) u80 80),(R Z589 u28 28),(R Z589 u28 28)⟩,(R u30 Z1527 30),(R u49 Z2529 49),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1029 84),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u45 Z1899 45),(R Z2942 u125 125)⟩,⟨⟨Z286,Z6102,Z286,Z286⟩,⟨(R u23 Z1156 23),(R Z7694 u28 28),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R (R Z2099 u112 112) u120 120),Z3437⟩,⟨⟨(R u65 Z449 65),(R (R Z6767 u16 16) u80 80),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1360,(R u45 Z2307 45),Z3759⟩,⟨⟨(R u45 Z628 45),(R (R Z7173 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,(R (R Z1619 u87 87) u96 96),(R u49 Z2578 49),(R (R Z4474 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5454 u32 32) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1076,(R (R Z7388 u16 16) u80 80),Z1076,Z1076⟩,(R Z1966 u40 40),(R u107 Z3041 107)⟩,⟨⟨Z315,Z6226,Z315,Z315⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z7833 u40 40),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,Z2198,Z3498⟩,⟨⟨Z499,(R (R (R Z6926 u16 16) u40 40) u80 80),Z499,Z499⟩,Z1403,(R u45 Z2334 45),Z3828⟩,⟨⟨(R Z749 u16 16),(R Z7232 u40 40),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1771,(R u60 (R u56 Z2645 56) 60),(R (R Z4564 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4860 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R (R Z7312 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1833,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z5709 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R (R Z7525 u28 28) u40 40),Z1111,Z1111⟩,Z1992,Z3317⟩,⟨⟨Z359,Z6338,Z359,Z359⟩,Z1302,(R u107 Z2229 107),Z3639⟩,⟨⟨(R u107 Z548 107),Z7011,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u30 Z1475 30),(R u113 Z2512 113),(R (R Z4012 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z7337 u16 16) u40 40) u80 80),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1878,(R u56 Z2844 56)⟩,⟨⟨Z262,Z6014,Z262,Z262⟩,⟨(R Z1143 u94 94),Z7662,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2038,Z3378⟩,⟨⟨Z402,Z6642,Z402,Z402⟩,Z1341,(R u60 (R u43 Z2250 43) 60),Z3707⟩,⟨⟨Z605,(R (R Z7061 u16 16) u80 80),Z605,Z605⟩,(R (R (R u30 Z1542 30) u32 32) u62 62),(R u113 Z2549 113),(R (R Z4214 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5166 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1033 84),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u109 Z1918 109),(R u60 Z2962 60)⟩,⟨⟨(R Z295 u78 78),Z6122,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1161 23),(R Z7743 u28 28),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 (R u43 Z2115 43) 45),Z3458⟩,⟨⟨Z463,(R (R Z6776 u16 16) u80 80),Z463,Z463⟩,(R Z1384 u28 28),(R u45 Z2312 45),Z3763⟩,⟨⟨(R u109 Z659 109),(R (R Z7177 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2603 113),(R (R Z4513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5467 u32 32) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1091 u87 87),(R Z7417 u40 40),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1972,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z328,(R (R Z6242 u16 16) u80 80),Z328,Z328⟩,(R (R (R Z1251 u87 87) u96 96) u120 120),Z2203,Z3543⟩,⟨⟨(R Z506 u78 78),(R (R Z6930 u16 16) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1409,(R u126 (R u109 Z2361 109) 126),Z3842⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7255 u28 28),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1776,Z2681,(R (R Z4568 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4592,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z7295 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1782,(R u113 Z2714 113)⟩,⟨⟨Z180,(R (R Z5609 u32 32) u96 96),Z180,Z180⟩,⟨Z1098,Z7430,Z1098,Z1098⟩,Z1980,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z341,(R (R (R Z6270 u16 16) u40 40) u80 80),Z341,Z341⟩,Z1275,(R u43 Z2213 43),Z3575⟩,⟨⟨(R Z511 u78 78),Z6954,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1442,(R (R Z2456 u40 40) u64 64),Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4927 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z923 84),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1862 u40 40),(R u126 Z2780 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z5754 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,Z7607,Z1122,Z1122⟩,Z2008,Z3328⟩,⟨⟨Z380,Z6466,Z380,Z380⟩,(R u30 Z1312 30),(R u107 Z2238 107),Z3658⟩,⟨⟨(R u107 Z558 107),(R Z7022 u40 40),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1514 u94 94) u125 125),(R u113 Z2518 113),(R (R Z4084 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5096 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1885,(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨Z270,Z6054,Z270,Z270⟩,⟨(R u23 Z1149 23),Z7670,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R Z2047 u111 111),Z3399⟩,⟨⟨(R u1 Z414 1),Z6678,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1349,(R u107 Z2277 107),Z3716⟩,⟨⟨Z615,(R Z7076 u40 40),Z615,Z615⟩,Z1584,(R u113 Z2554 113),(R (R Z4332 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5268 u32 32) u96 96),Z139,Z139⟩,⟨(R u84 Z1038 84),(R (R Z7373 u16 16) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z1936 109),(R u126 Z2990 126)⟩,⟨⟨Z300,Z6174,Z300,Z300⟩,⟨(R u23 Z1168 23),(R Z7760 u28 28),(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2155,Z3465⟩,⟨⟨Z474,(R (R Z6901 u16 16) u80 80),Z474,Z474⟩,Z1393,(R u109 Z2324 109),Z3813⟩,⟨⟨(R u30 Z688 30),(R (R Z7184 u16 16) u80 80),(R u30 Z688 30),(R u30 Z688 30)⟩,Z1748,(R u113 Z2614 113),(R (R Z4553 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7301 u16 16) u40 40) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z1802 43),(R Z2731 u125 125)⟩,⟨⟨(R u84 Z184 84),(R (R Z5653 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1103 30),(R Z7449 u28 28),(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1984,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z6286 u16 16) u80 80),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1284,(R u43 Z2219 43),Z3602⟩,⟨⟨(R u43 Z525 43),Z6975,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1466,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5002 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R (R Z7327 u16 16) u80 80),Z936,Z936⟩,Z1867,(R u56 Z2793 56)⟩,⟨⟨Z244,(R (R Z5762 u32 32) u96 96),Z244,Z244⟩,⟨Z1128,(R Z7633 u28 28),Z1128,Z1128⟩,(R Z2021 u40 40),Z3352⟩,⟨⟨Z386,Z6486,Z386,Z386⟩,Z1317,(R u43 Z2243 43),Z3675⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z7047 u40 40),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1518 u125 125),(R u49 Z2525 49),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1026 84),(R (R Z7349 u16 16) u80 80),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1889,(R u113 Z2921 113)⟩,⟨⟨Z277,Z6086,Z277,Z277⟩,⟨(R u23 Z1153 23),Z7678,(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2082,Z3433⟩,⟨⟨(R u65 Z440 65),Z6723,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1356 u94 94),(R u45 Z2300 45),Z3735⟩,⟨⟨(R u45 Z622 45),(R Z7158 u40 40),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u127 Z1611 127),(R u113 Z2558 113),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5272 u32 32) u96 96) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1042,(R (R (R Z7384 u16 16) u40 40) u80 80),Z1042,Z1042⟩,Z1962,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z309,Z6214,Z309,Z309⟩,⟨(R u23 Z1174 23),Z7809,(R u23 Z1174 23),(R u23 Z1174 23)⟩,Z2178,Z3493⟩,⟨⟨Z488,(R (R (R Z6922 u16 16) u28 28) u80 80),Z488,Z488⟩,Z1398,(R u45 Z2330 45),Z3823⟩,⟨⟨(R Z746 u16 16),(R Z7192 u28 28),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1756,Z2628,(R (R Z4560 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4839 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R (R Z7305 u16 16) u80 80),Z883,Z883⟩,(R u107 Z1827 107),(R u56 Z2750 56)⟩,⟨⟨Z194,(R (R Z5666 u32 32) u96 96),Z194,Z194⟩,⟨Z1107,(R Z7474 u40 40),Z1107,Z1107⟩,Z1989,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z353,Z6318,Z353,Z353⟩,Z1293,(R u43 Z2225 43),Z3633⟩,⟨⟨(R u107 Z542 107),(R (R Z6995 u28 28) u40 40),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u30 Z1471 30),(R u113 Z2508 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5015 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z971 84),(R (R Z7332 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1875,(R u127 Z2830 127)⟩,⟨⟨Z256,(R (R (R Z5774 u32 32) u96 96) u112 112),Z256,Z256⟩,⟨Z1137,(R Z7648 u28 28),Z1137,Z1137⟩,Z2032,Z3373⟩,⟨⟨Z395,(R Z6554 u28 28),Z395,Z395⟩,Z1335,(R u43 Z2247 43),Z3684⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z7056 u16 16) u80 80),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u30 Z1536 30),(R u49 Z2530 49),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u45 Z1904 45),Z2946⟩,⟨⟨Z289,(R (R Z6106 u16 16) u80 80),Z289,Z289⟩,⟨(R u23 Z1158 23),Z7707,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R (R Z2100 u112 112) u120 120),Z3439⟩,⟨⟨Z455,(R (R (R Z6769 u16 16) u28 28) u80 80),Z455,Z455⟩,(R Z1381 u28 28),(R u45 Z2309 45),Z3760⟩,⟨⟨(R u45 Z634 45),(R (R Z7174 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2579 49),(R (R Z4475 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,(R (R Z5464 u32 32) u96 96),Z172,Z172⟩,⟨Z1077,(R (R Z7389 u16 16) u80 80),Z1077,Z1077⟩,(R Z1967 u40 40),(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u23 Z316 23),(R (R Z6234 u16 16) u80 80),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z7834 u40 40),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,Z2199,Z3517⟩,⟨⟨Z500,(R (R Z6927 u16 16) u80 80),Z500,Z500⟩,Z1404,(R u45 Z2336 45),Z3829⟩,⟨⟨Z750,Z7233,Z750,Z750⟩,Z1772,(R u84 Z2664 84),(R (R Z4565 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4861 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R (R (R Z7314 u16 16) u40 40) u80 80),Z908,Z908⟩,Z1837,Z2770⟩,⟨⟨(R u65 Z225 65),(R (R Z5710 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1112 30),(R Z7552 u40 40),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z1993,Z3319⟩,⟨⟨Z365,Z6358,Z365,Z365⟩,Z1304,(R u107 Z2230 107),Z3641⟩,⟨⟨(R u107 Z551 107),Z7012,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1503,(R u113 Z2513 113),Z4078⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5066 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R (R Z7338 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1879,(R u56 Z2847 56)⟩,⟨⟨Z263,Z6018,Z263,Z263⟩,⟨Z1144,Z7663,Z1144,Z1144⟩,Z2041,Z3392⟩,⟨⟨(R Z403 u80 80),(R Z6654 u40 40),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1342,(R u43 Z2251 43),Z3708⟩,⟨⟨Z607,(R (R (R Z7062 u16 16) u40 40) u80 80),Z607,Z607⟩,(R (R u30 Z1544 30) u62 62),(R u113 Z2550 113),(R (R Z4216 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5212 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1034 84),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u109 Z1924 109),(R Z2971 u62 62)⟩,⟨⟨Z296,(R Z6130 u28 28),Z296,Z296⟩,⟨(R u23 Z1164 23),(R (R Z7754 u28 28) u40 40),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3460⟩,⟨⟨Z466,Z6810,Z466,Z466⟩,(R Z1385 u28 28),(R u109 Z2314 109),Z3764⟩,⟨⟨(R u109 Z660 109),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2604 113),(R (R Z4514 u32 32) u96 96)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5468 u32 32) u96 96) u112 112),Z176,Z176⟩,⟨(R Z1094 u87 87),Z7419,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1973,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z330,(R (R Z6246 u16 16) u80 80),Z330,Z330⟩,Z1254,Z2204,Z3553⟩,⟨⟨(R Z507 u78 78),Z6933,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1410,(R u126 (R u109 Z2363 109) 126),Z3847⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7278 u40 40),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1778,(R u49 Z2682 49),(R (R (R Z4569 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4628,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z7296 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1784,(R u113 Z2719 113)⟩,⟨⟨(R u84 Z181 84),(R (R Z5610 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1099,Z7431,Z1099,Z1099⟩,Z1981,(R u45 Z3124 45)⟩,⟨⟨Z344,(R (R Z6274 u16 16) u80 80),Z344,Z344⟩,Z1279,(R u43 Z2214 43),Z3578⟩,⟨⟨Z512,Z6959,Z512,Z512⟩,(R u84 Z1447 84),(R (R Z2457 u16 16) u40 40),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4956 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z7324 u16 16) u80 80),Z926,Z926⟩,(R Z1863 u40 40),(R Z2783 u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z5755 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,(R Z7618 u40 40),Z1124,Z1124⟩,(R Z2017 u40 40),Z3337⟩,⟨⟨Z382,(R Z6470 u40 40),Z382,Z382⟩,(R u30 Z1313 30),(R u107 Z2239 107),Z3661⟩,⟨⟨Z559,(R Z7023 u40 40),Z559,Z559⟩,(R (R Z1515 u94 94) u125 125),(R u113 Z2519 113),Z4092⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),(R (R Z7345 u16 16) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1886,(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨⟨Z272,(R Z6062 u28 28),Z272,Z272⟩,⟨(R u23 Z1150 23),(R Z7673 u40 40),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R Z2048 u111 111),Z3401⟩,⟨⟨Z429,Z6690,Z429,Z429⟩,Z1353,(R (R Z2294 u112 112) u124 124),Z3718⟩,⟨⟨(R Z616 u80 80),(R Z7101 u40 40),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u23 Z1586 23),(R u113 Z2555 113),(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5269 u32 32) u96 96),Z141,Z141⟩,⟨(R u84 Z1039 84),(R (R (R Z7377 u16 16) u40 40) u80 80),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1939,(R u126 Z2991 126)⟩,⟨⟨(R u23 Z303 23),Z6178,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1169 23),(R Z7763 u28 28),(R u23 Z1169 23),(R u23 Z1169 23)⟩,Z2175,Z3467⟩,⟨⟨Z475,(R (R Z6917 u16 16) u80 80),Z475,Z475⟩,Z1394,(R u109 Z2326 109),Z3814⟩,⟨⟨(R u30 Z691 30),(R (R Z7185 u16 16) u80 80),(R u30 Z691 30),(R u30 Z691 30)⟩,Z1749,(R u113 Z2616 113),(R (R Z4554 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4774 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z7302 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1815 107),Z2734⟩,⟨⟨Z185,(R (R Z5663 u32 32) u96 96),Z185,Z185⟩,⟨(R u30 Z1104 30),(R Z7450 u28 28),(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z1985,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R Z350 u87 87),Z6294,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1286,(R u43 Z2222 43),Z3613⟩,⟨⟨(R u43 Z530 43),(R Z6976 u40 40),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u30 Z1467 30),(R u49 Z2505 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5012 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z953 23),(R (R Z7328 u16 16) u80 80),(R u23 Z953 23),(R u23 Z953 23)⟩,Z1869,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨Z247,(R (R (R Z5763 u32 32) u96 96) u112 112),Z247,Z247⟩,⟨Z1131,(R Z7637 u40 40),Z1131,Z1131⟩,Z2026,Z3353⟩,⟨⟨Z389,(R Z6538 u28 28),Z389,Z389⟩,(R u30 Z1324 30),(R u43 Z2244 43),Z3680⟩,⟨⟨(R Z587 u16 16),(R (R Z7053 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u30 Z1524 30),(R u49 Z2526 49),(R (R (R Z4151 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5142 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1027 84),(R (R Z7350 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1890,(R u113 Z2928 113)⟩,⟨⟨Z283,Z6090,Z283,Z283⟩,⟨(R u23 Z1154 23),Z7680,(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2088,Z3434⟩,⟨⟨(R u65 Z443 65),(R Z6725 u40 40),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1358 u94 94),(R u45 Z2301 45),Z3756⟩,⟨⟨(R u45 Z625 45),(R Z7159 u40 40),(R u45 Z625 45),(R u45 Z625 45)⟩,(R u127 Z1614 127),Z2574,Z4440⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5433 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1057 23),(R (R (R Z7385 u16 16) u40 40) u80 80),(R u23 Z1057 23),(R u23 Z1057 23)⟩,(R Z1964 u40 40),(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u23 Z310 23),Z6218,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1201,Z7812,Z1201,Z1201⟩,Z2195,Z3495⟩,⟨⟨Z489,(R (R Z6924 u16 16) u80 80),Z489,Z489⟩,Z1399,(R u45 Z2331 45),Z3826⟩,⟨⟨(R Z747 u16 16),Z7200,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1768,(R u60 (R u56 Z2633 56) 60),(R (R Z4561 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4849 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),(R (R Z7307 u16 16) u80 80),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u107 Z1828 107),(R Z2759 u62 62)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1109 30),(R Z7475 u40 40),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z1990,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z354,Z6330,Z354,Z354⟩,Z1296,(R u107 Z2226 107),Z3635⟩,⟨⟨(R u107 Z545 107),(R Z6997 u28 28),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u30 Z1472 30),(R u113 Z2509 113),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1876,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z258,(R (R Z5966 u16 16) u80 80),Z258,Z258⟩,⟨Z1140,(R Z7649 u28 28),Z1140,Z1140⟩,Z2034,Z3375⟩,⟨⟨(R Z400 u80 80),(R Z6562 u28 28),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1336,(R u60 (R u43 Z2248 43) 60),Z3686⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z7058 u16 16) u28 28) u80 80),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R (R u30 Z1540 30) u32 32),(R u49 Z2531 49),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1031 84),(R (R (R (R Z7356 u16 16) u28 28) u40 40) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z1910 45),(R u60 Z2949 60)⟩,⟨⟨Z292,Z6110,Z292,Z292⟩,⟨(R u23 Z1159 23),Z7708,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R (R Z2101 u112 112) u120 120),Z3452⟩,⟨⟨Z459,(R (R Z6771 u16 16) u80 80),Z459,Z459⟩,(R Z1382 u28 28),(R u45 Z2310 45),Z3761⟩,⟨⟨(R u45 Z637 45),(R (R Z7175 u16 16) u80 80),(R u45 Z637 45),(R u45 Z637 45)⟩,(R u49 (R u1 Z1697 1) 49),(R u49 Z2588 49),(R (R Z4476 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5465 u32 32) u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1089 u87 87),(R (R Z7392 u16 16) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R Z1969 u40 40),(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u23 Z319 23),(R (R Z6238 u16 16) u80 80),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u56 Z1217 56),(R Z7837 u40 40),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2201,Z3536⟩,⟨⟨Z501,(R (R Z6928 u16 16) u80 80),Z501,Z501⟩,Z1407,(R u45 Z2338 45),Z3830⟩,⟨⟨Z764,Z7246,Z764,Z764⟩,Z1774,(R u84 Z2670 84),(R (R Z4566 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4862 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z920 84),(R (R Z7317 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1853,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z5711 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1113 30),Z7584,(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z1994,Z3321⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z6362 u28 28),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,Z1305,(R u107 Z2232 107),Z3653⟩,⟨⟨(R u107 Z554 107),Z7013,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1504,(R u113 Z2515 113),(R (R Z4081 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5091 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),(R (R Z7339 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1880,(R u56 Z2853 56)⟩,⟨⟨Z265,Z6034,Z265,Z265⟩,⟨(R Z1145 u94 94),Z7664,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R Z2043 u111 111),Z3394⟩,⟨⟨(R Z404 u80 80),(R Z6658 u40 40),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1343,(R u60 (R u43 Z2252 43) 60),Z3710⟩,⟨⟨(R Z612 u80 80),(R (R Z7063 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R u30 Z1545 30) u32 32) u62 62),(R u113 Z2551 113),(R (R Z4329 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5237 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u109 Z1925 109),(R u126 Z2978 126)⟩,⟨⟨(R Z297 u78 78),Z6142,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1165 23),(R (R Z7755 u28 28) u40 40),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u109 (R u107 Z2139 107) 109),Z3462⟩,⟨⟨Z470,Z6834,Z470,Z470⟩,Z1387,(R u109 Z2315 109),Z3765⟩,⟨⟨(R u109 Z663 109),(R (R Z7180 u16 16) u80 80),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1731,(R u113 Z2605 113),(R (R Z4515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5588 u32 32) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1095,Z7427,Z1095,Z1095⟩,Z1975,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z331,(R (R Z6250 u16 16) u80 80),Z331,Z331⟩,Z1255,Z2205,Z3560⟩,⟨⟨(R Z508 u78 78),Z6934,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1411,(R u45 (R u43 Z2383 43) 45),Z3854⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7280 u40 40),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1779,(R u49 Z2688 49),(R (R (R Z4570 u32 32) u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25653 ok25653)
