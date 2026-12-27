import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 1080973869248479278) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 122606956314666) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1153025967607234572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 107215270019136) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1062965521945559082) (lf 16711885013) (lf 16711885013)) (node (lf 974963) (lf 1098969579281874982) (lf 974963) (lf 974963))) (node (node (lf 483355) (lf 954873077803057187) (lf 483355) (lf 483355)) (node (lf 106115691389105) (lf 9298086864632337252424) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 1062972120357503038) (lf 1990851) (lf 1990851)) (node (lf 7986864191) (lf 747687702123823140) (lf 7986864191) (lf 7986864191))) (node (node (lf 837764100167843978) (lf 105564659613760) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769480) (lf 116012436488272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 828753600028540966) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 9002947953457562779696) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443023509) (lf 1135023662652096558) (lf 16443023509) (lf 16443023509)) (node (lf 1990867) (lf 17181597856) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 8781442890692871716878) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 647183) (lf 102258474074147) (lf 647183) (lf 647183)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 1004417077924724784) (lf 2056415) (lf 2056415)) (node (lf 13872496542763149099064) (lf 1044931881311469616) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 19193643034) (lf 1008919579315667022) (lf 19193643034) (lf 19193643034)) (node (lf 581699) (lf 1117009263874179148) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 140753059340392) (lf 15638241445) (lf 15638241445)) (node (lf 1157563659344281824) (lf 8560226089090658467876) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1062946280693907620) (lf 131952938975308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 1004403881369075724) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314408036) (lf 882803392626851890) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244349) (lf 140749836877880) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091751) (lf 864791189114060854) (lf 105015777091751) (lf 105015777091751)) (node (lf 680007) (lf 1004396186532397094) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 1153052356020912142) (lf 16443662515) (lf 16443662515))) (node (node (lf 149536802717708) (lf 138551552344110) (lf 149536802717708) (lf 149536802717708)) (node (lf 4362592315) (lf 9298059838636526469184) (lf 4362592315) (lf 4362592315)) (node (lf 1827023) (lf 1071979318806954034) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812229816) (lf 1071957877122252856) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11611185285) (lf 1135043458626453624) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 747675612596191246) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 1153018273038991402) (lf 3416479) (lf 3416479))) (node (node (lf 61026049810471) (lf 1135039059036438640) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758518798) (lf 1004396184921784334) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211051) (lf 17180983356) (lf 7584211051) (lf 7584211051)) (node (lf 3342663) (lf 936853181466918972) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960357789828) (lf 3408255) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 9150512902146787754038) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 1098994318696153126) (lf 1630359) (lf 1630359)) (node (lf 16980549875) (lf 936838893184614436) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408787) (lf 900825483422728227) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405495) (lf 8855446067257749012544) (lf 106115691405495) (lf 106115691405495)) (node (lf 876645) (lf 140751649833016) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 1098986071956291652) (lf 2072701) (lf 2072701))) (node (node (lf 7046832167) (lf 927841590339813430) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 116009617915942) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 104464343171134) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424537) (lf 855780690384879664) (lf 3424537) (lf 3424537))) (node (node (lf 7583834161) (lf 954865381221548078) (lf 7583834161) (lf 7583834161)) (node (lf 44535523156041) (lf 1004393986301149204) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 720654015100207116) (lf 131407344877774) (lf 131407344877774)) (node (lf 3539279) (lf 1153052359644790852) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 133603213631667) (lf 116553870311470) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 101165807853624) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363561) (lf 792721504877281294) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7453250302387237781643) (lf 116561320181844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 7600959380553625829434) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454554312) (lf 1098994318964588586) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130791) (lf 93469226270762) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 1080973872671359048) (lf 12550627475) (lf 12550627475)) (node (lf 141300197744817) (lf 8855446071655795523656) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 950373883738456132) (lf 7852597349) (lf 7852597349)) (node (lf 210014640652350) (lf 792723698397610020) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1053944578863022218) (lf 1080969475228827712) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7181279307) (lf 129756533162092) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 828755799051796522) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 1153049059767681072) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 134152365310100) (lf 1117024657037197358) (lf 134152365310100) (lf 134152365310100)) (node (lf 64327135043605) (lf 1004396186398179364) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 1153022669206519822) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301723143) (lf 109962102112302) (lf 5301723143) (lf 5301723143)) (node (lf 1126004372998078618) (lf 8855446063959214129210) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 1071979318672736304) (lf 1728667) (lf 1728667)) (node (lf 141303956300009) (lf 140749300826160) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15101075617) (lf 1008922877850550356) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 1135030259721961548) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 140753327775852) (lf 16443547845) (lf 16443547845)) (node (lf 1157561459784024256) (lf 792724797909237798) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1062946280693858444) (lf 1008919577772163150) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59929625468941) (lf 950367282910494732) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 855785093397463096) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 9002866893062316474424) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 8855301946572114755638) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 950360687585460262) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 1044923084413141012) (lf 2007157) (lf 2007157))) (node (node (lf 149538950479884) (lf 1008913531129298998) (lf 149538950479884) (lf 149538950479884)) (node (lf 4362592303) (lf 1080969471202000960) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802136) (lf 950363987328352312) (lf 193520556802136) (lf 193520556802136)) (node (lf 2056315) (lf 114359947362364) (lf 2056315) (lf 2056315))) (node (node (lf 3691372583) (lf 109962706092078) (lf 3691372583) (lf 3691372583)) (node (lf 15503794375) (lf 9298276022413756923988) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 936826796946096142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 1062942977796046890) (lf 3293453) (lf 3293453))) (node (node (lf 61027123585063) (lf 900819985864507438) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967751) (lf 950360685974847502) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960527) (lf 140750240153662) (lf 7449960527) (lf 7449960527)) (node (lf 3457353) (lf 140751447654460) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 466999) (lf 9298113876334496874550) (lf 466999) (lf 466999)) (node (lf 6510288981) (lf 950356289807319082) (lf 6510288981) (lf 6510288981)) (node (lf 16980582645) (lf 1098968479770247204) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295408773) (lf 107215269232704) (lf 14295408773) (lf 14295408773)) (node (lf 12886466746) (lf 9298239982621621616704) (lf 12886466746) (lf 12886466746)) (node (lf 106994141370981130044981282) (lf 116012436029500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329235005) (lf 1071971071261786192) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7046897701) (lf 1116992774689718326) (lf 7046897701) (lf 7046897701)) (node (lf 128107132035269) (lf 116010289004592) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 129753110610028) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 140749300006960) (lf 3359007) (lf 3359007))) (node (node (lf 12886352044) (lf 1135009369000722478) (lf 12886352044) (lf 12886352044)) (node (lf 53331750412361) (lf 950360686377500692) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 936836692819181580) (lf 62129856946225) (lf 62129856946225)) (node (lf 3473749) (lf 1153049061915164752) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 12416606357) (lf 954876376337989678) (lf 12416606357) (lf 12416606357)) (node (lf 123159329751240) (lf 104464342736958) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303419363505) (lf 936836692953399310) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11610988683) (lf 123158389948512) (lf 11610988683) (lf 11610988683)) (node (lf 34638576115755) (lf 9298059835337991585850) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 950360688256548912) (lf 680011) (lf 680011)) (node (lf 1117028513516142774) (lf 1098971778305130538) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10403094669) (lf 113262784528460) (lf 10403094669) (lf 10403094669)) (node (lf 141300197695649) (lf 9298239987019668127816) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693637) (lf 1044957723055947856) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751809) (lf 7010591500505180471332) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 95119232770189) (lf 954873083708735560) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 17181597832) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 96766150541360) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 1153055656837546032) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 31339772796967) (lf 7379535399074901999670) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 122606552842276) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464106941382832) (lf 7674701296663068655630) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113259295359110) (lf 116561319460910) (lf 113259295359110) (lf 113259295359110)) (node (lf 173727132655674) (lf 9298239979323086733370) (lf 173727132655674) (lf 173727132655674)) (node (lf 1126021966727823514) (lf 950360688390766642) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 141303956283577) (lf 1044932980823097394) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 8265096221399022469198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 639588122027474956) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907))) (node (node (lf 61026184060971) (lf 1008922876307046484) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 1062965519932293132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 1062950676256882744) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506497) (lf 8707800052675719594040) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777815) (lf 1004407181648838694) (lf 1777815) (lf 1777815)) (node (lf 68727329300565) (lf 1153022669609173012) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013707411) (lf 900827140340645946) (lf 12013707411) (lf 12013707411)) (node (lf 4228341815) (lf 8265069192104676802624) (lf 4228341815) (lf 4228341815)) (node (lf 123709622460577) (lf 1004417078461595704) (lf 123709622460577) (lf 123709622460577)) (node (lf 8255332411) (lf 17181179964) (lf 8255332411) (lf 8255332411))) (node (node (lf 126456052375714) (lf 123156845821998) (lf 126456052375714) (lf 126456052375714)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 8121098345) (lf 936830095480979476) (lf 8121098345) (lf 8121098345)) (node (lf 3440913) (lf 7674647272159237783600) (lf 3440913) (lf 3440913))) (node (node (lf 91277957943850287122137102) (lf 1008906378532012078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 950367283044712462) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 1062963870396416080) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391821) (lf 140753326932028) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2885804043) (lf 100067102187574) (lf 2885804043) (lf 2885804043)) (node (lf 8120705081) (lf 9150666024534118629430) (lf 8120705081) (lf 8120705081)) (node (lf 6510288969) (lf 1004403883382341674) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 801732003874881574) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 18790940692) (lf 1008911880586788928) (lf 18790940692) (lf 18790940692)) (node (lf 35738356260921) (lf 1008916274136842312) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 129757338239036) (lf 1876163) (lf 1876163)) (node (lf 14020088513050138345532) (lf 1071984265401319528) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10994520702000933650442) (lf 102266124730426) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595131529) (lf 101164197240888) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 747687707224096804) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490079) (lf 8781505959779352690736) (lf 3490079) (lf 3490079))) (node (node (lf 131954281685164) (lf 954868679756480558) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223439) (lf 1044951121959649300) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 7674638245168773726220) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 1153055658985029712) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 16443138197) (lf 1135020364117164078) (lf 16443138197) (lf 16443138197)) (node (lf 1728595) (lf 116012436684880) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 140748226936846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 122891) (lf 138550009159804) (lf 122891) (lf 122891)) (node (lf 105015911276715) (lf 1080966172667117626) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 1004407182319927344) (lf 614427) (lf 614427)) (node (lf 13872496543863466164312) (lf 96767761154096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10738679948) (lf 136350381572172) (lf 10738679948) (lf 10738679948)) (node (lf 1153027620231119008) (lf 1117005965339246668) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 1062977069569114216) (lf 6778560549) (lf 6778560549)) (node (lf 141303956250849) (lf 1062939679261163556) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 130304007577765) (lf 1135017068803883080) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 950352989259120652) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 1062946278210371632) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522871) (lf 1153051258925187122) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544570728486) (lf 8855274924974350483510) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098997070630109332) (lf 1071979317867429924) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852679219) (lf 1153029266276384782) (lf 7852679219) (lf 7852679219))) (node (node (lf 3288457229) (lf 131954482479150) (lf 3288457229) (lf 3288457229)) (node (lf 173731159212093) (lf 7822320312737077985344) (lf 173731159212093) (lf 173731159212093)) (node (lf 6241820749) (lf 950373882530496562) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185273) (lf 882806692772347960) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 954873085387358340) (lf 9298167932724164952142) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 936825697434468364) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 140748628918310) (lf 3293443) (lf 3293443))) (node (node (lf 61027123601455) (lf 1080987067414872160) (lf 61027123601455) (lf 61027123601455)) (node (lf 61028197556295) (lf 122606285078542) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152620) (lf 107761266884668) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3227973) (lf 8781713129760258621496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 1080963973643862070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 1044957720237375526) (lf 1827015) (lf 1827015)) (node (lf 13724936103172250566740) (lf 801730904363253796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5704425491) (lf 1008913531397734458) (lf 5704425491) (lf 5704425491)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976446263456) (lf 1062972119954849848) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 16980598971) (lf 1071961175657136190) (lf 16980598971) (lf 16980598971))) (node (node (lf 3288653861) (lf 837769597792239670) (lf 3288653861) (lf 3288653861)) (node (lf 12101532535098593321030) (lf 116008409956372) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803303) (lf 96767761776688) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 7674674293757002055728) (lf 3277077) (lf 3277077))) (node (node (lf 4362477615) (lf 864793387331960878) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297806) (lf 1071979316391034894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957436268774) (lf 140753058725992) (lf 131957436268774) (lf 131957436268774)) (node (lf 3539277) (lf 1153049060707205182) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10403029131) (lf 102266125443130) (lf 10403029131) (lf 10403029131)) (node (lf 16711622839) (lf 864793388137316410) (lf 16711622839) (lf 16711622839)) (node (lf 729161) (lf 950367284923760682) (lf 729161) (lf 729161)) (node (lf 9298276040563618513108) (lf 936839992696242214) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 18791202872) (lf 1116999922857476160) (lf 18791202872) (lf 18791202872)) (node (lf 11806208975238779568176) (lf 7822347338732888768584) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 17181696060) (lf 1892547) (lf 1892547)) (node (lf 140754468946164) (lf 1099008062188847212) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 102815948431499) (lf 1080966176693944378) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 14966390844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 936838891574001700) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1153029268558086192) (lf 3260709) (lf 3260709))) (node (node (lf 11289920813158002606098) (lf 1135012667535654958) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436448841) (lf 122606553661476) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992464) (lf 7674674273965792755724) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3440987) (lf 1153055660595642472) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 12550824083) (lf 1117002666804314158) (lf 12550824083) (lf 12550824083)) (node (lf 6510223433) (lf 116010289201200) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 1153055654421626892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13624270987) (lf 11544059980) (lf 13624270987) (lf 13624270987)) (node (lf 34638710399027) (lf 9150449853951027707962) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 1062972119015325738) (lf 15101272265) (lf 15101272265)) (node (lf 974951) (lf 140748629737510) (lf 974951) (lf 974951))) (node (node (lf 1269907) (lf 954873077803057219) (lf 1269907) (lf 1269907)) (node (lf 106115691389089) (lf 8855392028460266979400) (lf 106115691389089) (lf 106115691389089)) (node (lf 8929278100447367282850) (lf 1071979319612260414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 210014909153390) (lf 7010510435711887654948) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 1053944578930204834) (lf 927847087897952320) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443753096) (lf 122609506254928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 936839991085629478) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 1153035865627951152) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 101167016476820) (lf 1080987063388209198) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728659) (lf 17181696160) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 1153018271159943182) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5301985295) (lf 102259078152238) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109995) (lf 8855392020763685584954) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 1044957720908464176) (lf 1826971) (lf 1826971)) (node (lf 141303956300021) (lf 1062946279820984368) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 157234323734542) (lf 1080977173353726030) (lf 157234323734542) (lf 157234323734542)) (node (lf 614467) (lf 1135023662652096588) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 140753059438696) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281792) (lf 8707800041680603316260) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8707655931444491223180) (lf 136350985551948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59929625468997) (lf 116007872462860) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144652) (lf 936846588155396146) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277117) (lf 7674701319752812838968) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 7600923349557583544374) (lf 105015777091735) (lf 105015777091735)) (node (lf 974931) (lf 950356289538883622) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 1153055654555844622) (lf 16577880243) (lf 16577880243))) (node (node (lf 149538950201356) (lf 900827140072210486) (lf 149538950201356) (lf 149538950201356)) (node (lf 4362592315) (lf 927847081589702720) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 140752455090226) (lf 1843297) (lf 1843297)) (node (lf 9187586568371679461560) (lf 1098979474886524984) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15369347237) (lf 100067101294638) (lf 15369347237) (lf 15369347237)) (node (lf 5302198343) (lf 9150593983432754987092) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 792711608869978126) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 1153019372550635562) (lf 3547567) (lf 3547567))) (node (node (lf 34637770743823) (lf 1135043457082949752) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920480632667160590) (lf 950356287928270862) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 882809989696618558) (lf 7584211023) (lf 7584211023)) (node (lf 3375433) (lf 140750239547452) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13422895238) (lf 3441023) (lf 13422895238) (lf 13422895238)) (node (lf 4362543159) (lf 8265096208204882935862) (lf 4362543159) (lf 4362543159)) (node (lf 2023575) (lf 1099000915765919782) (lf 2023575) (lf 2023575)) (node (lf 16443662549) (lf 1044925284241702948) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220741) (lf 900825483422752832) (lf 1220741) (lf 1220741)) (node (lf 105565935583414) (lf 9150593972437638709312) (lf 105565935583414) (lf 105565935583414)) (node (lf 942181) (lf 140752455139384) (lf 942181) (lf 942181)) (node (lf 68727732084797) (lf 140750643003460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7046897703) (lf 954863188104085558) (lf 7046897703) (lf 7046897703)) (node (lf 114912455614601) (lf 122606687682598) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 107762878054468) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473689) (lf 936845484885508144) (lf 3473689) (lf 3473689))) (node (node (lf 925745) (lf 1008908577555300398) (lf 925745) (lf 925745)) (node (lf 53331750412365) (lf 950352989795991572) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 6789041407241773760524) (lf 1974385) (lf 1974385)) (node (lf 3375445) (lf 1153055658179723332) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 133603213598867) (lf 123151745384494) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595529) (lf 122607895838776) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 87970460172302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1155085) (lf 123156845821987) (lf 1155085) (lf 1155085)) (node (lf 67624059232307) (lf 7822320309438543102010) (lf 67624059232307) (lf 67624059232307)) (node (lf 761931) (lf 1099000916034355242) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 855777398426681386) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 1080973869248479299) (lf 12550627467) (lf 12550627467)) (node (lf 141300197744801) (lf 9150593976835685220424) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258181) (lf 1044951125180874820) (lf 7047258181) (lf 7047258181)) (node (lf 1720442135784570942) (lf 7010555471708161441828) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 97318390292645) (lf 1116998272247857216) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996939) (lf 129757338468460) (lf 5167996939) (lf 5167996939)) (node (lf 16846282987) (lf 855777396816068650) (lf 16846282987) (lf 16846282987)) (node (lf 3162419) (lf 8781713125362212110384) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 134152767963284) (lf 1135039055815114798) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762974726248130400632900) (lf 1004399484933111844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 1062927584633257998) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5301985295) (lf 109964249595950) (lf 5301985295) (lf 5301985295)) (node (lf 1126004372998013082) (lf 9150593969139103825978) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 1098994319367241776) (lf 2056395) (lf 2056395)) (node (lf 141303956299961) (lf 97867272781874) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15033958561) (lf 1080980471888609364) (lf 15033958561) (lf 15033958561)) (node (lf 1613893) (lf 1117024657037197388) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140753327874156) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 7010555472807673069606) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 26941189349415) (lf 1080977171810222158) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 950373879980359692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 882806691161735224) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408193) (lf 1153025970560024632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 105015642841255) (lf 9150449851752004452406) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 1004403883113906214) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 1098966279941685268) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 1080963977066709046) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 1116998268757835840) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 1004407182856798264) (lf 193520556802128) (lf 193520556802128)) (node (lf 1024123) (lf 127554087092284) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 11543347246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 9150666047623862812768) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1044913188003184654) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 140748897353770) (lf 3326221) (lf 3326221))) (node (node (lf 61026049777679) (lf 100060658843694) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 1004403881503293454) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960495) (lf 936856483760046148) (lf 7449960495) (lf 7449960495)) (node (lf 3244363) (lf 1062977062656868412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1812045835) (lf 11543101475) (lf 1812045835) (lf 1812045835)) (node (lf 8120639543) (lf 8855446061760190873654) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 1004399485335765034) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 140748495519780) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 927847081589604387) (lf 12282159251) (lf 12282159251)) (node (lf 12886466742) (lf 9298276011418640646208) (lf 12886466742) (lf 12886466742)) (node (lf 1892581) (lf 127557509644348) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 1098992669026058320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7046897713) (lf 1135007173199233078) (lf 7046897713) (lf 7046897713)) (node (lf 114912455598217) (lf 122607358771248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 130852622237806) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 7674701315354766327856) (lf 3408159) (lf 3408159))) (node (node (lf 16107577516) (lf 900825483422728238) (lf 16107577516) (lf 16107577516)) (node (lf 62127843434569) (lf 116008409333780) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 1044923083876270092) (lf 62129856913489) (lf 62129856913489)) (node (lf 3490133) (lf 8781713142954398154832) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 16443187379) (lf 1008919572671741998) (lf 16443187379) (lf 16443187379)) (node (lf 131955422773448) (lf 116011228725310) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507191877809) (lf 1044923084010487822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988677) (lf 131952939393136) (lf 11610988677) (lf 11610988677)) (node (lf 94905178124558541550665754) (lf 927843783054819386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007699) (lf 1004403883784994864) (lf 1007699) (lf 1007699)) (node (lf 2039929) (lf 140748898172970) (lf 2039929) (lf 2039929))) (node (node (lf 10805747853) (lf 123156241842252) (lf 10805747853) (lf 10805747853)) (node (lf 141300197630113) (lf 9298276015816687157320) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693605) (lf 1062965524495695952) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 8707691955289546227748) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 130303739125925) (lf 1008916279237279816) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 17181696136) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 882802293115224112) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 7010591508201761865778) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 34638441930791) (lf 837769591349788726) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 1004407181514620964) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818463007429755056) (lf 8781505941087655018510) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13825597578) (lf 123151745138723) (lf 13825597578) (lf 13825597578)) (node (lf 1423205656265465914) (lf 9298276008120105762874) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321749) (lf 1004403883919212594) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 140749435043890) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 8855392031758801862734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 87970326577164) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 8781478932684030279718) (lf 3252619) (lf 3252619))) (node (node (lf 34637904994343) (lf 1080980470345105492) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 1098994316951322636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 1071957875511640120) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 8781587028970692018232) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 9150485880549023481910) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728711) (lf 950367284655325222) (lf 1728711) (lf 1728711)) (node (lf 13724936103172250681444) (lf 747687708834709540) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 107214866579514) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 8855365002464456196160) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441441) (lf 1044951124375568440) (lf 141302345441441) (lf 141302345441441)) (node (lf 8255266875) (lf 882809991307231294) (lf 8255266875) (lf 8255266875))) (node (node (lf 126455045701766) (lf 131952938975278) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 116007873085452) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 90170692010020) (lf 7584161865) (lf 7584161865)) (node (lf 3457297) (lf 1153019372953288752) (lf 3457297) (lf 3457297))) (node (node (lf 1450033) (lf 1080963973643681838) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1004417075643023374) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 1071971069651173456) (lf 132507192090831) (lf 132507192090831)) (node (lf 3440973) (lf 140753461166140) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2885902347) (lf 100067101401142) (lf 2885902347) (lf 2885902347)) (node (lf 8120705081) (lf 9298239977124063477814) (lf 8120705081) (lf 8120705081)) (node (lf 8120967257) (lf 116009885728810) (lf 8120967257) (lf 8120967257)) (node (lf 16980549861) (lf 828753601639153702) (lf 16980549861) (lf 16980549861))) (node (node (lf 18791202836) (lf 1008913531800387648) (lf 18791202836) (lf 18791202836)) (node (lf 35738356260913) (lf 1080973869248512072) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 134154579509308) (lf 1876131) (lf 1876131)) (node (lf 14020088509751603462204) (lf 1099005863165591656) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10994736881380318601250) (lf 927843789363068986) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311039013001) (lf 116010825875512) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 765702105733611556) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 1153025970023153712) (lf 3522847) (lf 3522847))) (node (node (lf 1466419) (lf 1008911876090232878) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 1062965520469164052) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 1153018271025725452) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539287) (lf 8781713156148537688168) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 12416491669) (lf 1008922871206674478) (lf 12416491669) (lf 12416491669)) (node (lf 696403) (lf 122609506451536) (lf 696403) (lf 696403)) (node (lf 141303419347153) (lf 6789194530728616263694) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3154239499) (lf 100059182383139) (lf 3154239499) (lf 3154239499)) (node (lf 138001528610995) (lf 1116994970222952506) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007643) (lf 950367285326413872) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 855780696961564720) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10335977612) (lf 136352529055820) (lf 10335977612) (lf 10335977612)) (node (lf 1153027620231053472) (lf 1135020364117164108) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906709733) (lf 1062977070374420584) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250817) (lf 140748494700580) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 130304007577741) (lf 113261241024588) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 950356287794053132) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930661) (lf 140749300629552) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 855785088431390776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3228021) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 140751649669156) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255332403) (lf 8781587005880947834894) (lf 8255332403) (lf 8255332403))) (node (node (lf 5435940877) (lf 136347495284771) (lf 5435940877) (lf 5435940877)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1044951123972915250) (lf 8389369941) (lf 8389369941)) (node (lf 136904835801273) (lf 936849888300892216) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1466531) (lf 1117024659922944112) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 9150666037728258162766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 140746884710412) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 8560145025396877279270) (lf 3318163) (lf 3318163))) (node (node (lf 61026184060943) (lf 1117015864433901664) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920481182758551622) (lf 1004392886386851854) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1135039063399415980) (lf 114358336749628) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260741) (lf 1153051259327840312) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076626847213796245654) (lf 1116992771199696950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 1062965521677123622) (lf 2023647) (lf 2023647)) (node (lf 139104933028083) (lf 828752502127525924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704425477) (lf 1080971125435793466) (lf 5704425477) (lf 5704425477)) (node (lf 4228309039) (lf 8855392024062220468288) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909216) (lf 1071972722139840568) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 16846315707) (lf 1098982773421408318) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825524773) (lf 864791195556511798) (lf 3825524773) (lf 3825524773)) (node (lf 12101532535098593321028) (lf 14966587528) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789404873) (lf 97867273404466) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293461) (lf 8707691961886615994416) (lf 3293461) (lf 3293461))) (node (node (lf 62126769446959) (lf 900822184887795758) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 1098994317085540366) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 140753327161452) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3359055) (lf 1153051259730493502) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476770955) (lf 102266124656698) (lf 11476770955) (lf 11476770955)) (node (lf 136902151184567) (lf 7600923351756606799930) (lf 136902151184567) (lf 136902151184567)) (node (lf 991321) (lf 950373881993625642) (lf 991321) (lf 991321)) (node (lf 2023543) (lf 1044926383753330726) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1135014321366990912) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 8265069196502723313736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1004410481794383934) (lf 1990891) (lf 1990891)) (node (lf 140754468946156) (lf 140753327358060) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 129205167038635) (lf 1116994973712973882) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 122608298295358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 1044925282631090212) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 8560226095687728234544) (lf 3309861) (lf 3309861))) (node (node (lf 11289920815357025861650) (lf 927851479636181038) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192781) (lf 116009618112550) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 1153022669072302092) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3473755) (lf 1153052362329145452) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308986035) (lf 1135017065582231598) (lf 16308986035) (lf 16308986035)) (node (lf 7583965257) (lf 122607358967856) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 747685508603494414) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476885643) (lf 13087637580) (lf 11476885643) (lf 11476885643)) (node (lf 34638710399019) (lf 9298023806540972556346) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711950553) (lf 1071972721200316458) (lf 16711950553) (lf 16711950553)) (node (lf 974903) (lf 792727003643379754) (lf 974903) (lf 974903))) (node (node (lf 1269899) (lf 1008916280780783688) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 9150539933640156676168) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 1099000917376532542) (lf 1876069) (lf 1876069)) (node (lf 210014909153342) (lf 8707610890496253411364) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 1053936882281627786) (lf 954868685662224448) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 127557509906536) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1044926382142717990) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 8707908134668730171440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 134152768077988) (lf 1117015860944044078) (lf 134152768077988) (lf 134152768077988)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 828740400788733966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5301723147) (lf 107214866432046) (lf 5301723147) (lf 5301723147)) (node (lf 855786745484361882) (lf 9150539925943575281722) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 1062965522348212272) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 1071953479075741744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 19193643022) (lf 1117005970372755534) (lf 19193643022) (lf 19193643022)) (node (lf 1614019) (lf 1080987063388209228) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1071986468652433516) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344150720) (lf 8781587017975575740452) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1062946280693907596) (lf 138550008840268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132458639373) (lf 950363984375562252) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1044932979212484658) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309885) (lf 8707718987882426777656) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 135802505339063) (lf 7822284278442500816950) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 1004399485067329574) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 747685509006147604) (lf 16846315699) (lf 16846315699))) (node (node (lf 1225023082331226124) (lf 107214598144054) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362592311) (lf 954868679756578880) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 116010825252920) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445854497302006923448) (lf 140749837697080) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026915284114751620) (lf 102266124582958) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 9150666041026793046100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 828740405889007630) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 7010591503803715354666) (lf 3178765) (lf 3178765))) (node (node (lf 61027123585067) (lf 837769590141796398) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967755) (lf 1004399483456716814) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 936853185225162814) (lf 7584210991) (lf 7584210991)) (node (lf 3408201) (lf 140750642249788) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13422895236) (lf 3473791) (lf 13422895236) (lf 13422895236)) (node (lf 4362543159) (lf 8855392018564662329398) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002143725928598) (lf 140751649685542) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028069) (lf 1062939682751217700) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408773) (lf 900827140743299136) (lf 14295408773) (lf 14295408773)) (node (lf 105565935583414) (lf 9298167925027583557696) (lf 105565935583414) (lf 105565935583414)) (node (lf 827427) (lf 122608297689148) (lf 827427) (lf 827427)) (node (lf 68727732019261) (lf 1044949473497514064) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3825606693) (lf 1008906383632629814) (lf 3825606693) (lf 3825606693)) (node (lf 128106595147913) (lf 116009886351402) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 114359947821136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 1044931877553012784) (lf 3490073) (lf 3490073))) (node (node (lf 7583834161) (lf 1080966172666970158) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 950356288330924052) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 792721504743063564) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391829) (lf 8707908152260916215888) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 8929061901273685835922) (lf 136347495530542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353743) (lf 14161281084) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 855771899660582926) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5167489035) (lf 123156846370912) (lf 5167489035) (lf 5167489035)) (node (lf 33539064422427) (lf 8855337977568157040698) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007709) (lf 950357389721616432) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 936842191719497770) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805797013) (lf 1117002671837872200) (lf 10805797013) (lf 10805797013)) (node (lf 106115288670369) (lf 9298167929425630068808) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258149) (lf 1062965523690389572) (lf 7047258149) (lf 7047258149)) (node (lf 141304224751857) (lf 7674638258362913259556) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 97318390292621) (lf 1135012670757371968) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 130856850096238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 936842190108885034) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 1153051258790969392) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1135043453861691438) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1004400584444756004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 1071934784022216718) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9597698182) (lf 13086851118) (lf 9597698182) (lf 9597698182)) (node (lf 1126002723126591642) (lf 9298167921729048674362) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 140751649767472) (lf 1663131) (lf 1663131)) (node (lf 136905775456441) (lf 855781796473192498) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1135039055815114828) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 140753462091886) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 7674638259462424887334) (lf 3162371) (lf 3162371))) (node (node (lf 34637904994347) (lf 1117005968829251662) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344237589254090412032012) (lf 1044951121422778380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 936849886690279480) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 1153029269094957112) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 105015642841239) (lf 9298023804341949300790) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 116009617293350) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 7674638249566820237332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 1080971125167358006) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 1135012667535753280) (lf 532543) (lf 532543)) (node (lf 193520556769360) (lf 950367285863284792) (lf 193520556769360) (lf 193520556769360)) (node (lf 8389615675) (lf 129753110380604) (lf 8389615675) (lf 8389615675))) (node (node (lf 127005875298439) (lf 113261241024558) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 9298240000213807661152) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 140747018928142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 1153025969620500522) (lf 3375377) (lf 3375377))) (node (node (lf 61027123585039) (lf 927841584031383598) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717255) (lf 116008006680590) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 140750642806852) (lf 7449927759) (lf 7449927759)) (node (lf 3293515) (lf 140753058463804) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2885787659) (lf 11544059950) (lf 2885787659) (lf 2885787659)) (node (lf 8120639543) (lf 9150593966940080570422) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 950357389318963242) (lf 8120901717) (lf 8120901717)) (node (lf 16712114405) (lf 765703206855852070) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 12819316918) (lf 927851479636213832) (lf 12819316918) (lf 12819316918)) (node (lf 1925349) (lf 127558314950716) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 140751448309840) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400875) (lf 864793394579767354) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 116010423222322) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 134151157121140) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440927) (lf 8560145030894435418160) (lf 3440927) (lf 3440927))) (node (node (lf 131954281685164) (lf 105558217064494) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436465225) (lf 1004407180440879124) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 140748226920460) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539285) (lf 1153051260938453072) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1335431) (lf 1335431)) (node (lf 12013838485) (lf 1080977167783411758) (lf 12013838485) (lf 12013838485)) (node (lf 131956429430990) (lf 122608298491966) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419347177) (lf 1062937482520002574) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 94567463469188) (lf 136350985551907) (lf 94567463469188) (lf 94567463469188)) (node (lf 94905178124558541550600218) (lf 954865381221695546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679963) (lf 116010288382000) (lf 679963) (lf 679963)) (node (lf 66528440295481) (lf 801737501433020464) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87971266199692) (lf 123158389325900) (lf 87971266199692) (lf 87971266199692)) (node (lf 869299194036617376) (lf 1008919572671742028) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 1098994321514725456) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 8781478931584518651940) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 130303739125901) (lf 1080973873275338824) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053955576127045770) (lf 1004380791624548364) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 936845488643768368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 140749434224690) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 34638307680295) (lf 7822257256844736544822) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 1044957720103157796) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1990771) (lf 1153025967741452302) (lf 1990771) (lf 1990771))) (node (node (lf 13825597574) (lf 123151745310766) (lf 13825597574) (lf 13825597574)) (node (lf 1423205656265465914) (lf 900825483691229248) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321741) (lf 1004407182454145074) (lf 6510321741) (lf 6510321741)) (node (lf 136905641107641) (lf 101165807665208) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351843) (lf 1117015863829921888) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8855446074954330406990) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 792710509358350348) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 1044926379994873894) (lf 3260675) (lf 3260675))) (node (node (lf 61026184060967) (lf 1117009267364134996) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 140751649472524) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1098979473275912248) (lf 139104127590573) (lf 139104127590573)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 954863182198439990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 950373881725190182) (lf 2023635) (lf 2023635)) (node (lf 13724918087124272316500) (lf 765702107344224292) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7748434236364146507923) (lf 927848738104918074) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341807) (lf 9150512907644345892928) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 1044957721445335096) (lf 141302345375905) (lf 141302345375905)) (node (lf 16980599027) (lf 936853186835775550) (lf 16980599027) (lf 16980599027))) (node (node (lf 1035927981061849222) (lf 136350985551918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 122604942852108) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032777) (lf 91270203637798) (lf 8121032777) (lf 8121032777)) (node (lf 3522833) (lf 7010591507102250238000) (lf 3522833) (lf 3522833))) (node (node (lf 4362477615) (lf 1116992771199516718) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297862) (lf 1044951121556996110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 1098992667415445584) (lf 132507192058063) (lf 132507192058063)) (node (lf 3457357) (lf 8560226103384309628990) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033517067) (lf 107214598930486) (lf 5033517067) (lf 5033517067)) (node (lf 991289) (lf 9298276005921082507318) (lf 991289) (lf 991289)) (node (lf 794713) (lf 950363986388828202) (lf 794713) (lf 794713)) (node (lf 16980549845) (lf 91270203015206) (lf 16980549845) (lf 16980549845))) (node (node (lf 153937533927444) (lf 1080969474624847936) (lf 153937533927444) (lf 153937533927444)) (node (lf 35738356228145) (lf 1117002666804346952) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 17180549180) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 140753058922600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10994736874783047434250) (lf 954865387127341114) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035209) (lf 122607895642168) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 792723703497883684) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 7674728336952530599984) (lf 3178789) (lf 3178789))) (node (node (lf 11289668611578869858322) (lf 1080969471201902638) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 1098994317488193556) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 828739301277106188) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359067) (lf 1153051262549065832) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 16443187365) (lf 1080980466318344238) (lf 16443187365) (lf 16443187365)) (node (lf 1745107) (lf 127558315409512) (lf 1745107) (lf 1745107)) (node (lf 141303419347121) (lf 7010555459613533536270) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 122887) (lf 100060054863918) (lf 122887) (lf 122887)) (node (lf 105015911211163) (lf 1135009369000869946) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388744587329562) (lf 936845485086998576) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 113643491687329514818043960) (lf 882802294725836848) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10738630796) (lf 138551552344140) (lf 10738630796) (lf 10738630796)) (node (lf 1153027619828400288) (lf 1008922871206674508) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16443580645) (lf 1071984269629177960) (lf 16443580645) (lf 16443580645)) (node (lf 141303956119745) (lf 7674701308757696561188) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 130303739076749) (lf 116559775957068) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 950357387305697292) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 828760197098307634) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506491) (lf 936849882932019256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957911) (lf 9297996782744185028662) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 140752454975524) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 8781713106670514438158) (lf 16577896691) (lf 16577896691))) (node (node (lf 5436219407) (lf 136352529055790) (lf 5436219407) (lf 5436219407)) (node (lf 35738356244535) (lf 8855337980866691924032) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 1044957721042681906) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360920) (lf 1044936279357980728) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9298239990318203011150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 87970460794894) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 8560226090190170095654) (lf 3326211) (lf 3326211))) (node (node (lf 34637770743847) (lf 1135030262943416416) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322785372643846045710) (lf 1004393985898496014) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1135039063399366828) (lf 127552476479548) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293509) (lf 1153052358839484472) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9195012228) (lf 3359103) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651826838) (lf 1135007169977614390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 1062972118746890278) (lf 1826967) (lf 1826967)) (node (lf 16712114419) (lf 855774099891798052) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243039678052057092) (lf 1116999922454822970) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516151) (lf 9150539929242110165056) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 1071979319209607224) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 16846250171) (lf 140750240350270) (lf 16846250171) (lf 16846250171))) (node (node (lf 7046750245) (lf 900819992575541302) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614661) (lf 116009483698212) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 101165808287800) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375385) (lf 8781478938181588418608) (lf 3375385) (lf 3375385))) (node (node (lf 7583703087) (lf 102259682132014) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 140751649488910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957436268750) (lf 140753461379182) (lf 131957436268750) (lf 131957436268750)) (node (lf 3440975) (lf 1153035866970128452) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624254603) (lf 107214867365946) (lf 13624254603) (lf 13624254603)) (node (lf 16711688377) (lf 7822284280641524072506) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 1044951123436044330) (lf 15101272277) (lf 15101272277)) (node (lf 991351) (lf 1062940782262845478) (lf 991351) (lf 991351))) (node (node (lf 221203) (lf 109964249628744) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 8855365006862502707272) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 1004417078864248894) (lf 1925315) (lf 1925315)) (node (lf 139105000128748) (lf 140753461575790) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 129204227498123) (lf 1135009372222488634) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560226109437932765320) (lf 116011631181892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 140748495323172) (lf 7449960491) (lf 7449960491)) (node (lf 3326245) (lf 8707800048277673082928) (lf 3326245) (lf 3326245))) (node (node (lf 12550856883) (lf 954873077803057198) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 122606687879206) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 1062926485121630220) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3539291) (lf 1153055660864077932) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 16308920467) (lf 113254932774958) (lf 16308920467) (lf 16308920467)) (node (lf 7584096337) (lf 122607493185586) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 765699907113009166) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13624500363) (lf 116559776604244) (lf 13624500363) (lf 13624500363)) (node (lf 34638710399003) (lf 900822185156345914) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885001) (lf 1071979318270083114) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 801734202898137130) (lf 16712130803) (lf 16712130803))) (node (node (lf 1532059) (lf 1080973869248479267) (lf 1532059) (lf 1532059)) (node (lf 106115691323553) (lf 9298113886230101524552) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726437) (lf 140752455188542) (lf 7315726437) (lf 7315726437)) (node (lf 210014909087806) (lf 8781397866791225835556) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 8633913990596238000266) (lf 1008911881190768704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 127558315212904) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 140748629540902) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 8781695110963702595632) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 134152768077972) (lf 1135030259721961518) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327672045637) (lf 950352990869733412) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419117745) (lf 7674674275065304383502) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3154239495) (lf 107215269134382) (lf 3154239495) (lf 3154239495)) (node (lf 1126004372998078634) (lf 9298113878533520130106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 1062972119417978928) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 1098975076840013872) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 157234323734542) (lf 1135020368882270286) (lf 157234323734542) (lf 157234323734542)) (node (lf 1630403) (lf 1117015860944044108) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1099008065611399276) (lf 15906676901) (lf 15906676901)) (node (lf 1157563658807279808) (lf 8781713118765142343716) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1062944631225090188) (lf 954876382243618894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1004407179904008204) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 101164197052472) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3350935) (lf 8781505964177399201848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1540295949653000262) (lf 950357389050527782) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 9224480056519836713138) (lf 792721505279934484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 149538950479886) (lf 1008906383028650038) (lf 149538950479886) (lf 149538950479886)) (node (lf 4362592311) (lf 1008911876090331200) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 122607895019576) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445854496202495295672) (lf 104464342564924) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368103) (lf 105564659515438) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 9298239993616737894484) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 78074452869134) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 1153022671085568042) (lf 3244301) (lf 3244301))) (node (node (lf 61026049810447) (lf 864791188308672558) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 950357387439915022) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 1044939576282251326) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424585) (lf 1062963868517138492) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 9150539923744552026166) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 140752454991910) (lf 1777753) (lf 1777753)) (node (lf 139104933028053) (lf 1071946882005975076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1745045) (lf 105564055633984) (lf 1745045) (lf 1745045)) (node (lf 105565935583414) (lf 9150666030031676768320) (lf 105565935583414) (lf 105565935583414)) (node (lf 942187) (lf 116011630624828) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 1062963872007028816) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7046832165) (lf 1080963977670688822) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013061) (lf 122606956118058) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063176) (lf 127554087354472) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522841) (lf 1062946276330930224) (lf 3522841) (lf 3522841))) (node (node (lf 132504104607917) (lf 1116994970222805038) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465229) (lf 1004399483859370004) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 855771899526365196) (lf 62129856946257) (lf 62129856946257)) (node (lf 3424597) (lf 8781695128555888640080) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 12416606373) (lf 138546787221550) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353737) (lf 14966587452) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 882793497424855054) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1207006482449645572) (lf 123156845822019) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 67624059232299) (lf 9150485882748046737466) (lf 67624059232299) (lf 67624059232299)) (node (lf 761883) (lf 1004400585250062384) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 1044928582776586282) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797005) (lf 1135017070347386952) (lf 10805797005) (lf 10805797005)) (node (lf 141300197695665) (lf 9150666034429723279432) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1098994320709419076) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751841) (lf 1153018272636338212) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 130304007577771) (lf 109962706124872) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 134154579673204) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 828759097586679856) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 1153052358302613552) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 34638441930803) (lf 7084387493895012302902) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632852) (lf 1004403882979688484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107209818288) (lf 140747018305550) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113259295359110) (lf 113262784528430) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723839311931) (lf 9150666026733141884986) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 140752455073840) (lf 2056347) (lf 2056347)) (node (lf 141303956283625) (lf 936846589766008882) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 1135043453861691468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 140753864745076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3187075) (lf 1153018272770555942) (lf 3187075) (lf 3187075))) (node (node (lf 26941189349391) (lf 1135020367338766414) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827885064449117683724) (lf 1044957718492545036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091621) (lf 1044936277747367992) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 8560226100085774745656) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 135802505322675) (lf 7600959378354602573878) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 122606687060006) (lf 2023641) (lf 2023641)) (node (lf 66528306045013) (lf 1153018271562596372) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3422773267) (lf 878307492936286266) (lf 3422773267) (lf 3422773267)) (node (lf 4228341815) (lf 7822347334334842257472) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441489) (lf 950373882933149752) (lf 141302345441489) (lf 141302345441489)) (node (lf 1007675) (lf 134151156957244) (lf 1007675) (lf 1007675))) (node (node (lf 100066766635142) (lf 116559775957038) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893165191) (lf 9298276029010826690656) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 828743704423890964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 1153049059365027882) (lf 3408145) (lf 3408145))) (node (node (lf 91277957943850287122169870) (lf 954863182198259758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1004407180038225934) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1044949471886901328) (lf 7449731119) (lf 7449731119)) (node (lf 3375437) (lf 1071986461069115452) (lf 3375437) (lf 3375437)))) (node (node (node (lf 5033271307) (lf 100067101294627) (lf 5033271307) (lf 5033271307)) (node (lf 532537) (lf 9298167919530025418806) (lf 532537) (lf 532537)) (node (lf 729173) (lf 950360687853895722) (lf 729173) (lf 729173)) (node (lf 16712114389) (lf 792724804620124198) (lf 16712114389) (lf 16712114389))) (node (node (lf 100065692762246) (lf 954870336271843392) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 954873077803089992) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 129756532932668) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675216444) (lf 1062977066146562152) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 32438747488267) (lf 900822191598796858) (lf 32438747488267) (lf 32438747488267)) (node (lf 119310502109321) (lf 122607492988978) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465800) (lf 17181180040) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473695) (lf 8707718983484380266544) (lf 3473695) (lf 3473695))) (node (node (lf 16107700401) (lf 927847081589604398) (lf 16107700401) (lf 16107700401)) (node (lf 62128917192783) (lf 950373880517230612) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 6789194529629104635916) (lf 62129856716849) (lf 62129856716849)) (node (lf 3359063) (lf 1153052360450097232) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 16443138213) (lf 1117005965339246638) (lf 16443138213) (lf 16443138213)) (node (lf 131956429430984) (lf 116011631378500) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 1071944681774759950) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 136350985551939) (lf 1171471) (lf 1171471)) (node (lf 94905178124557991190806554) (lf 1008908577555447866) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007691) (lf 122607358148656) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 828759099197292592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10738679956) (lf 131954482479180) (lf 10738679956) (lf 10738679956)) (node (lf 1153027620231119024) (lf 1080977167783411788) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 140751650029648) (lf 7852564517) (lf 7852564517)) (node (lf 141304224555201) (lf 1044925280483246116) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 97318390243469) (lf 1117002670294368328) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 950350790235832332) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1044931879700856880) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 1153025970157371442) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544570728498) (lf 8264979114614571089974) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 972894631594852500) (lf 1062972118612672548) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986913395) (lf 7674728318260832927758) (lf 7986913395) (lf 7986913395))) (node (node (lf 113259295359110) (lf 123158389325870) (lf 113259295359110) (lf 113259295359110)) (node (lf 173731159187514) (lf 7600959383852160712768) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389402717) (lf 950367285460631602) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185305) (lf 855785095008075832) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 9150593980134220103758) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 828739306377379852) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 1062940778772791334) (lf 3285391) (lf 3285391))) (node (node (lf 34637904994319) (lf 1135023665873649748) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 950340894765252622) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 140749837500472) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178821) (lf 1153049060304551992) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 1008906378532192310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 1044951123167608870) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798484) (lf 792723705108496420) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 954870335869190202) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 9298086860234290741312) (lf 516155) (lf 516155)) (node (lf 1153045214564909264) (lf 1062965522885083192) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 16980599019) (lf 1044939577892864062) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035927981061849222) (lf 138550008840238) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460473106039095364) (lf 122605077069838) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 108807751488355205487820872) (lf 93469226893354) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178773) (lf 7231952435987167510576) (lf 3178773) (lf 3178773))) (node (node (lf 401455) (lf 1135007169977434158) (lf 401455) (lf 401455)) (node (lf 8191291231262545068174) (lf 1044957718626762766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913796814) (lf 140751448113232) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3490125) (lf 1153035866567475262) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 102266124582947) (lf 9597722763) (lf 9597722763)) (node (lf 12953526455) (lf 7379562422871689527354) (lf 12953526455) (lf 12953526455)) (node (lf 8120901705) (lf 1004407181917274154) (lf 8120901705) (lf 8120901705)) (node (lf 16443547861) (lf 882796797167697958) (lf 16443547861) (lf 16443547861))) (node (node (lf 153937533927444) (lf 1080971125838446656) (lf 153937533927444) (lf 153937533927444)) (node (lf 35738222010417) (lf 1135017065582264392) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 17181597756) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 1071986464424575084) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10994736881380117200906) (lf 1008908582655885370) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906121) (lf 14161084476) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255283307) (lf 828752500516913188) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 8707746005082144538672) (lf 3227941) (lf 3227941))) (node (node (lf 11289920815357227327522) (lf 1116998268757737518) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843418185) (lf 140752454844436) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 7010591487311040937996) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391835) (lf 1153052362060709992) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 16443187349) (lf 1117009263874179118) (lf 16443187349) (lf 16443187349)) (node (lf 1728707) (lf 130856850292846) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 8707655914397899292686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385039) (lf 107214597963822) (lf 385039) (lf 385039)) (node (lf 138001528610987) (lf 9150512904345811009594) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 950373882396278832) (lf 1827019) (lf 1827019)) (node (lf 13872496543862660726840) (lf 936845490254381104) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 19193348110) (lf 954876383787122766) (lf 19193348110) (lf 19193348110)) (node (lf 565315) (lf 1080980466318344268) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1099005866588143720) (lf 15638241477) (lf 15638241477)) (node (lf 141303419248833) (lf 8560145024297365651492) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 792728653582860428) (lf 123156845822028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 950360685840629772) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 855781794862579762) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178813) (lf 1062950674377441336) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669491) (lf 7379562420672666271798) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 950352991003951142) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 9003083042754686468110) (lf 16846332147) (lf 16846332147))) (node (node (lf 5436219405) (lf 138549404860462) (lf 5436219405) (lf 5436219405)) (node (lf 35738356244527) (lf 9150485886046581620800) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843423) (lf 1062965522482430002) (lf 1843423) (lf 1843423)) (node (lf 9445854497302812360888) (lf 1062950677867495480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1315106069256880132) (lf 1135039060579942512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1026937276495052932) (lf 9298276019115222040654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 738668413341433870) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 7674638261661448142890) (lf 3350935) (lf 3350935))) (node (node (lf 25841409253391) (lf 1117024660526923888) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758551566) (lf 950352989393338382) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 129751499767868) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 1153055657374416952) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 8265069186607118663734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 1071979318001647654) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 882795697656070180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220755) (lf 1135014320964337722) (lf 1220755) (lf 1220755)) (node (lf 516143) (lf 9298113881832055013440) (lf 516143) (lf 516143)) (node (lf 9445746397715736690848) (lf 1098994319904112696) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1135045111048913082) (lf 936856485370658884) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 3825606695) (lf 100067101474870) (lf 3825606695) (lf 3825606695)) (node (lf 128106595147973) (lf 122606553464868) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 10738532412) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408153) (lf 1153022671488221232) (lf 3408153) (lf 3408153))) (node (node (lf 532529) (lf 927843783054671918) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 140752454795278) (lf 1712209) (lf 1712209)) (node (lf 131957436235982) (lf 140753864032372) (lf 131957436235982) (lf 131957436235982)) (node (lf 3457359) (lf 1153051260133146692) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10403045515) (lf 105564660326464) (lf 10403045515) (lf 10403045515)) (node (lf 136352328261814) (lf 8265006138411358617658) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 1044957720505810986) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 1071947981517602854) (lf 8121147447) (lf 8121147447))) (node (node (lf 221195) (lf 927851487487967304) (lf 221195) (lf 221195)) (node (lf 1441187619047669808) (lf 9150512912042392404040) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 1044957721847988286) (lf 1925283) (lf 1925283)) (node (lf 140754468897004) (lf 140753864228980) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 129205167022219) (lf 900825490133680192) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262138234951729288) (lf 114358336774224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255266859) (lf 792724803009511462) (lf 8255266859) (lf 8255266859)) (node (lf 3227943) (lf 8781587024572645507120) (lf 3227943) (lf 3227943))) (node (node (lf 12282388627) (lf 1008916274136809518) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 116009886548010) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 140746884087820) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p33808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a483e8d51037a1e34399878302ed08be0bf90a9213e08ba2ded07d1aa214ac6ea906902fe220c290837d212241b46d68dcf0d2e141427590871b1a42a46e5802d063e04d40a88153008a014c6a48071214e16f46e2824b1b46033431c80050caa429439650a7845a41f46a8852b1baa41a40bf88830a420df4848906d1b5a373c34b8505215208bc6e2824b214d421e09a90a3028a13ac2769086a15341a409a8131026636346d190a3028a13ac276815103fa060a851c0070012054c27a8184a13f41a409a82810b7a36340c1818109da427a2dec2851b7508be83e90691106372c1178dd520da36b409a85bd0076051429085271b9e374434b90a31b75429e6d18639037a19543c590a5909a20e2851cd51085214546d682f10dce196441d87330f420ad22ded07d1aa241a40bf88831b9608bc6ea84290a2a41b46d68dbb05e2422429385bd056a1e84399883b0cb21a4c34b8dcf0a7e18642b4422fa0fa3544834906d1b5a085c6d18dbb019a0a0c11782f103ea1e2c850c72f207f1e7c15842a18b1206120bfc17f1b7506f606681f482ff41a40bf81bd1b1a0a846ea903f20d20a846ea852b026a427e00481448f1f1cdc3c7503f826a060481f8217213b041c15441bda0d241b46d6817f1b8a0bc46c182a11baa14ac0978135037a0a1483d8d39213700ec0a2507b80da0ac40b8875ba11a1e7a0bfcd83025e41f46a8906920da36b43ad8dd11b7605fc6c6909b004600ec0218d391b9601b428883a720f6023c6d18745019a08c4144872f0f1607d284dc2a11baa14ac8349099826a05120bfc2a11baa1d6c2958d8320d204d40a28dd1026a002401d8043030a34e46e5858f074e05fc6e9475b9bae41a43ad5097842e368a84ad08d0e891d6e184875aa1270c94021852d0675424621284291b960c94021852d0679423e1928043211714b419f475b8c3a07b2150cd8320d241b41508dcf02c636b239dc73b0eb516f629390690dc2375c30e85bc854341f46a890691106372c2148649026a14840a2803b2116422415086e10b79422669c8dcb170237441d3843b13390a8683488831b9641f46a884290a4242246d18135028a00ec69c908b0012145409782a11b1a01b42dc84f50ae6160c2b48dd30d26070432c8175107242364268780854316240c382a10235422e6dd8d391b96192430c86231ba21b9c1d386ff13494226097907d1aa241a48368dad019a18e411881f90f161cbc3db88391106372c18f8515005a10a432a83310d261a5c1a88dcf1bae188c2b7507da0d204d401f907d1ba2149c0a2507da0fa34e40898d64a0fb41f46c6803f20d204d40a2906920da36b409a84eb09da14846e781631b06421e0a98011030941f6036907d1b75420e81a811aa0d341a46e5852d033237446dd81971a72062c6c6814100da15ec83e8d5120fe368c10b8b81210542162d2808f10461d263ff8748a1070c9419d833f210311fc21c507f804a0c940368131051203340bb87810e5e1d5c06e8425067d41f62bd8131043608541108dad1b463754144850f0dce18e40bb87810f061cbc399879f10721e34159865304ce07da834c1971a72062c6c6806d033237442bd81311b7614441d3802920f6368c144817720d21e0283dc029063e085410b8d511baa10a4047833320f31d1c83bc8410f7141a63979068a0db04d44418dcb20da0024011803f1aa2083c10e8da31baa36ec09980cd0c7210a406e87570e5e1e2c0fd8281051206046c6507580da023a836c8831b9604d40a2821b041e087427685050a4e35446d18dd51b7637440668429026618e4373865710721cbc3c581fb05020a240c18d8c910704d4021852d028905fe4a588830382072c6c68d4902fe02040c0417f8b1e374c2c98b8302fe252c83680ad00aa173c1ea899aa0e7207c838c8410eed41be02980aca0db374c5c183d90b9e266a835c513005604fa834c745011d204e399881309d1419e2c78184a0cb1e04426881ca0c711f426c45bb8b7613b42de50618e9a02d642f8768816702cc00880b4a0bf028459d505da0ba417c57983e715f9417e1ff83f315d9417620283f907da2c5a82dcff70d2e3ef282cc14101c608aa82bc6410a3a19e282acdb70d2e377a829c44b089201e4082811aa0a302042c48188a09f150c826c5830bc1412e33e869f05fe211c42487ac8f9320d43e450499b0636540d58d8c8ae318842b7c57109d615ba823c62703dd411625f841d08fa1192821c16102b235ea815c4bf090a1c6426d4ba7898240aa1b6c36d06be11922edc58f0bb52e965d28ba708c9410614c820d09f6062281fc591030940f61758c32a0770ab41c1c6dd0db6140a1bec383089a0df281cc325086614a419f50378b1a162c2585035820604140105033900640c642a87e4a05f2154401502d897e1024815c34707b540a61a384bf08120f5a813c6d90df940966bf90239b1e40860b18d968bbf163c0c445dd8bbe13d42ee501f81f240763b4885f0eb9406e08086cf0246406638290178ee2202c43342a78302061408385910b2612c2152c2a7095e0a9280ac57b0b41404e299857d0ba140462d685b50a05403e23d826d0d3540361628120a01711a425984c8a013374c6e885e91b29401e203900588ea1332801c4b507fa400623a84c480f301e403e84b09fff04c40e2828502e5) (ReplayFast.packedGroup 6 0x138c28b851903ee07ec6ea8dcb045a03340aa8d51000e40e240dc775004635e401387bb825a143409f478b808240e235fc6bf089e1b1a085c84110350426085810900411cbe3c0872f0f3e0ae23b3d0a10f011d5e097823103ed1d0e3208dd4845f21043d0417f8b2212c202ac841103d008e8248dd500aa36b4117817f007e35448248dd50086372c2148dbb0046002402a8dad0282083c6d18133019a03743ab872f0f1607ec14490911b191cde426878a8dc70bcc14282b08b4f03e4172c7430ecd05fe6eb90491baa01546d6817f045f18e4117417f80aa36b40bf822f841e368a0bfcdbb02fe354402a8dad02660334117872f0f1607ec0fc8281050608b46e2830505c9139632b80dd0e7620fa117d0491baa36ec1178dd10dce143c0bf8d511072195c21284291b960c94845422f82fe354402a8dad1b7641246ea81350a4e05140c9820f1b1a20946d18131051218e406681fb045e0a363c688410f0505fe02a821b1b5901566dd90491baa05fc6ca813517022e0c13082f7216234e42d38527051a138427184e50a1214546e78dcb0086220c0c98d8d104a01b40ba87810f061cbc39987570f3e1e3402a8d51042a368c14481f71bae08b411886150dc6360a02acd390a4e36ec6ea817f1b2a035c83d822705720a0414286e1017237146eb8d651a92015430a85b6851b169c0bf8d951bae05ac6e78615170205fc6ca90491baa0a3401f8d510086372c214816b1b9e36ec18f8023001e375c2d3852705ee04d45c1815f1b061b8c29f856b0ad20d4434983310f721eec84b87330e6e368c3d0883d04960ac432a8dc50c6a0a1428185891b190a366dd90491baa375c2d3852702fe365409a8b81170642a40c98d8d104a04c414682151b4618e4144822f0f061ccc3c681f7045a08c46c18b7f214a1b8e29f81550ad2015c02c86b70d521192146d0b11a72169c85481931b1a01b409888250a4e36ec8248dd52112375c370817f1b2a0bdc130822720f60a04142828d1b8a1b8c0ba87810e5e1d5c05c8d651a9201542db8b7f8c2a429202acd391aa2009409a8b81170613f402a8741884a10a4374c33f1b95015627e84fb06160374065820d0256093412784d32106015423246e39b7641246ea90890dd21b8c5bf857d0b0212743fb874110c21c1a844c5a70a4e42c469c817f1b2a36ec17b90491baa422485690a9032608546c688251aa204c403682b90f3e1e8439787330f0220ec0ba84e7216a195a856c5a702fe36546dd82f7209237540118043007e372c6a8831f08520ae43d087330f7220ec198865906a21a4c34b8dcf1bae18542b7508984c241246d19089215200fc11350898266169c0bf8d951b760bdc0c98d8d104a42da2d3c5a700860c940bf8d951b760bdc8248dd51ba21b9c84481430a1e0cfc849842508fe42e410a8da30c7242b432b50b9970210e2804c8210e6e1e8c15c45a782fe36546dd82f7209237546e886e72112050c28790b11a72372c18f8029074e42e46a882151b4618e4860832f06a2430c39b88210b4e178c2f990091b9e14e42b550c39b960c7c8588d39005237441d390491baa143c0bf8d951b760bdc3739089028642e46a882151b4618e4860832f06a220f432986930d2e373c2b6853f02be360a860d0491baa36ec6e886e70a1e05fc6ca87b90f761ccc39b881f107a169c32985e30be640243498dcf217f14e42b450bd8f7642ee415883ca1730e9c014831f0dce143c21482b9066641dc3d05089a16241246ea88832152372c01f8d5108524222858c17f1b2a36ec17b90491baa00ec8548191033a36344128dd102621b9c8588d51042a368c85bc289045e1d6c15950b1807642a48248dd5028642c485ac4250852372c859c325067d42c60bf8d951b7600ec854819d209237546e886e70286143c0c88d8d0af620940b5815f1b9e360c85885a1103e1ccc41d82750cb142c629f90491baa36ec6e886e70a1e15ec09881350bc615a4349865910721cbc3c08175215f01c48558d48a15b20ec39987a1057142a60bf8d95026a051429090a582d6373a84bc0cd0c7204cc3db87bb0e5e1cdc3c5883d03f209b432a50499b764294140817f2092425c0c88d95026a42a4040818909ea42ac6c1821d02be36b2855c05302a542a669c817f1b2a02e46a450a7829e054400884f5031142960bf8d950442087410b8d511b5a368c17b813305621e7c397878b04d206f2851c151213f14fc6e75097a09214ac0bf8d95026a0514110821d042e00246a88dad1b460bdc099909105621e7c39790a30f16360c11881bca12304d41408180a09314ac0bf8d95026a363409888252092051410e8217007636b46d18dbb1a720bdc144907aa09320946c6813102fe36546dd9049045e1e0410e872f1b5a1e7c17b82b0a09336341449096904b36340bf8d95209206bc41280531a9120966c6817f1b2a04d482481b102a6150c6e9473f8e7e209283ec6af0ad11dfe399877e903313a439f8818a0db15ec0b950698bc61762396c5b70b0a161c25845bd8a0600840a6850300421a3c076825c845f08bc0b98d390af606746e8422f80da05c20bfd069026a05fc8438d8d045e37142de8145000e053c1258da30e5a0a246dd472da0d205fc8438d8d045e371409a85bd028a001c0a985431ba615f40a7824b1b4600ec69c806d045a)) (q (ReplayFast.packedGroup 6 0x1ec442f880b0ed220240909121891e132288fc49b091a447609090f721a1446e6ea885ca233194c3d0883b908220ea88bc101098e200442f82d321dd43de87b876880cb01940905115883a10e2889c7b12122048a888ceb705ee3a6a887c41d086944364058808a21709e43604065a03a03d2031c063000e0192884c4032001441e2a5910584c21b12881c65d0cda140a880c1db05fd43fe0fe82a4a1fb1b3415786eea1f707f415450f98b8a1c1a87bc85f100143d626490f3900243c642f90ef8ed20482876c03502894296237841b2149426e08d909b044543ae365846f21ae43a642e90e790be43963ae80f88f331ed43cc50e39012202c3d850e1890e159436250a9a1521f92860c4bf090a430286fc6cb2016434c86ec80121b7217c42e50d983fa09e412c50d78d0a0b1c38250d59002402a869c68505ba1c12860c1292181434623a84c8a19f1c1442e885f0f520bea856c4b71ba642b4429843f10aa433640184c8a11712fc84550cb897e136a864c3470701431e42a8852a18b0b04861c1010241430638e84daa1730d6c85bc7e510aa1f1285ac8490fcd42c620d8469085e42be819900aa15b1b2c6e9870510a642a642a8860a14b10bc851c0f50ebf1f9442a875ea117121484550a18dde1324817d02f10a5427e0fe8258a12f0284063509190161dc2845c70f09b541f6404880b1095418e17d90418ed2375642f87a89ba71b2c3774d8d8a4205126c1c3930961354625f90629a7311fc21b483d84e611ec07c4547872240a22a2c5470a8a1192412c58f0bb1206e27f84f5009a054a3d1c84b0f03202c3b247778e6e1dd23a1c51b0ad1002e4128dad004635e400581651b29002e00588251b5a008c6bc815b02d2360c11a8dce845f08bc3bb4431890e1192005c00b104a36b409d80231af2056c0b490a31b05002e0fe800a830316240c1400b9b8a36ec0058d650626375a005c8251b5a0bc4005813b12da0a146c680231af2056c0c18d8309ea06040088152846b04ec125853f02a104fe2be81c700e205d2005d0a11b06002c029813e82ab14fc855413f904a36b409d80231af205a484f8152801742846c1800b1b1a352409f81c3038e05546e2413f80163634038813e82ab374c2a18430827f20946d680231af236ec8508d83027e002c6c6813b025a05a46e7853f08623714178828502e21e0c3c08841109a1ddc3cf823502aa0acc69c802f0336372c6e883250a3e1b9c3a185028e8308b417546e981060f3c32bc0ad00a2119219fc82b0f4504fe4128dad004635e409f909682fb01c40df8174827f20946d680231af205f469c8dbb03363744289857309ea002c6c6812d067e04fc00084311b8a0bc4142876702ed10c609d824b02a10cfe6dd8573004635e40968775109a1e04218817705020cfa218c4f5027642ba19fc573004635e40968177050a0cfc6e2417d8ae6002c6c680231af204b4013806d02fa37442c18dbb1ba605543ba884d0f0205dc0ba8733050207046e28d83067f092c40d4155904a36b40118d79025a04fc286815b1b9e05546c1417d8046022c0058597034d002e412813b004635e4096818f031a36ec6e88d390a26009c09f87770ef22104415881f0eb2422c8208d51067e05f410680190016007c065822b0312177c06e84ed0ae6374c21284310b4a168c37085e50cf2375c3578dce88630e9c374433f804635e40968513004e04fc3bc882b107a04ec27784fb0a0218d432081891baa002437387410cad05f60c68d39004635e4096818f1ba2144c01388251b5a04fc3bb88410e8e04ec83e8009003a019c0be808f04560e9c6e58529067e0cec281843106920e0429f9096a0fb063469c8dbb104a36b40118d79031e374409d81890bbe13b427a84fd0ae6374c84886e71baa375c0b48dcf0c4641f2850c8251b5a008c0ad8d78a123008c6bc812d0a26009c4128dad1b7604fc3bc882b107a1ddc42087a1103e2e045c182b90b4a168427182f11bae0e9c2f18dcf1b8a372c126824f06da0cdc2b384250d261abc32c8dd4a08320946d680231af2063c6e8818d1a7236ec84580d1043237548488dc52082425e0ad8d82810b021425850418276092c106904109ee00440ab50918dce008c6bc812d0a26009c4128dad027e1ddc42087a105e20ae2845c0231af204b42898027104a36b409f877710821e8414082991b8a0bc4158508981020612199c31f074e0cca83dd08d0ee91ef63ff87bca09304b409f50398eee21043d082b69fff05746c14b7f8af61692271c5e509c5209641282111aa236ec1098dd5004635e40968517005604fc3bb8841103e375c7ff85e30c2218745bf4fff904a375c18781ee96ff374c6e886e709c520fe18f8429066120966ca80231af205646c1823b0276059c851481b827613d427d815700260832399c57d1ffd138e2ba85a084a3178c2db423580da008c6bc8027025a1dd411a817509c204fa11ac775004635e40138dc5025a1e0c399878d04a2360c09f84e30a2e056c6ea8dad1b760a141098da3046a07da352c5e30ad1141623f846484a31dd40118d79004e371440d8dcf104a368c0aac53f026e008c6bc812d17022e0c09f85050a26145c28c8dd11baa372c32083250a0616ac2b4856b0d4a0db4128805702a9209640d8dcf0a7e04dc3ba80231af2009c0968291027e) (ReplayFast.packedGroup 6 0x1f1e7ac879387fe26023b4c27904c2256c914898508de1d8607c87558eba1b1e42f876888731e4c4b6898708ea1b1c134895b0ec248a44c284b320162004401880510be215442487e50f8e10e44bf806308061d5490387e6887309a44ad868b090e159421c86c48eab1c344c68755241205ac0b487b50c36189c6cc86e71b211ed60118d788eab106c21780d7245a484221cc98708ea1c344c684b7099220343da87551006215442987e50d9609a44ad868b090e159421c86c3130a192420d842b0dda0cac404920507be0fc48ec837890130e9c4c047618d8e09a44ad868b130e26240f8900703c6101c404880b106e220424387610d8a366c1ba8f829103261c4c4840703c607c403184171b291d864c38989080e1a2c43f8881090e1c9c33486c30a9615742b185ff23ce4662363c98708ea48c490d8db700c6121c2b286c7128e03e44c287610cce21244c68805246712dc264521b930e48c423a870d131a12dc90d523188ea2624877d0ef200d48be345895a8abf19a42af86bea45b21fc915c107213707f484d5229890210e2913c4870cd21b0435f86f90d12158c8f34439883a039c21c47698d0a0b743b45225865a0d5a3c9c98712da1e4c23a898d096e132413090eea447047c24c83bc887319bc21c500188ea03e489d90008f271e4c240898504c2251e23a90ef20151e4e1308279230a256c4c2900b1002217c3c98685128d46c6386866923621be490791e692db261c4c5896d243e2632910d16f0d3548563268985083a485290fc4b72401487623a921b899243be8f7880492db262c4c3896d21de25fa4b6c9872436262c8c2896ca437261c4c5847f12db2614805880110be25b290cc03100b943be2aa827508ea19f434f88471092201420184cc92db19f4877876912da0aec16e8107232e256a90bc51d0cf213dc2b452158c92039c21c52138cfa1a7a908d0ef12d9461620e80e72309483e2d786730dfd4836260834708c9482e1b28464928f46944a347b9885232aa02ac0550f711f5e42c880b0fad1fae3f588588fcf11ac20d87c70fce0d6c215854b0c921afa904c46b06b6481e1968980a40b03240eb8946a40742dc1aa5201a1a247fe40291fd90921d848fd469da2f21a728fdc47b23f309d407c51f7930216ec2ce8ea2a3eb11ec13a855523e703e43d1869ea3e319a436051efa27203e28f6d11b05fd47ae8858966a3d31ea417e51e78dae1b5428151e5895e1bf28f1c8490f8d136e25f871309b5217642f885d0e091e36420878ca3c341f434f510b8d1619a488542d18d9e0b443428704a1eb43d421f9188a3bf11cc16b90f484d709ac33f869ea3bb165c37d51db8aaa0cb41ad442d883610b221ac435066a16e28ecc347130520c62ff8847109220c28d5c4812355475e09a8224828b08940a28226a1cf0b3433e827108f6439c3b451d58eda474e3ca82388e7300143ff8738a0cf04e483351d182b23a5a8e7c2dd0241473620d80d7085d472e16c8120a3931f243b147eb90161faa8e3c7b50ea947160318d9a8ea344e43a851c390be1f6a8e0c6d9237f19a437c51bd806601728ddc95307fe252a2fec67d0bf90a8609c82a0a3731c4c8b351a585b646922fec5c50bfa1c248dbd0db105d46d689c87aca35710748d54833906a20ca8d9c45108c61b028d8c6890ab21af28d7c5510d3d46b60ea82cb05fd46ae3338438a3531ea417f51a78f660bfa8d2c1490471468e2058ba68f1320d43c451a18d9a19f48cf425784ae214a896c2c12259444e0ec809f22260bf23d5d0c70f55467e16b9188a31b11ec8c6519da2f21a6a8cdc0d701e51dc616f809f0ed2049442f87711002202c2648867091a1c12070c0e901c146662cb86fca32f1b6487d515f896e1b2c8af47698ed221748cac1212327126c38251918982463e0598bc4a137426c113852b044545f625d917ca31b03d48c5c7a30d35095e42a884484ab09542318256a2fb1b2c33e841b08da19348be5189a03204828c3c41b0c9a10ba8c2c6750871460e06b9164a3030484820d04105fd45fe33e86cf0e0945f621787e50fd62154405884510c2216434c870322f717943765179a0622112850c4b72141420620e90808f3721543cd517788360cb42155175806202523b2c84b10161d9407c517384da45ae07a916b0eb945c610f8116a2df436c42147ef90be1fbc223516d83e608da871d0e305fd45ae42f876910ba04848b4c49b21a5459e25f840f0906135a8b2c107022d1ece3da87b2a2c721943efc8350fbd458633a86f8a2830b748a0515f8e0a4374264515d83e609b411b515b8e2e136a8acc4770a9e1a7a8abc2af1bab43bc6ea82fc9b1b07f4113822501c636328aac2df21f143be16b810121dd454e1708314898b11c420084c4a2a3130c095514f884212c28a6c53f0ad5452e2ee8c1ea2930d6c8a3c42901e5157e2ac855f228b1b5437c414581c605128a1c68b0d811bde36590d28abf157c28185a90dae1bda8a0c6cb225344a409047738f6a1dca899c2dd226544fe25786f8a27b08dc3cac8490f2944ee402913990921d8289bc59d1ff944d634486870a0544ce88f90d322632174433885f101620043b8912fa1a2123c090512d85f60404895d0f10f5144a680b90d281c3038401051278d9612dc86b90dd21a1418e8318120a24b1b6437c51238f52))) (q (q (ReplayFast.packedGroup 6 0x166c3d092c7a0ee0cba962c10125054b0e2378475136109ae130826b21de26c2135d2c504c209dc135884b25864434326900b248e2592135c26104ee1544350826b0c9a25aa962c26104fa26ec4a389b4a587251c4de52c1a0921efc3be4e4f9ef210a472752bf8a4a0cea95ec0a1245d477e21591df076545e68bc8698a57703ec08b52b98a520cda95bc09f1c454ad693f811aa567117c1c052b1868e0f52957c497076149ce2ce927307554ab642c910d09954aae1c387a6a55300f419c52a78142048a952c4b308d20fd419691c4a19b433421752a3a3ca045a950c2090c8d4a7e3429198a53b1924892529b8116046a94ccee51cf205747305297a06a045a94ac2cf21854a4e3638800a523165c945528f8b864a361df8499023d4a2e2a581e30bfd4a2625586fca1730cb425c90b908594a1e0508810a50b4674217528385ae0482940c649085d49fe01e833aa4fb0284079927ba2721f7293cc861206210ba91dc40b247549de207848309b149d61a180a124ea1f726d1cda3085d49d68f18358a4e7125c3765271867e1cd2937d1ef0fb949b6207812aa4d7041c36c9262a113040484452698092017a92fc6cb0cfa497a933c7df0edd49963659242a4c71bec37c84b10a46161c2dc51cd8c924732930c59701160eca92fc5c30e05497622f86c4a4b71d7c07852598d1a08043235257892e1c0a03cc079012945a68b491cea4ab11f48c2525388fa135a928c503249f0e3c2e983d4a49b48b47ee524b8d96492633e8702a447027c16f90190249434e869916f11011e8e91a87a304d543b61728868a16f0d6c85b842a81d703ac87650678102419a3eec76d0fba488a923d2350f462202922c59b0dd9490e16e921521a5490601880950022017a91fc4750a9e0d6c1ac844501e610a434c523d8cfa1c121e8d03707a20e5291dc34707ad48e623f9184a46f1b2c376523584da03e2918c67d22bd48be1a183bca45b00dc19c483581da20d290dc709242b219c909d09102494846242871909ad4826242870f09ad481e05a880109914816259864d2407402c819d033085547de21690cda06243328efc7d50fd1476e2228356a3b30f048b18706a38b10b48188803098d469625c832d240610b28d0c0e70cf1467e33e91998d961c128adc59d0bf5445e2a586c2a1db07fc06a50b18a520cea855c64d09764292853c48509b1422636782cf2311421e259864d098e40cc217506da16e0d5a835c54302ad414621d909304551ce639c87f6a037002c0118224a01f147c19d4da38ebe03ca6bcc54f06b50d563e883551af20cac324843a9b3319344404d3981f244e469c4d798a9e1a8269cc8050999263640084cc93171b641544355a3c61f442a78355088a1a7a4c4c3870775261e0fe8254930b010419d498381160eb24c0c5c505b61c2242fc6cb22a9215628f8336909f1a2c361484d868e0de2424c2692001211e32486ec908300cc01b8436809f013c232483581d6008221ac41d0869157e386855e854f04e4153482d82024682415c10123bd1f6e23587da904f1a148d2481788ea445a40ac4b32161204616b901a89c704e485343338a0e138a0c0c139030105f6097817c837b14441994133826606f2407c13120d91ffe096906a83f304cc0fc41f7826607da0fdc13303f507d609981f4829704bc0a54175826205d20b8c13102e105de098817682e704c40b9432f863e0cba198c31f066110be20d842e8857106c215473190821cc23fac84f0fe91f5641a87d48ea720d43a947c190921f023e8c849108d1f2e42a87ca8f9b21543e847a790be1f321a2c7a706891ff63d3882c8f7f1e9c3df438d8ffe0e323acc82b0eb11fe642687f88ff7213441344e9902a13a23fcc80f09d11fde40b84e88feb2044274449d8ffa12723f9c7fb09391fc63fc849c8f9b1fd424e47cb8fee1272223c7f3088d1f063f88446871b1f341c6473d8f960e321a2c7c10689001639e80048e6b1cd400247318e6200124bfc67d12db1b3c4adc101233d220633f900e90ff107469c4853897e456a09fc131027d20de09c9088901704dc8554809827241422efc1390bbd0cde1928336867b0c9419e46478842191a06ac42301a9055e09b815689bb12fc26e44d9897e136226bc4bf09ad054e09b815282a304dc0a8414f826e053a21dc41d087510de20e8436872b0ca41ca4339864a0ce219dc32506750f5e26083d689bf12fc26f4189827206220c1c1390305061e09c8186830b04e40c243d989820f621eac4c107a90f6e26083da87bb13041ee47e78016368a106c13b0419055609b81548873062c84341f183e210e23edc3f923b507c60f8898b0fb609d43f3897f0aaa1e4a3f3c47b090646e44c692150fcb03e433e918a8fb707c44c589890f8f154413a879388f61d9490941f1897e12140f8871922ce135c4c0897f07be103423c898306860e1c05083bd0fb6217c3e1874d0eba1da61ac80c702d603e20f8c9890ed207c40f18793090a12fc8e284d71b363d7c1ba8269245e1b123c9c98903c607c43c9897f00c610146ac84d51b291e4e387898d1312078c0f891f71312078c0f88769090a12fc43f84d50fca256c3e39229130a1e4c3458d95193e1f9c357836506e23e042328f75085203b48de8e4c8fcf1b0c7bd866d02d243b478647c783c61f1a3f2c1e304d2) (ReplayFast.packedGroup 6 0x1bcc37782b10f4b1e943a4928a8e8f192488b91488e7b0b641a2c09f024907461309000828f0b3c08090f2800b07c41a281472586001424389bb03a2259433e8277213e166e4b6897683a34574181831125b1001624381d1000a4ba2135c80121b602d4972400584d6402c4019031100212cc20d92e10c9210bc21580d701b6036418f80050896112408386d905c20aac25890530b260612135d00b25264b720e8c44b0892401c40080b5210e4bb408386d905c212c4155816f8b26021c0c24147868a121c228844f06a24b0c0f8826b0e8e223c4d889bd1376193443589651eee097412c814703e625440ee809f02de427c4bb416f8976106c366810105a6047c3b5876f0f3640c486387cb0f120a5c217842b0dda07440b7857b01b616742cd85c70e7a0cba435c64d248d1d1e961834503e209ac2438451089e1d1c8038801016a481443589b7105a427c4ba486ba00e200405a81f1213e4b144be864d10d5427e228844f213d4816976909f85c2427a3a3d007100202d486d92e5210e401c40090db016a45a43a350878d8e25a24adc969252a25ea3a3c4072016200c86387cd100202d4259896b10de21cc3269205210e00b406c92da868b1d1c0f8895b068a45744b2854d12ee4b14367909110ce45544a8515d911a224434282dd211225dc08386d925e2457437c8649244e26ec8e7c88121a6210c24d80b5239d457636c830b0e220aa48ae89baa5e31e5c3ca909125cf218c8b4434583e21d1c4ad92c306894a4608082d70d9e43d21a2c1f1068a4b9c8038801016a4a44977d2c50a9a25d2948c345200e200c818841b096610bc21580db01b20c7c948854d200e200405a866925da001680388050fa220348e38801080e0d4406b80b5258a19f443b8004a5db4b144bd52eb89da0612948d007100e20cc40080b5080e4a44969900710024b8686d80b525c14b9e0f892e706894ba633e8771129d4b9e0f884070c92401c40388332522200405a92d3200e200486d80b50c924b8697086f9224a1b24962915512894b8605a830b232e4b7e33e92c50ee225128cbc107232d4b4e962897b0a9b041c1709196868b0d4420390071002200c402880d016a436c81887d1238e4b9420d84b325c210bc21580d701b6036418f92df0d8e21bc33489690cfa00163f786990a9a4b4c04c80a1013a0d1400252dfa00e201c4198801080e4a4436392dea5cb45a44b152e3a58a2562970c407200e201c419864925224a4c96fc96925bb19f43b88942a5231c4435f92910dfd4b2e15d812524e3027c4a1495ba5860c0c18892712596256c32492d912ca09ec44589baa5b34b2c4ad908912ee4b5e08386d925ab084c154495ba24a1be44bb86c912b54b2e33e8685137609ec4b2527184c243ba7efc5231edf160c28147478e8e26c47abd0071002436c4db885f129d1d3e13a90008e8f07c4961826b0e8e26f480588032062200486d80b5096622643a7842f01ae3634962922b12f936368b4896a8e9f26f48058801016a1924949896b0e9e4b144be82e103fa0c5c3fbc255044a1efe21c82a48e9f192444c85e30e421a2c96286c31b1a25f239ed0770e791d2e3fb87bd065d1d1e0f892c304d63d5c3a587bf0e8e3ddc18b8f6f03a60d444a8809f018e1d343a780b525b13dde170897712a2217c80b92c48e8f07c43df831306161d1a445c6a104ea1d923a3c35111161d1c7b7c3ff133d1d1e25d8da301b603643a3488b8e9a1d3c05a92ca8e8f078c447888b0bc6031c04c809d0e621d1c3d0928b0b7616747b38f6f05ae0ac23dfc88d0bc6192432689bb0d161b0c3608d8d06260c2c0f1897705ae3d8437385bb1edd1d2e0f892c30e961efc435c4bb2016200c818842f01b210ac016831f218e1f3440080b5080e0d4443547bfa016201c419880d238e201489c8407258609ac7bb864d112a225c32485e303c6031c0798099013a035c06d80d908521cc4115874711064a2c2dd8fde8e973d5c0f892c304d6178c3a587208d4309d42a886a08e9707c4189900b100e20cc40691c71006431c818840709760d44938842b085e1b2c01686ed0b3a166c19787bf0e964a2e0f180c7019201a4047486ba592047c04f928b10d61bca945c09f129549c634586490d864a2c0f186e71b220dd47b14f57a5863d5c4b2826921d21bda7abd00b1006431c81887cd100202d42038f57097607c4961826b25aa4b5c215842f063e00b406c927110de4b6e379895ea5b3047c964c49b02024b22938c4bb2016200c818842f01b210ac016831f100a1f4486387cd100202d42038d9924e14b5e203864d12d209a496b4fdf8b3a3f7a96bc4bb20014b5680588071066200c40080b5080e0d449658f778c921afc94586e71f920dd46e04f57897607c4189830b1eae25942f186cb0dee0b748a0924310c212643e685bb133e0ffc2ce83b101723dba7abd2c31eae3dda969c0c3023e022c968c0fb023549c644a89a30de7167437986ed0936125c366811f07620ac4034809d24e13dde8058801016a200c1a892ca9eaf402c402913903e24b0c1358f771ead4b3e05080c2a59b028408f4f778c920c4c2f181e304d203cc06b8429045616ec4af88830b3a3dda7abd00b100a44e4203831303c63d646c780f106d610a47ab52cb8d964b14964d0c7206212ec215842f0dde1bb401682b10b3a)) (q (ReplayFast.packedGroup 6 0x221e16f894e8b531a2c13d909f03fa1b0c1138225007e148484c400583e204a40024341a4ce0f020e8c6cb21a5001600281f1068207422cdc7150cd20c5c6c686fe86834b0c1a085a90b36221c4da854d12fe25d2443c54d0ecb0c8496f92ec8b531d941a088991112221c2d489b2913322642598711045a414c4bc92c5016a20048848995090e47aa1a0d2c3068225943b289bb12a21cf43b6913923f11d9644689b9112216a613e855e86830d044b189b30d0a1c5444c89b504da1d94844869b253a25d21a0c3410b52402c4008805016a44e48fc895a8b531b648ae8715224a1bec32485a92016200405a917b05760484092849b013e25548698942a2f7041c15482ab0432046c8b4c07b030945764b39149a526402a1a0d05311320d027bbc04d2431363630c86be91331c44334827d0d7e1bfc2b2861700c6406c1fe8403131d0d06259841b12ce25e434286cf05ba4b14080876b0eda02d484887cb0f822004433838506821fbc38583df07e216fc1ea89aa90db0ca425841d1a586074443689bd137619f4365889890db21b497489b490db21b44e1867d0ee2255a436d00b1002201405a87d110da19344dbc67d112709d434d488f8a5619e2436d09b12a9074600292c3111e07440f88893136e26c44d984b710da4a444ba489383e20014961888f03a2224c4dc888d137a1c6c25d8d8d12ee0b5c7bb830712a2421e03181d71b353dde0318dc89b1b1a2c13d8747213e035c36086491b45224e13d84b311261c6c436908708064424400880d016a471c7bb92c5062e074c6c680c6a10f4a444b7486d8e3609ec170831703a6018c8438403221220144069139238e03cc06380d7013e21b43a35087a10e2522876c80d238e031a843c2df1b91224e2598893132a4a448848979100a44e48cd874683a3421c0e8896512a221be39e876d227221ae13480f883a307c4259886b10de1c6c201910903a2200440680b5238e07c4876914925960c5a8a4c1d324e2031a876c73d21be255a447c1f1000a223c13d868b222e26cc87689b8a22f1c6c87050ed8d1609ec25990ed222e438487951178e3643ce9488978a1db1a2c13d82e121da43840f58316a1db1c6c8058801016a254c84dc2df0689223e961888f210f26dc4d8896313531a1416e915e911f07c49618005111e26e44b282dd210e0f7c20589a9133e02841c381250ede1f7c1df85cf12a1223e243800503e212cc435871b0aca223c1ef827d21c21afc22f864906f20cac90150878aca1c6c243827d21c21afc22f837907023d5e294896b806e42ca447c56503e21c6c259848703a21fbc87086bf1002200c406845f0c9240c486391c708560cac1bc840b0d8e25ac4b0895f0d96028437683a7018521ae4e090df12cd1fbe25984c68f4b11341ea4321a1ee402a002c1f102520012135d0170e1100160f892c3000a0c8413589b113261fbc4b287a50b3726ec33e854d0b351e960f88965080a1b84388827b0a9a25dc962810105ae1b3c3b5876d0ede1e6c8f191390ea603cc06b80db0cd2089c35f81f30a960a4c1ad87a505711fbe3f786f313751fbe3888685238242244bb426b83e20c84002826b111e401c40080b525de401c402913923c61f4440080b50fde21ac969488f864207c4002826b25861c4413d8f57080e13344008805101a02d489c91c7258a03cc4ba80d7111d3d5e0f88005064209ac961900b100220144068407016a44e48e38f568f4b0cb43d24f5784f61c4407980d7111e3ddc18b81d30192022c08d84af237d223e08382e102360c5c04581d301911fbe40080b50a9a223a135c7ef04d6402c4008805016a436c84387d123c644e44358f568fdf401c40080b50fde414e38891c09eaf45a44ae4321864207c496189b1137a00144c984051eae2594365909b12ee414c4dd867d1131426e36584bb258a040416b876b0eda42448c490c723c644e4433844501e61c1c1ab8359085245ea829c88d0e8e035c4a880f321da217a7abc6cb0d0a2266911895090e7077404f80c6864307c40028321091221cc7ab827b2016200405a909f11324b144be4f778576048409281011b1b027c4a24899816a436c962885f1289223e962896e90e721cc135c26b200d21ce8058801016a436c6c6900b1002436c86f885f128521be4ae90df13310c86190886f243e26da437d2c3000a402c40287d123c644e44358999201620143e891e3227221ac40188010c9a02d4964811f013e2522435c407247d1bce2a787a28643001496181f106421bcc44389b5200e200440280b522724b14079897501ae1d1a16ac2d521f11d1e13d922a8de7402c40090db0de6270c42f89548de7402c40188052272101c40691c723c6431c3e68801016a12cc0f8827b0d161d1c962896f12fa21ec43b86f28e8f07c408382810d1609ec203900b101a471c402913923c6200c86390311002436c259886b01e61d1c06b80db08560cb43d282b11ba6226484d486b9332217c4a44321a00e200405a90db25ca401c40080b506421fbe36392e28643401c4009087080e12cc0e8841b100a44e48f18803218e1f3486d80b510d619ec3f7832122d225ac437895d01e6036c06c92db0aa64522435c2810966401c40691c7100a44e48f18803218e1f3440090db016a101c8b4896b10de21cc4ae86f38d9603cc3a380db01b2) (q (ReplayFast.packedGroup 6 0x87c6618d2b17ee1ffc3bb8132a797319c61e815d1a4533b666a937105d20bac0fe86e1097e33b49d193cb0446089c9d5818b0e4a3014357816b18394f2e17582e903fa117422d825b26e204e40bd86e108b212fc22593cb189608940c793cd27161c9431386230cde197433692eb27360de40a693cf27a32e1c0b48b5ea79f00cc03053cd85d60ba40fe93a308ba116c12d8c3d02d24dda9e5c1390dc2128422d84bf0896050c9d582210e4a49649e086c2a793088c0c8811a99db33549d18c0a99ab33b41828cd50616302a66accd502d6057c676830b26ee2ff29e2c24b2771317662e86e718c54f0629f939aa777130430485dca6ef2d6c9d78c1c99ab33b41849376989733549dd8c4b1926056c9e453bb99aa4f146154ced99da4f049dd81d319aa312c9e2cc2f02be30949d78b5e989705640b28c4b275e2dd29ddd3c119da4f149dd53c999aa31149e3d3af16d54f166718c3d02b6319c1258223172646f602691bca78701340a953bba7860c1c6058bf902d2056c9dd53c399aa30ac649854b02b64ee462253c199da0c0413b93bf86064ef66028bf902b2059c9ddcbfd277305440a7853f009a2e1a9dbcc3d02b2319c5c993b5809a053a676c4a309424eac6768277041e0ab417653b382be313a676cced03324ec66578ce302d6057c5c98d23275e319a676d3ab0946128422d845d1a5e085c15682ed04b6338c6768caf060e308a9d5c19303164eac6338d2f043a32bc6718ced82d62e4c02681530a7e348a5bccc97198e05ac5bc8ced275f01349d6c53f02a534be6978cf8a75733e4657815f1a5e08746715373a6e606849b3936918b14dce2609373209e31669d593ad184a059c62c53ad82c2056461a53ab9856328c0ae8c44a753128497a5395984a06d461c41c5838a070c5ec538386060c1461150898d0a42220ffc45b08ba09640ff82010b790a669c18c9705e2324a0e4c29905d106e69d49395037207229cad39519314ea65ec8d03036e32a29d3c72518794e963ba873703ed4e8e25f812aa743022c08c539f981e301417b8c0aa73b085408d539b82a6005c2815399829a096a9cbc4b325214d3616b89d8839307340e48bc5269a31129cac1bb036a2f3c9a68c50a72713b40c45391809a4e3e2a18152a71b070c0388174a717128425f87270e5219a437e5389810202da9c3c35100c54e1625f812b18294e0e17982f5198d4e062be8174a6ff014c97e537d897e1c8413e8726a6f717743088d06a6e34dc41755379809a00829bbc30b18094dd60f38720a6e7130430085dca6e34d6c174536f82562fe29b6c3131879277e26080a113bd4dae2f1933ea6d313049acc58f26b14d9e260858f0a7217829b2c27704b94d8e30785dca6c302042ef535f84f21c929aec22102354d6e25184a126b51fbe23487eea6b707f415653598a8617829abc21704b14d5626080b2a6a7128c08b53518bc617729a7c54310154d36260934b8102014c05b4cd5a69633546498167185d4d2e9a58ca302d230aa9a5c16502d630d29a4c1671b1d4d1e02c805307ad20de2c4818f106d4d161b59092a3e31c448f853438b9e1c1a9a0c34307d20ef299fc5830b6d4cf62408667221d4cee2ea834d07a94ce62df83dca66f0dc428f803706794b3e1f392cea3bf11ac8ef53358a36148c35e533388e2133216ac6cf05a90eee43288670fbe44341dd843d098d060e0c1818900f606a23abc6390ead4cc601b851f06e20cea997c5890a4e064c2dc532d9dee3a942f98ef0a65735ec6d7815b1b094ca629285290dfd35fe6bf816702c235c26bfcd7502ba35fa72cce591ce205747585327845603441064f0982ba058478453258c021d0a03fc07f01594c8e29390989e1705740b08f0aa6431e8483890489e9b0a247a6531fa38e203298ec4730aa24784264531b85a6275298cc47d21954c5e29d8690a62b0efc24584c6a62712d42635311896a0fec26352c38c660f2c31552938cfe11cc16e92c323934a4c26444918ede1f7c248876c86b711ec2a780f923920d6a248c0a106861f0424883bca61f11ec07a530d88f61bca985c10702314c263659222a60f404437d516f8d961a6c8b78702a60b0e4401053038b0e0e52980c0d500414bfe01c803d086d4bf603b80b091130ffc44452fb9d2a3a641448e8486430c8409050cd8966433297cc3cb08294bde1c383bea5eb16cc37d52f38b9e385a8cec64d23391a76236869d085d4bbe2ce86cd0de1137e241840f09bd46768ce842a8f2f42443cb43418682049a8efc4b9065a477a93ec34324f94bb633f9270938b0b7416f82d713894bae02090b2a5d345bc34f52e5891a1322971d0dd098d4b8629e853b08c94b7e259842ea5bb11d45a1495b8a3a256a117c22f057134be69586e71a5d374e196842c8fd71fac6e952dba4421c1283ec69b20fa131a942c64d25094b6636c86fb05420ab2969c071035e05c2965c40d09b90a860ca82a0a59301ec97552c3891e12348c4528b82f6140a3ccc79910d149c6236864d09764a12923c48321950b468b782d0a27b44f4431523f889a135a915c96b06f1489e13d868b222d487e326869aa40b121c2b28378a4070b7c2e2826b024147e680e9294a3d707741698f72a337002402f517b84f6450a8aec5c50e113636040802092b7146c37f489983ba031a444c59d0761) (ReplayFast.packedGroup 6 0x9f40a58c05062232ba0a5c4c103ce0c0418680b31772052c0e68c148297130425f8a150b86284c4e69293142d011e0238c9719f20c4c6074047a6aa0bbc0db804702962f1462581b9195207fc6518b6b009a053c0e28c6b0326329c804833283ff052c9e38046838b04fc3c2833f05660a141448c990496323a0dcc14b008e150c0a9804d16d5052e02393550982079c2ee8233029630e40a08b8d02fb013402e414ba6aa011c11981b702fa079c0e2853f02a24d6c0ff8c290296071c0dc89df18660a2411a8c2c83ff14fc0a980170022001c0a884c10bba04dc250849f028606642b4859522064e6c67281fe838b4d540238233036e05f426081e70bba0bbc39781970efe2f045ca857d188a0714620477f836e0bbc9aa804703ce05f4119872f03321dfc0e681c718ee0c1c600477f8982128422d844b142a170c50c91f10df6285c189855118391cbe614872f029508ce0db817d0982079c2ee82ef027a052c119877f16ae05a463f93b9038e4d6c0dc89df19fe0a249e28cbc96af31c4397c72f027d1dfe26081e70bba08cc29f815102a64d6c0268b67038e06e44ef8b7b051208d45b74233846633720bec4c103ce17740c5818f031a05f466e8c39046705a468e81cba75e2e320bec17d26da2fe20bec4c1097e05f466c8ba10aea144c01390490efa1cfc2d283a1082a33420bec4c1097e05a40be804d02a614fc5d78d1b004e15d428990490efa1cfc2d283a1082a34420bec4c1097e2d545c580270aea144c824877d0e7e16941d084151705052e5e58bbb02d22d5a023d355036e130402381e70bba072c0be818b02961dfc5e58233177905f626081e70bba072c0db817d0efe2f2c5e0857d188a2ef40ad8b95032e2eea622c2ef00da05d43c2833f05660a14620cbb9060e2f3a3bfc4c108b612fc22e844b142a170c5098a1923e2285c94989cd04ba0c1c1848c2282fb0bbc5ec8c5f190e052c0cc8d250af605f43c2833f0566307c14283071a05072e3bf81cb17b2317c0df8c86839731040e581c1178131065de81c718811dfe0c5814b0efe2ef40e68c510612319a3bfc1cb179608ce0ad8bba8297317c66e815b1871011e9aa8bc5192631140b18ca3008e072c0df8ca926ce31aa023cc93188a058c65181b7098212fc0238ca90bba4eec30593a9194228641f88a26808f4d545e28c45008e324c62582ef036e128c29b814b027e31ac0c981910236311464984a108b6117410a8221191e096c37e823113ad052e3c187850efe0cfc0a582b3045a08cc14082ed1931331e5fe815f18152e9622d845d26c92de664b8b792766331a0e1c053029d06de0e181b7094612845d28bd719aa4d545de815f02b22f2c5dd8277041e33b46958bce99db083c13b84a309420c1417693ab05593396250845b24b2191c10282ec99ab070c0db919097af13048c7935519aa2d5e5eb853f02a601345ab4cd582d62f2c5ab827727692fde6768b8683670bcc0d98bf699173264627c2cd05be2fda5b1cb6b16c605645af4ba5836e13040598ba497ef4d3466a8298838706dc0e184c10166079c5d2d3a31771070e0db81ef098202cc5dc831317bd06de5fb81b703862e9468383131829285626080a114292e966278bf7038633940db84a309422e9415584c113be0abc641c0a113dd313e5fb81c319ca06dc2608c4f174a31dc0e3937b1a052e9622c845b08ba112c0c5818f031a30cc6808ba50a26009c68390492716189c308877d0bc633f4681873f074231762ba85a2989f1b8426084bf03ce177468181cb038e314463b8439031e30cc68086e71a0a341c187872119961abc0b48cfe83870b7c5fb81b919aa070a14cc2cd05ba271a0e1c4c105ba02844e641b985ae277a0dbcbf7094612840dc82ab036e070c64c8c9718d627141428071189e05c414c876683872fdc0dc81b709461284155845b08ba070c4e28c4f1896096412e8b79042a085c4ef828519161b9c08d819d1905313e37084bf04ee09e43928c4e83872fdc3708ce5038631440af815902c2332c6198cff043a34143738d071a0218549be41c397ee06e463b8ce5036e128c370845b08ba070c681813f0f061e1c3c687fd18ba34143738d071a02404c9be8c4b198609640ce939ca027178c30a861b19fe33f4697c3b72025317662e8c4b1866087c109816717da32d49dc80cd051208b40fa4c5d88b6117410e821704b2330a0e1cce50982116c22e9373209e150c68081510dce341410e9356836f070c0db81af18ed070e64c81c318d506e60dc86e1097e3174697827726bd34be5fb8c5d0946116c22e8c4b04b206449ce4c5d97ee128c2508c5d18960644661811b042a34ae15489c499db05ac5ba4cc39932332c0af816b19d931760dc8bf70dc212fc6618725062231749a94ceda772314262ec1b90dc22fdc9be84a30942086c108821f0552138c62c8c310c2a31744e28c9902b230ca661c4a3094209f435c8cc30436084462c82a909c5330e9d1935283732fdc04b93ab18964dcc0dc8c4f276e32ba627c27704f233546618c4e99ab128c25090fa9987330c41689f699870abc67c4c4f93b2439c4f34bf78dc212fc66a82eb26e233b413c82410e4a4eac5fb8c67195e056461e4c319862325c0ac8c4e97ef33549b882eb19da1b8425f82790e4a4eac17481fd050208b40c78d2f187a))))) (q (q (q (ReplayFast.packedGroup 6 0x244648883e911f930062d986fe97f335fc6cb4bf7864a0c9c9024bed890210da5f3c2a105592f86474832d11dd2f66139930e97af0e0c1544bcf87fe456a426c40b109910ce219833c978b199c892458b8a72162c2814bc18142027c4a64bbd814204925ddc77310d21c1a5dcc03d175f14948594ba58b8602845ec48bf8c2217722d7c8bf1182140a22ec0ab0b9e2f6222dc45b008e07c222dc2ef08b611742d7939e971704ec09c82ac854301ec1504b838b2a140a272c63909c92d8e25f86b90e511dde3bb81fa88b7116c17785af808e07a222dcb830b5e2d8c22d8f7706661ae45c94b838b5e2e0c1778b6f16d707f413f433386662daa5b7c4a309422dbc1544b639706116c02384a3094200ec107909925920ab22d7c45b0b5e00c401d8b628b5f011c5c585af04f22e0c17784a309421ae462c820f16ad2e8617f911b0e112e3603d92d88b5f011c5c1845b05de128c25084bf171a1ca439285af18b2185437e8213055a2e5603d80948b5f083c10d821d0b5d2e360238b8b98ce32bc0ac8161187a2e4c4ef8d2297070bbc1748b82830f04e40c384fd004116be02384a10dfa08a42d7909897070bbc5c19384970f00ec9914b8385de313a5bdc52116f300ec84c4b6f84820baa5b3c57d02e52d7e29f815096b718e40fd4b5785d60aa250ac53f0482054222dc45d08b5277e290877f806a42623adc1fd05d5117617793a288b7128c08c4333970e059c5af42b386ea018211ac7a10f1a07da119ccc71809072e0508bb883930b7416681b985ae28ba0dbd07b209106ce29f804d02ad032e2bd8174808f011c0eb80cb03720bac0db8047036608cc0e581c8837306dc02381b3019608cc0e984a30942330c4e281b905520aac10b81930df908ce0e584a30942112c107821d0436445411982a9138a31446828bed196a058431c80cd16f633fc99b8cfb005a10a428a84e4839705440a7853f009a2fdc10781cb04674e0c17541cb8946128415489c516f5032e0d9804703a6128c065875b0396064408d827708b6117411941cb808e032c13b8333036e1dfc0e581d316f22f5c11a82ef036605040be8b670afa01c40ba8785067e0acc142828916f6092c5b7477f84ee074c2a18153009a2fdc9dd93b0846b06ec0d781cb26d2150c0a9804d16cd072e0e582348eb7011c06582770666302c0b593768667011c0658277174a072666381d3039108d668e816b19b908ce10a825903930c2c9d840cb808e032c0e984bf046a2de417b812b1815032e11a8233045a06cc0a18141026a011c0e981b716f20ccc174937103920a040bc817b26d20acc3d0878d019605349cd863519ca07dc330875b1981032e0a984f90a7e008406581f5196605ac65e433388b6117412c8c4f0402332c0b58cff16f6206c9e042358466090411a4233866609e4119433388b6117412e825b03924dc2119c1b30942116c25f845d041e087412f93a326e2064c37e8725184506ce02381d3097e312c0d98277046605649b74233808e074c62581b304ee08cc25f812b17f906ce02381d3046630c462581b70366056419982eb18a20bcc3bf4333808e08cc0d9815903a630c462581b705de0ccc3bfc4a3094231444e2828105520acc10982110f42318c5f090710a2e00ac82441b3808e08cc0e98c3126e6312c0db84a309424e5461281b3066630cc4e281b90552084c37c8311277906ce17581b320790cce0e993bf189508ce119814f009a2d7c0b393b88467074c62582770482313c61981671429011e0db845b08ba011c11989df0efe4dc40e4825b26d20ccc6498cdd0316063c0c68c2f19b22e842898575004e41243be873f0b42338c2f1938a8667011c3bf937113be117422d82330392096c9b4813905d205ec0bc8281036e128c5ab81410286062c0c88193191e32a4653833327364d746724333845a13e429f814d0042328c065833303ea1e3440f4b5796ae011c3bf937113be117422d82330392096c9b4813905d205ec0bc8281045a06dc6258223044a30b461c818f186e2d6c5c184f90a7e05349e88c3500660ccc010881d01961cdc0fa4b8382a64e6c026851d27a12d6e25f86610cba4e9a5abc9df08ba116c11980470efe4dc40e4825b02720ba40bd8179050208b409e81691896088c112818f031a2d5c9e88b8b16de2d5429f851d0a26009c9cd90490c6a4e925abc04d0066054c27c853f0042346c5d78cbd0196144c01381f50eee412250accff275e2dea4efc04705d61dfe02382348467011c119877f05d6322a3bfc047046606dc25084bf04f21dfc39487250bc616cc37e8ca7043a087c9b98c2b17ce32a428987ff0aea27363be873f0b411dfe0238caf0467130411985dd0c1a184411a82eb26e209040c593ca846708cc3bf8c4f1a051dfe11981ef0efe188c68e82eb26e209040c58c5f02ba30e23bfcd2d046708cc9d18c228eb71304397c9f90b9e2b5a119c4c103de02cc2f181b70942116422d84bf0c3a188c1198139274608d417582e904f209040bd87250a921bf433986610a06005c007805d16b508d69d18c4f182908ce9b88c4f1a0231dc67f8bcf0a0e40540ffd065027d07363ad82b68297170c50c40478982011c0a581cd03ce0c348a541cd8296011c13b84a3094232a49b9820f195e0c146958c98838b150c0a841b985ba275a0a5c04704ee) (ReplayFast.packedGroup 6 0x17b47db53b9a7660bbc1a2859d27461b8418e811d1df64ede0cd85ba8897112c25853b3a7464ec637086930e414eae14191cf146d4ea60f98222a74f148c292843aa74b13bc27d85b6a7470bbc2f1939f868a4e7638f812924ee4e6e0318d6ea72b09d4762538b87c64c4a3a7c0b5024d0d161a2826d08f61d3c9c2c0d715430b748b543458e9e2a841a2538384ae1a6a940d0b50fe12a8623980d72006201489c827501e923360bc82aa868b2e343a78aa1020e11ec06b80e725024df45378a63119a1b6425c8649043210bc15487e313a20aec05a8344a6fb041c0fe854d05c20aa4364867d2446289a940c74f01ce035c33e86cb25024dbe33e827524e14a069118a1a95434dbc23d80d701ce25fc5568aa10cfa1c5425c937b13c6027c91181250d921dac37c903125014dee16b82df13c51d3e8fe874ea54f42049535377908602d439e53718a4619e28fed1fd25cf1db4973536d84da19fc3e88795110208dc32481f3044d4da68fe876ca3f347e48fd51df86063b42688c4c1068e14123a7c74f171a34449b491df26aa25fc55687150cfa278c91186c925ea25da8efca6f14a20fe48ef897f146d477e38a8107119a1b6463b811b0c921bec531808b0b2e477a688c74f171a4db49b8935504ea25fc13b8aad0e2a48e455087e50c9208ac6888c0111054dce3a980c0a6e329bc33e896d146e1c5436c86fb0b6625929b4d36926dd1f9623d87e4a6db1d3c9b6936f905a19f4365922313c54db63a79369a6aa19f49b3c6cb244627421d6c7cd075945b63ca916ca6cb0b4c861535fa55e21848cf535d83ce0c5a9adc5ab0a0503ae08180eaa6af0b7c4a2535584ee4d4e170934d04ee0b849a449b7896a11cc264864d100a1f444db534d820e07f49e482a4a693041c0fe82a50446046c03d803b01291d3e1fe84b50e9d233638a91249197232c4668020a64b0f1420a4b8d971a2b849928ae926922924801880121b612d433e882b240a2a0415d9196a6932e345709003100a44e440080b508e609b494a80f51502035c9a0c12b22c94c965c68ae12006200486d919f05be27d2991c52525d54c161fc832d1fb94b660268060a55f431c81884bd08da193421592d919f940ce1fa832d2066131a5c6d2af171a19f4365922314454bbe1ec83dd068e105a96ed0db233d414682891148f7f09dc17081fd062e09543df8222a5b30e5c37652afa55e2e32964c26d01e94abe25e9200a0a311fc8284b8d971a2d34801880121b62d3433e920505be28aa953d093087549e693c8704a4c30ff498951f3826a088a5c6d1f324c21b64083847b0cfa4a9c535826d25e20b7411b916b03e6035c15682a922ca046c1858b8ca54f19f480192931002436c90282df13a547ce2a691f3096a400c40090db0cfa20ac90282df13c910d623f8434a52f027c0915261a4c22aa48448a6aa4c312d44159293147148d6073867520a1481688f8704a3e725fc55451f181ea44ee89d90d0a38b3eb494b4e51a552394419c4ca782020abc65351a5a65e0892896c2af22592e860ed867d0b8a0b2c5d047ab8f560bf28cec007001202b28c8c483081243227e0cec709aa3f02820c09f05924104092518f9d6e13547d1516f8fea20a28b1c3870142047c93383bc906320c434f5111a2223e32821d0431d2d3efe7df8eb4a17302d486d90b8a2b70b348cf8863107b44e441e5063859a418c24d90cea2973e4475384d51f0128d6324864d198628d2889c10105824602888cea309aa3df2827d04f1d9943ee24692ae90bb19f416682ff23021ea424d885ca1730b3484fd23d20f7126c09050659ed213547b1504f9fa213547e350439eb213547af503d818a1d3405a90db0246126c91e501388fa31427f3c3a71ee93f9623d91f29f7f3e7426a8fa084af095c3764fad81263946071811c9bf7041404881189aff0c9c20f84649a57041403d81189a4b3eb47dd83a71bf5348e27684f50ad9347609d813704b534467df8e5108523eb2683c38106f6341628f90b29a070124680c03100c133fe081813b041a140481a4bcb97962f242324cfd883612e43e54cfb8c9e192c0fd878f09d11c26384916325ed33b611582230c820832672d2a324c2047266ec10719b3039c08b4cd58906102426c4cd1897a0cb48ce4cc7889a1362661c47d1983039c88a4cbd8972374a65ac67d22dd1a8623d86a08f4711ec3d14cb388d642e2654c46b2349329e164911285330b7c14c4ca385be4d32650c169269126063428980993311ec96e459b84fa166a1c6c47b24690c8e191838c886714a42194c978d96435a649c5392649323e13b909e837b00a40de4c8b88d212cc8e24c8788fa10da63fc6cf058648f263bc6d922c11e7636582cd21e90a4e149879d21224b12638c3db07b20d3c9824c6b906617fa633c56f082e3b92282c41d0a09318e25883d181060f4262fc22b0446190433c4c59864a31460738436989f0e1c9a04c4b855e4bba622d11105e20bcc74b4c418e2230f633486fe987311d42378928986f022c08e4c3588fa443a619c0e70cea4a8a618c4c1182930be7f28f7b0bd23f9a616c5d907b930ae37c8c29895e045a612c4af0df530762e185cf11712fe66bf8bf92086361214ec29d0961060e0c181a0982b0ca420f8c0b820e1b64258491185ae4a9a47fc3df17ee24441f183f511fd)) (q (ReplayFast.packedGroup 6 0xc444254c7780560bbc1a28c6700f22ab463b8311060647ac5134fb18056319c03c86491f620c4463586f9095e3ef60738fbb887642049d392b49f7310ec840811d274e49fa7d9c67d247a15449744c6785de0d142f180790c92319c63b830f07fe3bb47d9841698cf0bbc1a283ff0bc61a4c2a881e318ce3a8474f83751ab13ede15382aa9f67039c8404fb180f231de324884b81ce414203cc02b18ee04a466e80788f03053c0a880570a8901e603c82610fc91a8623d869b10961e048fd424f88fa44548588c8680f31a84073812926320c2438f847d10a6316425f841d222a321c08e81170a52093c97f927f095a12bc081810519aa01e433191c49f4f039c08e46a181ce11f4094885326321c7c7d28315022e0aec07d90f110861a827d2c97f156131de0738c769f471b6415682a905420c1437d4f5b8bd23eca77cc08703113b6e09a8139033d31de0158ef922ca4d547ad8edb062231da7add1cf14dd3d5616f82dd13a10ebe1d7848b07653be677c826100563d547ad867518660c4437f4f5b955a11ec33e86cf05ae4b6a7aac02b1df20bbc1a285e30d264e9c6358675247210ec2a8856f24fe3fe4188811c85a30b444404f4f906a096277cc02b1db631aa770c5e31f4a332c7aa84b10bea17a47d193251f4d3b6e33a905098d725fc55645fd86123b1207bc1dd0bf900ae01580f70b3a15448fd876307fe078c6354ecf946a149425886dd0b6d3b0e1b4900e9d2311b48c34e4b9eb63ee42f78fb094cb027c0ee80c4946b14942c385b68dc716242db41d189ea16da07bc0d701ce1b8c1308e4b08f60744326827714ca0b7451a80f683a31b8c0738e4b04c2035c13b81d09cd316240c44e4b85de4e7a371c0e705de0d1409486e31d7211ec72580d71cd23a44761864d0fee2a845324e919cd2039c177834502521b8c75c8e4b01ae1fdc7484e6981ce0bbc1a281290dc63ae47348e4b04ea3b0a75cc71f196b079c18e46e381ae0bbc1a28e4b01ce1b8c23d8129196a3ae432687f714ca3a445504eb981ae039c37182ef068a04a47258cb51d721fde170915303fa1fda371ce4b05de0d14094871f2596137418e861f0c4a1b8c76786971f9a1b9c7fa4ecf81662f047214ec385de0d140948ec29c97192406b8e4a9d730744748c26d26de29920e8c67d24e207445324e4b84ea011a714c44f08a2096265ac6cb12f204047484a35a5ba1d72371c0b3178238a20f5c0a10779011e33e918c805700ac37180470252045c0f584bd0b3a03ec65a8277025245944169141146932d61308e4a9813012402e42938cfa1b2c9c141eb825204742ce822b0dc24e8c65a82751d7d011e015812922ca011c0f58261022e03ec13b93a31cd230220f5c6e3005604a402393a3023a0a4c115819703d53a4616b8eb885273a44094811701f645949d1831505761b2c11381f304ea3b0c32686e705262a8a75cd35f13653a4637093a3025204741158cb522ca3be4734c64d105a2a8a65ac19d0b751b8e0158129008e4e8c25e8649022e03ec371826104ee32d42ce8e4b8cfa1b2c23d938289f713b427d8678996b0984604c47b0d9619f434d8845255e434c53246e38056011c3714b798a56065c5bc46e382521a4c370811701f604743eb93a309c609d436584bd1d7e47ec75c8c090eba0e5c3d3402b808e0bbc1a2802b196a392c188830d0dc6078c7c84e4b996a0bbc1a2859d008e4e8c25e86e12766392c1158e69033216ea725c3170456392c734c2751f75392e37086930b76064c29385b7267e13d43a18fb71f7a193434b905b14363e240d88f4e996b00ac17783450b3a011c23d93a30dc21a4c32484e31c960984188830d242e3e347fa85ed1969392e34980470dc24e8c271864900560bbc1a2859d097a4ecc7dd8e4b060e3f6c7349355278139a634986e109c619249dd4e4b9f7a0c5a015c2ef068a167402393a327724da43718eff0dc64da477c811d060a0c3c37193690dc216ec5dc8195033a00aa371c64d04ee15443d18a6280573b3c76d8e691c963b847538e910056146499086e2a6d31b8434984e327623bea91bc0311f3306345ca47d78a5200f485944e3a74a4dc2023c047025211f498c8d51222a321c8b283df065614a47cc830f023a045c04592ff24fe04141b58369012a192436587d70b2e09dc9e281a109c62fe27ccc47d222a321c29481290dc231648b284bf083a4e8c127811d022e4bfc93f80fb095a12bc081810519aa02543318f99238b0c540cb818d0bba088c2ca813b0b7a08327ccc2bb26d204823ebc4bd07661f5c376424f8a5216ec9d285b709fe047408b91c5276e067493f8103062a088c1a5820d049b093c1268464808f4e8c17783450b3a4ecc91b80471f32459418681e31f193e6617783450b3a4ecc9d19237008e3f443498efb06063f6c13b8f99210215442b78ff49f33192410993ab1f31011e37093a70b6e16142c4858709ea4cfc2dd841d0d26011c3a184b1278a4efc186810f033d4efe08e93b7277d4f1610e92a6a77f3bf475485ed1de948de9d982ef068a16749d184bd20a2192433b93b9246e3eec9dd87bf277e0c1c7ed93c184da0b7c4e853bf9f763e3413693bd83ba27429ddc59d097a3ef49bd8fda9f7b0aec7de5237883a1b842dd85b7008e161c2c284b1020e4dec7ded2dd10a248da7dbcf5f1f7a) (q (ReplayFast.packedGroup 6 0x135c1ef840906b62b3c11c8ad686b70ffc7ed42e58526178c023848319ca041c23d86932472330c80980e70e461924195811b09ae022c1ef84090cfa1a6c42287cd075e16747ed8ad6852709d40238ce508f60a4c17291b906b61d84524435ba32e0aec695875d23f50b96172867d0d4219348b691fa85cb2b6c8dc82e48527330c32487e4847312e42ce864d250a1a6c9c180d7108a046c3e6808b21f5011e6728107232a011c13a829307fe11ec11c80d70f260d6c987875d22720eca1adc4b90a9e374c6549031088a21148ac423987fe041c140847b0236022c3c9835b11c6238433e8cd1147e0b7497387a325e245ac69587d1019a08e43e788810d3e14d42148cfb0b320eba668d19705763dc44f547c9813e07743a680c4852709d423d879309720d6c560859d0c9a0a4a2d3c6d9020e07f45f3404784ea011a172d1c515bd011e6728107232a11ec3e4804701ae046c0458cd105ca2af4389867d224a192434d88430fa20ece69592e70576465c51f42e5897211ec19685a70c92409c2cb83f907660b9407c45a788f610ac2d387ec99a311ec8c58ada808f1f246728107232a011c25c90a3157a334485250a3897211ec8518dd2808f2b6c0238cd18e264a723e4cce5020e46543e48ac10fd319f48fa47c9a38a1f2433e86cb244627aa3e4c64d097a11ec1968cd1085611143f487c907f20d5a8e2c67d0d96488c4f8519581ce46523c9c7931571462e389867d224a03e4324918a8f27153c3c95195823645ce23e92ff049d45b63ae8d2b05be27e289ec1ed222133968738ce4a1a709cc84fc1e510b93f76421915899cb09d46724fdb8142170c97b87e10fbe1dcc432811f093649227dbc409068e120c915919099cb25fc7ed847b24aa29f46728a8107fe19f47db8a7b0b86028497b87e10fbe1dcc432811f09361c0a7dbc67d06b629dc24183ff09720d1c2048fb70eda218c3e98fdd0d42192437e8597213e12641d5832b1f7a0de284fc11f013e276282dc5250a360de27eec6c9095649242df92b09f6f11ec8f7435b87fe0d6a672ca7d23721c4c53b8a6307f20cb47db840d1fb90d6e196835a8f8b1f143e68ce49fb7439c7ed503d8f5a0bfa327c27308f619f4166864e8fb3024441a42e585ca1f627edcfdb12fe2a12807d06101893f6e365867d12fe3f6a7fcc38701420f9c8b1811f08823f963e5876a9fb7488c4ec4fb794ee29ec050834324dd3ea61c38cfc9f4b07540f08a228cef039c33b4fa384e637da62fc22b0a46317a377c64d0ddd177e87385de9dc3499c97b45df84ea3b842ef802b13e61b64083847b0cfa0b7c69588430eba1a6c07a864901ae409c08d8f1185421d6e156875b05553b86015897f14fd3876256811a8bbf00ac57285df148e387453f89f31dc22b64326937711013b860958cdc8cef19dc88a4e1d859e19fc015929505a21db48b68ee08bbf00ac572847b1c3a07f433e8ee10d36210c86d85df233d3b86324864d15b2039c95382289c3b00ac572802b105a29fa6fbc1d9208134ae05a90db213d177e16f89f2820b177c77c81050961338e257811a99c315140ab41d189d60742616c4f9064e13f41948c2c99970fe42aa8cb296f7065c5bd4b3d87ba183c1eb475180ee01e215ac18f0b7501e602480ac805700ac03c875105691f1e2b785511de91d463e387508fb709d47ed4751825233243a881d302524e745a391fb0ec61f243a987db1622120c66a84d9167a0f7c84b475182521d44664c8530e2e120c9cd47518ea24e748fd913904ee4b9c5394a63a6520cda3a8c47b02521d3c3a8915322ca0c5418e80d705761c7c8b98a728ea31d3c0948fa50e3e0c723a7c1290e2e0c7215ac2b504c20bbc1a2847b0056298c3a7875094c70bbc53183448e9f041c36c874f06220c0c96a91248ea3289c0f183ff013e03e43a880c68e9f041c8b2930b04223e8a27ac4ed09ea15a215ac275056a1d3c17783450bc6298c08386d91996332418383092616338c67086fb0336498a664c6d9020e0aac7d583131a564c2c0c68cc8999715347aa4a638cfa4dec4bf8a6313c533260838cc919963eda15ac2ef068a3f9433e82b504da27447aa8a63813e171490d42b58e9e298c7f28e1d020e00ac03c82ef068a11ec15a47a3a5e20b7411b42b58cfa3d5415a830b224a1924327c69b108602d486d9194856b19f436c82810bc60bbc18b82ab055233247cd81f31dc21e8c37a82a1265e3ea46fb8f11056a193c01393209fcb1d3c2a68a629c3b298c1778345062a454c8b2930b0576035c0458e1d04da27441ff8f71813e077481e4e1d862a0aec23d916b277a3a5a531ca6305de0d142f1867d12da0ffc70e830b13c6027c0ee85c51c463e0c97c8f8e9c3b0bbc1a283ff0bc64dec4f1809f03ba171470e8f6b25f23dc27edc5511fc93ef62a58fe49f630dd42b74a6385de0d142f1897f13c6027c0ee85c507fe382475292f91d3d1e8e50d8a63227a26023a7c02b05de0d143a78aad26fa15443d18a6e8e9f040451391fb013e0b4c3a7875c98ef07745134c67a64e0892379c077015901e603c864919861bca425c4ed09de1b7a379c0790c92212c6339027109600ac177834500f2192423d80e726aa420453786f31619319e425810700f219247de484b98ce01e43248c77061a212a63bcc6700f219247d88c770dfe) (ReplayFast.packedGroup 6 0x4f9623984cca7c7470c86d83bea7c3193432753b1890a135a955c3d507b20d3c05652579cae396c0b58e62a3ab47540b381651d79475675081691d2d457636c86faa0db12d4955489985964572220c40511310ee622083b90f950efe1e083bf088a495a41ec83d10090fae1f8928d10024ec41f5443d887a04924a6c1292195136e23d894b20da136c8dc871308fa2524965894f065a25348ea87c323861d82836d06d129e4c6438f90e703e141b64ab847b0c9a439c0f8871f09be4b2c26e8949129a0f7c1968ccf068641b29efc2ef0dc2252c4a985bb03da16740f28ea2a7bb07944a685dd27b7170c75253d7a7ae42940f853d7912611cc4bf894519ba253c89989430a9a255c32693d6a7b30a04176488f911e089a9ebc4b3252243348c18944a7ab4f3c8608954a79f130c9e753d3929e460c8be53d189861c744aa93cf8056252a9aec71526b94f2e16693caa79b4a0c40053cb816a049295ac5c315014a368e180b52519122e0ef80c6887b1dbc95a87df087a0f021f5c4cb09160faa9e4c4b7099507ae992880103d54f1e00a801b015933fe0838cfe87a312b41e852df88d24b7a422c46910894a8634692a0997b11ac65e4ca3859a328a77cc5931df10d5623b8354911711ec445479d896e1e72248c3ed092142de23590b69b4711bc6d14c4b897a312a9e0c55d0d794efe222870aa77b338c37c53bb89021c44333917aa77310fc4b6525d889a4972941c101016a4a0a9d5c0a1013e285a0f5c0a107e24eac266848f091610f4091926703d54ece040906ea763123c26543eb81420fac1df50f1859a43c29d5c3f109964c9440053a5a73e200283dc0b521b641ec3835123859a448a9d1c2610d854e7e05a909aa73b20042654bc58e222f129c1c6cb0de14da616f9368a6fb44cc53a537784c60bfa9b8ca290b86285a9b7c64910294da63659213a686219c0559212a25f1d7489c80b5100a44ba9afc269104d4d5625b84b3169144c616f85c5223e44c4383534da21a42448975349890244528f5c47523d54cce06b808b0bbd4cbe16f9342a64f005c00e8327015a0f5a992c0b517794c8623a9232a1471c6c13e83168b9b447c239867d1a56428a052c0a50b9a1ce298ac5410d21220604f8880a61f10a47ba52e9a6ca229a2b0c56125d135e61968d78a5ef114412f5207896a481c9b252f185be467a974c55b0a054656324919490db107c4364a65880e2992924c2732225223e4478222a3e7153c2fc5187827647ca4b3c4070999224e1a29150908b12cc21547bf83ca259a3b8c4732466211440043458cfa130c17787bf0bc60d14239897f0ee211cc3df84c305de178c1a2867d2526224c2a69186912725fc33e84c305de178c1a2847311261dc63b889dc9127130c17785e3068a19f423987712492130c17783451412224c5075249a4920b8413b80e725bb4d349a45249a52619f423991878ee2272a449c473246620143e8864d11251efe8ff84730f7e19f4949877113a51efe26191ff08e61a4c96e86e1096e48cc39088011006436c818882d249227943df80d7230e039c50e52dda3fe28ac33e84730ee225fc2a689e4945719f42398771145534e62018d38839f077404f82df0b8a073a96dcfc90dce3fb296ac805227203ca8cac32b232947fe8ff9006a51b028494640eb81be03aa95ec4c12676453e2818383229d4ad63b780b50fbe200498a52af81ce177a8b0c67501ce458437f84af1f7545e68bc842ea53b0d34232529ba5c215a2943c107171542e673581591d0510ce02084329fbb19f485c8fdca3134624754513b80ca03d4247913a90430adc19f8820a16310dc8589114a50b188475452738cea1a6a17ac2f105ea3a62937cc451d8d498e09d81390549440699490b29f730b248804c3381ce19d47dc8c32a3ab0d0c1f08356a3971494291910e82930b648e5814923a90fae3f08773023d0d061f5834301560d02924c67d05be4812915c2cf2239487e43187d10d3142a68cf90a91d21171e256811886830b4c2e38340a3eb407c08f51ef8cc6496288ec4b7223947ae25b91f0a39f25fc53c51c5809200828d3c46d243d465625e9272a3170abc4b8518985ee3b4241cc7f9107145b601d8b94a2d7028450c500fa01e048a8acc2af1da144860ec80c6a1fb05e415649118202244287dc5192091429623982cd0cfa42e488f90a3900244848c4507d88e648ca748c4bb1d21416e2a8855515e5403620193329fb702d4886912120193ef6239907c84e309c498e4f7183be0bfa0dcc2dd0371333e1968cce8fdb469c3f64ccf88da12e42154bc9999e324405e8bc8877b02841c383bc972b06445ca4dd38a4a0cda67dc4bd21f9177e083811a805700ac02385de99cb19f49434cd18e26103492947c581ae19243e24ca98906102426b43bd824a499c1de48e3855623862c98394910307640624845a1b61f96166919e8f2712f408086cd1ff10ef61f383bc8ec30fe41c392bc8d43041c8ca423d847a119234dc47d22291666241834708120dea1d7c3f901910d6e38992f485cb20f49734047a1ce011a149c0d7253508e63a680c6808f09d4149804719ca041c23d82e50cfa08e41ff835b075e178c4f785dd0166171404f85359c820ece71d84d51c2d0ebe241834708121a84324902720b63ef47db42398cfa178c24186930e46)))) (q (q (ReplayFast.packedGroup 6 0x1fde13b87f6a8b343044cb84c30056263aa2bc3b50a9d124624887c1092a4b32a2ac47901e5514e23c927ca4f70d0c509444181420fb41a1927b27f9049e04f8441024d49d623c9274888f106c223545186ea105aa25c4bb2895513e73d81691ca53f7e34486870c663f7c318544d9b1e36040ac8d76986f035c61b4441a0c211026bfc017003e03bc6bf544b88d610baa24ce5302ce39ea781c1671e0501960808064a88f010419c544588ea21aa3cbd35f0f2e426aa21c40b2561510628e8679287f13dc2b6484987fa212285bc4b9216d50f6050928d047147d608091f497cf041c5f385dea8774aac059543987ae1782a1bc51f24fd50d6232824919c135e67048ea51af23a7a41fc02d107d50ce025805c96b703345ad5431897e1ca2a17c03d0676420485953df806e4afa9eac45f0d794f4e1a8805e89cb10a401680cd09c94dde0ef9376a7a316cc8ae4fc19f823f0a9e7c2cd20f50efe3b988690ede1f7c05085c3077d3c2e785901722a94ea63b58124a5eb0b3483d91a8a53710fc07c529788fe018a93cc71525e948361669156a3b34e7c3a68872a377173c8ec517b8d9e1c1a17ec1d905f9310e6488c8d0462310a895cc950dce32aa44cc67d113143ae36a9258a19b1934866507988fa102466a831109ad41060e98314a07b1c5c26e4fb98b9e1c2a795c351065a0fe46f492a91dbd3c2e04f8a7385be048a524d2e10ad5031606284ca94730b2494b458d84e621721cac58d0729274e51c8a4903be09bc4e94a71a27240f24e9ca39149241044e94a6b84de407a52cd16505d928e651c812914d629647859002947328e453590c114e200ac52c4a3988ea28e453992331e1720049cf89d29473130c1778a59096a2e349488a71174e28e270fc487241935e61e585dc9967148494d4bc1827604dc12a4a13859a0ef24a9c5c522563ee24a8c8930055252e28d85b6887310e418a40e98cea1c5c9398c350dfe1be407485250dae0cec8b385b892932e8426d47c5959200ac5734741a0f2023a38ecf0b1e551b0681b83c50729153e2e285cf1355136e4a882710a9e136c4aa454f84e2153c26a87190e3a254c0f881ed03ca0b348dd8f6b0e82250c0f881e504f209bc7ac454fa79e25549ea854f12861b044ab81f104ca48a4875894e8d83153c4a193cf12aa470484489448a9f4f3c4aa868b27624f542429229221609e44a789570d821b1425d86490a96153c4a490b71295153e4ab91670812254c0f685bb01662f044a5931f0b3a387a26dc129008e252a138c27109b640ac4aa44db89b609c64a589531426255423d83ff22f6255c1389319248e253c4a484b90a9e0cb465990b70f8a35e2138c71704e145ee509895512a64f449e94a13a7aa07c484593df12ad10c62b585690d1610c22fec30722f617f45128a1313c60b844e88ba7144e1bdc43191390cde286c918c46f10d52e9e91891649427254493c89d10d9e17f45128309060e1a2c18082bb03ce288c8618d6f0ee6018ca068869090e01e438386c50b7e170c1ba8ba7142549e62fe8a2522f650bc93c86cf0d0a45ec1838301057609a438288630f2a047411b8b79275149e636786850bfa28948bd86490576035c3378a1b097611bc93c542f8cd2289a80fc46f203e430a2fec5fd04da2744170897f13c545ee18383090bfa09d4512826913a245ec243939aa85b4b0419745fd86020c1c2fe48cd8042042446650b787f20cb485b542b8ba64ac2a14c033181106d60da85d0a84f170c1f986cb179e20bc4c4d1c321b626242228702a84b05e40104bd785c209f44c3868b03fa323c8bd86c50cda041c29f8bd6a4631c4436c915d224a08649f544df8e3e137a87cc6cb21f130f62d9870d187920e623992308cab20e432a54238e1e4702895d07b0f51436634590d882a701640a9455f84f2157a891c7a9224644ac86d9193887e464aa10c70d2381507e24293a78e1e442a937c6f90d7e1b0429d91e6a19f19f413990cea36312148d851e9859a41ec8f4506d8cda146c35f4c4587c64c4c83688008e970c7c3a542f5a4de311417a8eb48eef0dd403144e182e205cc000800309c2139c3bb9048a22b4e9c21d911508fe49fa5c1c41f084212942538b82a17b145485e538d8af64e32a0ec369066d506e846880ea17b10a441f90bd0cb1506611d81509d13505c763828305223a22a0bc28305123a2aa0ac57b02ed504e1bb920aa0e741cc824540186e250028cdc0112335504605d8de4a81f3aa470c80b91bd95036008800900b9502e2f38c5ca81318f43218228a80f09240d9540586ee018a0fcc63903f1500e13280f4a803147c2b653ff8906135a9fec47901f14fee38f92caa5fb012497e53f9884a0cb47288d62a7ef038c049811aa4b7496c65e47a38d0a1e8a9fac487090a105a9f9c38f07b94c7e0ef81e313e9495e2f685f31ff51d0e0e88742818b4c7c06251d5a3aa495a9f8d3f11f1217ac7c153f18bde17b47f453dd810206227eec3f9004509c60f88271129e4f44852895084e309c40f8827327ba3f744a453dd83e2178c66a93dc84e307c433e8951096609c29e8c5e30d264c649f893d10e454fc66a893190bc61c5c0f893f1129210249eec1ed27b94fc698c871703e24fbe1398fdca7a74f4c4168944a7db25449eb8954a7d7041c5f3930aa7d34f949f3d0dd18fd) (ReplayFast.packedGroup 6 0xfc460e8e3a927b121c1bf443d8156173c16f843c921b02ac53948dd900643421f5c45b18290ee61dc83eb025222bc27e801d09f2005c45e80b10bc2028c97943eb877212fc1a088dd182a14042788ff90cf2250445784fd003a13e400b88f9117a02c42f080a30b9e07647168e411c7e388439186e70c3a38f21f4c5cf05b638ca1dcc8af126e0fac2e788bc86830ee46728c4f127a43ac1f488af22c624dc0948717248e24341a088bca2c70ee46728c4f127a22bc1f782d7077d313e67283b9115e313c49b8475258a02d4400938b123543ae67290ea988b106c2348c44989f0fa467283b9115e1c7c8b38c4f1219381e32689289c0b381470381c11c2d43562d9862a9d5b02bc0508e1887d30fa486a8ead115d40ce0f282fe87d30ee486a9163126e22bc1f49033125a402c40090db0d9e0b0c9a188bca2c743541dc83e921d646e4457898f127943ae1dc90eb115d44f601589148877039c192867508753ab663f8867212224421f4d0d51d5a0fa2875c91b0f262502756c3b9115e313c1398440989f0d0c48d83e11d590fa61f483b9121a130c01588fc87d343541dc88af07d22434482847318fe219c886938b11f90fa687583e9115e43541dc8471271620048e18c4f227a028c45e513d88e24f9c9c543e9915e43ac1f490d507724fa448d512d81ce10ea875c915077200ac49b50d5877223e4672cce5115d433623d827523e940ce23f8c58868304041a04ff988fa3162756c10122c50ee645783b907e230e623a93cd099923b62349032877322bc7fc83b911da1b3c875891487733fe461c83b891ab3b1ca0b8eac87733fe446a88f3115e003c00e8017015e028448883b90ee6232443490cd078224cc913805f1a990f0605086cf078130e625d92291251111e90988b687731a1416b81010d9e4b143b5877310d21c2c1dc92291872111c49450cd85ae1c6c94888ff12650f061f983c09ff3235445790cd21aa4304192933d11de12e408086cf1ff143ae08084b91ff1435686088fb02020e1c86a876b25d14356366832519fa404c47750cd91aa430447443c18ee621a43b787df0b860b5c9df83c0a057103c5fb48d5a056235284fc67b12d940ae137912c91ab22bc16090c50ee621a446a88ff8d9e170c38348d5a18a02d4400922911aa30e4815900b099a23fc495502b927224cc61e889091ab22bc24284bf245243143b9886905821b3c383902b0b8635fc46a8a6b858229aa46ac92f12561c3446a48ed864a23b2815c67b05861c12476c939267a24a246ad10b125d21b625f810710d922be46a88ed205637dc457502b91aa09bc476492790be24964339091213524862f49382923f1b9c1d548d591aa247c49389251242406625f8c14923f247c4908925a0320d14492492388e6433248fc6e111aa406449283250a0213c4094916501ae468433e8c35123e49c4854917d04c20aec491871f0631235646a901912fe249280cd229123e430449084b321a220049cf88ae8943129c25084649af316c49ad49c38ffa1e1a4bec68b0e5125860c5877e92bf02e4699495d9aae356c1448d5e822b4aa4a23811490eb0aec41c4871a46610fc8cc4145a3ae0512097c12f0a6e20623dfc5c31311099e89c945481d325f409480e912ae099c3df89c303e11efe261887510e2274c4af91b112d1099e0f885e312ba099c3df858c84cf07c4133909e92bb07944e1896924120b344c78961081225745d0c26f14e30bfc8da93fc9387130c1328df709b5270623c826514e203e24afc02b12bd25f64ab80e912fa07b44dfc351273525f684581ed0e2e1c4c0f8897d13a64fbc4b4497d8d8e09944be46618cc243aa4dec32d1ef103a626184db01d23e8c4ab80e90986136c0ec941f05de130c26d909b0ede1dcc3c48869137a26fc0e782d522aa05b44bd86c9133926f68dc899713460fe411c40e992ae130c26d81f10e2e03a413b8005063a13740e983df0473027c9cf8238935f13547b5499584e62e824abc99512ae26f24d2c0d717b126564ca8801200626924d6d24127f126ae9e790d492af26944ab89c31333130c015497d8eba4ff24abd0c103e2255c4e0871922ce48444d28999081a49ec4d74957a18207c44ab809f059204943b787730f1221a416a9155039e25f4364816d133b041c3ad499b858e1b1c13291a8932b4e7c4ab498f87e62672429c66f0d35153e24290ca877f0efc5de41ed90a607c40f6854f132e16342618853129307c40ec84da8a9f07b42a7902b1329153e0f6898f03da153c4cc859d0bc616ec42981f107fe079489e454f83da214c0f884c3211625244cb41ed8a9e120c42984c3248e335426c899b211607c40f68949135907b60f881e50bc6136c9b181ed28ae3a924cec0a1059a0efc092499b8bc616ec24184d907be335492381f103ca266c4d581f103ca13644d785e326c607b49ed499b89b20f7c4cd89a503e207942f187230d96170c8f4918b020e045c91480d7133a11bc25d82cd0e0e21844329031106610bc37385fa9357167489e494984e625222a7c85324ee153a4d0c4452031153e24184d907be335426189ab03e2136c0f6854f014607646bc4853a8b2120c429945d134a430493b8cd509b2268c4d0899b07be028492f83bf10ca1f7c947545d8906214c26190c124ee00ac66a89c3137e26b4a2dc1e3284d)) (q (ReplayFast.packedGroup 6 0x119c1ea84ab072207f43ad825b054e0634130811b01ae1fb45828add12a22b12582d04b14e22c123f6cc151996412c3f68df714051fb63f68cbc9997332c92d8abe999742a46658ac0982b305456590a9159930568258a7115e9254e183812a917b2b041968ade916f457417448ad87f22af2455c4ab0eb5229e18381ee914b004400d801d00ee420a44fc29d26c120ae34582ea853b0a7c14e4699813e45aa2d7c2cd12a508e60ec823888e311c445e8699116e02bc46d88c5115a12d420588ab09820ca427e8501064e007427c84f1002e02b41ee91090b7e200486d882b2496229460a85ae88e31a6445b80af11b6231445684b5081622ac23883df06520c9c00e80172626200466788a7015a1b1c94883dd113e229430982e12145333e34c88b711b602bc462840b115611c41ef88ad262620040578329064e007400b93cf015a4ce2627c4b708e64b8c9254c31a1ba492a34cc8db0d32230605788b1881a484234cc0af11b61034192869919a21c4c8dc88ad11624c144554699815e236c45e867d064e0ca420683d50b7e13c4460924b10c2218c81887d1189e22c4326846d0d3222b42a58c311f6e22aa627c0af11b622f41938329081a0f542df88c12496218c89c832524a6321c38f80d717b2229a618c64d199d236e46d8c2d803a005c0564c1f986202ba45cc8b911ee077445348b983ca076445c422f845e412260ec61325f12fde1669122977b00b485e4ba5804a03725c3d3d709b529ce23c8d38931f11ec964494d810201e247ec1291d71139628a84e4858b11e41624849896a2122476d2392469238625a88ec91bf0e3ca15483f8a2a20fa462c3291189236e61680ae87a312941e848d9833a2e1a2e4c08711c102962e480a48b7b2f042de41058b1e04121aac40106a9234e2369178919711d489d48c5a64e02ba461c47501e922be07393c4910b3aa4762815f1d0521f636d92a090db0fe420285a2835f06bc03880ca8bc3207440f908d20e2032c000904888bb35642f0845d1ca517860af944c8baf393c7c8445d82ca39ca21ec43d08ba40940b58d8488bb360421ec43d204605846d7443d82be40821f5cee7074e3b7a1f4d32d07d217a42f68eee87d33a8c2f28ea0868b3bf477685e71df505ce0d8857d051205ca1a0c2cb21f1072e16f9212816f381c49c40af815e02dc1a281cb227a02da0e5c0b7098600ac05b86930682140427c81cb09e23fe433c81290fee1a4425f8d7f0906119c8b280d7115e23f4162c3ed24f902be05b80af058a00ac47442c5815e02dc89e834110da1b2405b81cb1ff222bc1628fa311810b1616693e1242622c2057c0b70d26072c26188af003a005c44980af01421c9470c41cb868202dc457801d002e0b141f583e9087a23cc60a8893015e072a21ec715087a22144a88c23182910f638a93d087df1b641ad43eb85de0fac1a042c589fa13e42eb82c5068222bc60a8c1d183d0fa680c8340858b0fa41a086d9058a21b449942c589fa13e42eb82c5068202dc45785c314e61a4ca188c1487d3224c05b42c5816e0d141f484fd09f2175c162812912650b161a082c5115d0fa627e84f90682175c05b88af003a005c38b8c15068a24cc0578ba486830d0422e83e9115e178438b871511b2236c1f7843c8bc30d0445788df26d2229222ec341119e02dc457845d11b207ac16488a488bb130c22e43e986820fa405b845d8056234a1f4c0b711260fa2223c48312990fa6457801d002e3ab21dccc87043e30d21d9d10f044210da162c5c314e502de05b8447077222bc27e801d09f2005c16283e90e3223dc2eb85c3015e02841f983b287d30b1422383b9090a135c1ef845d115e02dc0508017003a02bc22383b9064a0fa481588e517c238e222ec0b70772111c4578325003a005c64380d7015e02841f4902b28a623921f4c8af09fa13e447b85d70b863902162c3b92182111a05bc3b9088e12fc05b8341115e0b141f4845d0bc2305449f45e1a056406448e927b121d117624293a711bd0fa636582cd115e028490981250ee621a48cc8445077a22b2162c98f115d02de1dc8447115e003c00f801d002e02dc162898f11950efe1f983be858b2314815927b118502de1628447097e0d0445780b7114a30544608c9710ce42445de40b7915e02ac177801709f2007405b88af09fa178417583e8888f2fdc43e844711e60d0446c845d0d9622bc62782bb05c222dc46480ab0d0a48543854c4f90fa2fdc45784fd003a13e400b80af014222dc2f082df1c652fde43e88af0b9e22da22ec87d088e23cc1dc887d12721c441a091c111b1111e43e834111b222bc27e801d09f2005c223893908ba3052223c2cd0d96111a22ec8b7016e178422e4bdfa7c64e72539cd2d182923460b581691ae910f621e88a490fb0ee44578a7310fa0fc427e850109f213c4468843d0b5d234605083f10d9607ac9e49243087a0b3440091c311a21d84453889f244e22aa468c3f1087a22b21ddc4b5070e0eec4c48703100210fc263487d94e6005c00e80af09860d0445788d108221594050887c97a720348e380c290fb1c34192933d10fa1c345ef8c1490fb0fc446b87ef1002203494691c70b7e031c0e990d510f92346192933d07e22fdc0508e3717a6305446988d7065a2342539c4c3082a005c00e80af115e13f427c85d70142) (q (ReplayFast.packedGroup 6 0x28263f48b1d15de42b4562854d164611d49198801273e2822577ca550fd244cc58e47e9a15a2b143f48b2315de1b2c33e922314111fa68568ac50fd22bbe8608b208fd342f458f91b90fd22bba85ed0bd15de10148ec8a08a17b42b45628717088d42e68568ac483b717140ed91e8a15b428c50446558d96433c25b8475215a48cc8af880110061a0434190db218e1c1c9c1850f0aea1952851c26f1bed424686b826523d941ce0ae8d808767424c1d948ff85ae23fa0a5c5c5029541ae23a91f0a09718f4348502f89de50fa815c44d089e1522812c32706520f540575023889a4f52235c4b908d5197e36a865f0df14086255933b23cd406685c8ea8a00f11cc2634f95a5c215b27b7c1070555048e16981229d733ae4a278e729d733ae475e815b1cc53ae60ae81631cb53ab620390ed200d3aae49289809d13101c2ff4e878a8a4f0a67fc22319da045c0098cfe9c73171471c4e3f820238fa727d39f0b8a20bc2fd4e41820e1b6408c8c6f831a0aaa46ac8d51d1231bc1428e869c7f1b3c7854e3d82da073a091c09f0202048c87b93e49c7346dc5e74e33a616066c8ae4d7f814646ea696c4d909ba12143914c99896e312c1fd92ac991320048014bd397a61fba642c7a90f6221c686d910d10e1263e89c936d01ae263a640c5e70bde3a8a63ec04907964e2262ec5e518b931ee2888029065d196e6ac80bd1a79191e30686130701159e2be81c102e91206584832d16810db632d8646867b147c1b684650ace120419e4207840e191a63cc5210ad10fae1f58de898e711bc64c42f385e615ba637ce891d550a467e18f9505223d2a636c1012455309e81786ec8107309c0418d1298d3144c83985a298bf08ac37a8c5e98c7147ca0e4bf386d648b25c2cbf31a4e10a4686457186ea15c25aecb5d02ce2e1261fc6e71a3d309e1cf8d2c982b092c8354bff89aa1caa5f1c51720912efe05f8ce8851b2d6c1468170975f1e0c3c68b5a97331b9c5bb4b6583624e02272c03500b904f609e8c15173104f65f184e50279107e20e908e827b31bc5cc8b65027a309c01d841f18d201740268bae89cb04f4613820f043a31b46448c73173204f461388d919021b9c20e84e5211e31e25ccc13d184e2d9401a8b99083e31a460480b9177d2ebe0af8c3e9107022c63a441f96ca107c09e8c27110604d44a98c74910750a420fc88318de04f46138bff027a309c5d782211912220c01a81350952129c252841f083a108c0cb8199011231cc37e8c8100421b9c026908f187e32045cc8c6f027a309c22a845718f20e9c10a825b18da08c452e4baf827a309c2548baf110631bc09e8c2717ff1dfc4ef84eb18fa058c9e18c3e910704f4613821d1912086c5f18bff0efe220c293820f18f232046398c6d0dce13925ffc13d184e086c2548baf832e046a453c61b0b6d04f65ff813d18fa229c5d7815d187d2ebe5b28d7f18de018c186813d08a611240be803706f249b40f748a7827a31f40b38c6883d300dc5d7413d83d204f45f141e996ca107499b8c790a3200bc031835106ea412463d877b0f7a0cbc1cf8c62827b2d9409e877718f504f60f4813d114e31a40cf8c85017a2efa642c75116c9229e0f48b65083a4cdc63c802f0a3241243be873f0ef61ef406b84a9114e1d4408d48a787be31e42528453177e0f5c05d8b99033632041ce832f28160d44642860d114d38b629c8e2c85e7147c1bd41e99c6607a41794e3784824ed2719c2f31afe31bc1868bfe98eb12a408d42f398d20bcc0b38c7c85e70bcc0ac8c3e85e731cc6bf8c6f16ca06cc1208c7505e609dc0f84e2d8842107c28d8f6e9c4300c402682b29c0f178c0f74d7f9afe05a463e4d7f82b630fc29f93c316c935d631286c49a13189c1ea4ccf8c1a07ba631cb99182b044c5ff49538062107c21180772389229e209905d18f5112e224844a8dd3050c112416f894a1ba2041c3a71a11006e18382eb010630b418380b318c6254c26a84d31aea229c30e86110e2605bc255829f26764aac00d80770706333c0f4416f8106041c453861103fa30b48ce80b309820c1c0e982bb012e30545c5875b07aa02047cc816f0316129441a85df08ca035c33d8245044a19246bf8e0715d64c244fb4e07824a02d43d48d8584de0bfa6bfc275231935d604183070e3207ba69cc4eb09da1762696c3a11a19339603b906e99a3100c2038af2999f050c0d34ccb883a12c2041c0b301060c1c0f7840d0255318e18382e888d711ac8bb42438486091425048aba7962002041c30703a60aec04b808302564ec426b848311562afc092876d0ede44e43a994550182035c04585df05d122ae18382e905d622ac18382e90256135c241808303a6025c63189f91582426c3b6876f22721d4ca2a93330181318e15d8097242a467a455c1fd11552bc61c880788fdb0ffc2038af081070c1c05982e905d61fb409584d7089a113c22881fd04b641bc041934f07a930562608453079e12c23f6c3070fda04aa45bc081015922ae08386d922ba20dc15647ed860e07bc18384d7089a1124174810704c21fb405984c103a60aec45585bf18c61b2445b4b0587f2372a455c62907aa20dc45548b785fe446c38347ed81660c1c45386190c4a188c30688b702aa152c26081d30576254c9298ca927620ba417584d7020e1124226844f08a2) (ReplayFast.packedGroup 6 0x130c3a08c5d00d23f4c60e8e2e8617237c3de88230a221d04a05806d00d23f4c7a58e2f0316419a0c0cdc11bfe076c78d81811ed202fc7e48375056b059c7e641b78c0a4be20c0cdff03b637046418fd106163c6c28c835119ee33e43a0839f1f92187c1ba83731f9a06047a582b5036e33dc67c804902d205747d08f391016053c1238544836f3f4c28c8dff005238bc0db813e856b4e440ae8f388303063c0c082b48e8300a43a04c839e36146401483512582237a63ec37518fa3f3462e8fd2830349ac0c047418e820cba590d0db25e10c2e036806906163d2a41bc52524fd1b061d083a71f920dac7e241b183621b045908f6918ee20dc0ed4c7785de3b0a41bc447106d2c8659081ee97af37fc05f8fc8930b147ca1b8985023520de65480b30b7638ba189c35108210c2e41b8e2e836306c48f4831306160b847e1831704f60b7c2ed430b86260c2c7e18c7705ce0b642edca0b00562892185c31305760c2c63b826905cd0c4e8f481d31da20c3418383131f42498c16f847117ae09a44e843cb8796176a63bc1db090e3da463b8fc3062e09ec7aa4c7799ee33e415d82e106161e040af8f3897af282c0158bd7144906e650589ff065a286a0d8c1b90362472c360d16703b516ee04f8c8285cf295c0158a6c836306e40d890c126f63f0c176922703b506c6590937b152e040476883130d82430c512876b0ee61b3c3cd88690361076e0318dc0837316ec63b91e903b63754a0f82e703723f0a6ead41f22f1076e2dd8c7723d2433c83181db155e077c6ea41db83ca37540ed89e6a0c719f41399062a19f1f148678acb15064a0c16b896d07fe1f0c3ae83bf087e111456a8ca9157e51541ab80d7065a49cc56e50cf8056473a54bca9700562aaa63bcb2118ed33d616e83be98ef3b449bd83130de3078c0eb8a228d8325444bf8a96810b162477c8085031116ee63b86c11da207bc7b491df23da07940f78f6923de3f448ef91ed0b7637fc67b8cf919ea00ac86786cb097a1bc442880b503920b5c54180b9090a1a2c08f933501f61cb28f8c4bd27053e6e1c38f9aa3df47bc8f691dea3df0ba47e18cf50b3a433a8f6c2cd05ae2a028efc2e91f85433e16b82cd150933d616682d714f131de3608b2182523b42360d1cb18ee165c7688b211ed233d436085bb1bfd1b0605f80b91f9238bc6e0841725f20dd47e985ed1f9916ee2dd8cf719f20244087872d1096146c2588fcd0bda17dc7e986c11f9133d65928aa9169a12f494190ce98ef472c67a8fd123be47bc7688b211ed247b463b810f23e2423c7e281e3164a2aa436592c5097a0e5c7f2c1011fc947c667b8cf90342060c0bfcef902fd47be7688fd116423da463b922923de2a5c4168b2698ef31dc5a651ef8b3a00ac5a54b2183a62c828f6cdff034a3da405c8e2f129a37028efd1df12ad47a60958ed0a12b42545b251df937216744cf51cb85d2472a2c8c5910dbd23fe3678fa910c223fa8e6ca7d150619345424f9b8f961dac966426b85be24342e7826a96434dec189430b96420c2a75ad37506312c86590830523bd0c2e75a8fa106163e6a894c2dd2251472e9bd8fc2a38b17142e189eea3874ad453d4b2196423f0a1f1c38307c5209e4318795104d46a620591a91a211c262e783e701461c228ddc1e70e360c5a7ecc56d0c59172e3c785cb09d13f5626a837a9d87075498f43e187c21dba697cfd91faa135476b43e3a5160aaa1ddc3e3077506d629b81b48d8312943604c71a04a31c262ec50718b9229600488a498f717ac69748df874e31ea24fc03d1d850f4620588de8153127c1e840a581520292795c4251e5546e61a893f8a36b1b649f54873880a21ca697c1c71a5d46ce1f6927492bf34f44af8d58a3631a3c8d451ad8db647ba8d4c45f0d1a49421f0c7df07c1353605c8d4ca17b174c0bd90bca31b1304347929c87c30e1c1f0518b9046168a54ac32706522a521f0c3e1245d45e617382cd1f8542461639090a2ef09bc07c516b8d1609e43615163883a472c396514d87ae02ba874d0e904491ba60bd81790a0600843479398852b19cc37441b1852a06c43834dd5859a37520a2c70d0cd230f40fe920f02890bf616582fca277114423186bca24709bc8d6511b8aca121c42651098c924e8a87ed089155143e61778298a1ef054c12d436d8db21a1c102836ca1d73d0426a8f3ea1d34734111415388ca15140a950dd81da20d408490fc8fd71fac21750d7805e31a21f7c6e107de03a24e0c2c71381435631684d50c55433e4289382a17b0e3c2ca507b8d1a096207bc55101ed393e3b0926712212cce0ee8e4e942341ec59985c5142142e67ef83d4a15b1dbc3a980c2a0f7173c2e18a1c954715445514fdf895612b41544f6189561be23fbc6490fed0c4e1898f69060e3f0a189c30b0625051e0a3896696474a0c40093b912cd195616182af0ca92c861888ec686270c4c7b04b1fa1ba4f2258ec73d21ee259a577c5210a561b0a54ac3dd015d29567ef86be84bb09dc388866923660972504c0d728a91fa63f490b88b3711d486b826521d1097613b87110d16442c2cd866918821afc12e848720da45323f4ca09152a0b5c08087e9163a11d496285cd223a1db45908b2322721c445778a5504f603cc06b8669188208ac37c88d919c52bbe3f4944516392b1616f85c520f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354a0cac237032a0c441708305060629648ae821923690c460ca92d7046d065608382370db2409c892830506220aac0ca930a863739140b08e4886030d241a68412846f08dc18d8129020e046408b8301031a0844152431b846e04a455090c1098621bc170831b0e3e475c4138a2c90df21bc11b812915423374510879714d121be11b8aa104ee21ba8ebc67d239f1f6c6a3486f88de430443784c3005629743cb8a0e954308dc5508277025243042618cdd0fd200ac50f879714cd472e01587e8954309dc23782370252041c08b80d7218209848558aa1104e27527e1c4831a0d361e365867d2445209e0eb809f1ab20c3470447959b3635f40ac8d86846f209c11b82e10606459413e80d704c233748e785db0f2a472c536423784ee08da186d40d00f108de13e8237061a0c444138fc3144a47f44e84fc385be075c7b94237a2ca4c2c13e80d7104e041c1308cdd04220a94154818d0d923f0c11b91cf944e1e5c5374237a39629b411b8a24a39719f401592710fd13ee64248b2c904f09dc130882722662974466c4b5119932269cf8c88919b0ff4800482784c21e6625b921c84af19f4365864d04ae469a16dd35f05b61e6494f4795904e1bda00cc01d0022002400c88cc8e1735640b38d66846f0b74342873d0eda1dcc89c879510d24ff411b8fb90e162c2c0f98b370b7e102c85cc347217146be9cf89d4a35328b45a88a750d0a480a8bcc60f26b24d1c9c75175862a0aec88e51699abe35b43738d68919b498c466514d88ea4b54868510794ba481c4eb50e5a73e27a2867d39f145142f69cf89e6a12f47244b44a558816295284acac5128910e60fe82e104ee261c87f843921d141ee01a80330455295638d91170aca2952447c65124890806100888e97bf028c5ef50678276475a831c6a9241532d638a8cb4a0c317947bf4ead83c63ab25efc3f10b9e2f7a7dcc68505b63ee2113c27f044d06ee0dd80c28403080483d486f94ea21bc5164fd3a88a28ea7e4c64901ae08aa3dfc3e50f7d292e1378a4a9f8b1b7485e414584f205122f0c5130bc11ba609c86e899ff459467f4fc3862a0c6c13e87209f7b42245364fa187e22b0a2a1c5430c6121c6428887110b13d5613a91ae857b0af415f89d09e9710a474e4f398cba496278dc41b09761f2a761c16b02be39ea721d2b910aa1afa6a6c54b0c9242da69dcd4d1a7538be6e68d3b074e376a17ec2fd09b538960ae8d868fbb110488391b28d2b390c05c8f9089230d0c1f6847b014211048d987dd0d2a12426ffc4051bad23fe5668a8515d22b7c47f8ad68fd712ec3f54dd5922241846ea4d1d9a3a4de43604dd587e6425a47fc10111fd36f61ff84051569292e13a8269149536e64b69283087e43921e0c3c1258936462ce91f09a8f00ac5964d41866a46a23f5c4bd0fd111b6236864d09761faa698c0bd017e34c2377c4bb0ddd0bf69cf87a905f9331e66383da9a07340c6a54d3f957e0fe45654d039a82057469f4d0186a215b24adc95b1b7533e6048903502264c02208c247082133de1f383fd15a1277e0ca89de8b930c9c194914c878f0f1c2e449df80f645d202bc52100ae2d7a02cc9df1b21015e29f93ad00b2015a4e1c9c318f50f2e30583ca99e70d4420b43cb8a720f2a027c04b009d3346a1992e0886302ec712405780ae10c23f6c4050fd9256e6dc83531b79162e36a895b0b150ece23e83b28e830e9c3a04c8383ae4c7a63ec521217d3076914908e97af14e4290856c972b4d842c78ef92871277e6dd80bd1a8d1dfe08991728d8320d412d464b8ff607042e8450b888e018a272ccf319ce10a45f54061809a00c4030436586a2104a19dc35106750ad608784b083ff14e4306882483b706348b44055a81600bc02a832e836701b484a808e83230da48494181830206440d9819b1b8200c40ff41b391b2370478d8f69056a00c467b8cf903660d941bb816502b23e8479c9407286611920d9c03102b2076a0d8c61728a106460c081b11b8200c40c881b3032e07fea06809483673f4478d84e509863c6c0d98fc90a264cc47e2802f073a07fc1a8942c83ff4cc47e2839d00623e647a5857b0616340c2f1860d1c5e168c0ff8fd2836706cc272cfcd02ba3ddc79c4411849211920d9c62528a106460c08dc11fa206c42618f69036610447e481911f9a058479c82a7809a13920c8c5f500624cc44ef8fc5032214441ce8f4b0af6168c40e908d035e0a9a208c03119ee33e45ca8f4b08223f340b0816b1e723e840268061a86601841b18373286910462bd83750566105c2088d03009a178c30583b51c5e3ce47e981af138606d20d9cf691b82060467b8cf91e3605940b381591f423f3479c804d0366501c12394131a010ace01882b286170ff466841dba5b23ce20c0c1811f8a076c6e0836b006e3f246ff80bb054f302471741b783160204153418183b637041a88181061637fc7b486c11fa21dfc1ba8fcd0a160f7c014831f0362130c5eb8f4b026201b43a084b5017238bc0db8fd30bda15f42998b650f06042c83b88130aae0cc4340816b0c963ef25ebc527006a064c84c477f97ae3da2360c3510d82144446f87bd017e1d0405c88231f9201b47178c7d1e950c2e0c08dc106163f4429381990efd0c2e0c08dc103b60d446ff86c106163f241ba8fcd11be1ef441185110362) (ReplayFast.packedGroup 6 0x36625b90d110024e7c94888a11146200c8638d9105620cfc06c430584ce048c1708bc106090366756914d013a026406d80d90e690c1613380eb02460b8408391bb21b243fc46d80ed27ee5092167c4b702920aa425b826702460b8496e80d722990aa68688801252242f20a4c2cf05520522167c2a90d2619f436592230bb50aa6449812305de0aa4182814910fe0b3a390c4c910024a4487243058552099c091869305de0c1426f81e722a620b454b44df971a2c92182c69310ea137a154c5e302461a4c390939484cf048c15488fd04ce274c8608129060a29d439e8a53080a47644ea473d99aa296c53094270ed20efa182c2a904ce130c182802b14b90c16154812311fa099c4e984c31116048c47e89d302521b2c8b2847b04ea21aa133c26702460aa447e90c1060a1a1451691a90936488a182c26702460aa447e84c3060a351c015930d15ed0c1609188fd0252130c66a8d47005633d458d42678552430409483050e7a099c37b914110c6422407d9139151e282408b4267a18204a48b280d70d961a1437b922310c6099c501473d855204a4463873d022d231e23d826d27090c1615490c10252335418286cb2756490a182c26d08f64e1409182a902523354182826d024623f409491650bba035c97680e714223b02182c117023a040c182489ba03a5152445c0d722fa039c8e5430599da065c182486b938a3eca3b4c2bb20810aa644582a910d629ba154c88b0552226c36589d105be027c092877310d2217c4e981e7013e0b7c092877310d21dbc3a9876d2272478c46488c702464cbc9118a5f087e111452a8a5714a20fe43b4489b896e222c154812305de11d4264880523c644e444d89d30e3646ec15d915f0cf6111487088cd1392100ca2a89cb06ae035c195832d17da273a466c475113b4e94264489b896e11d42648803218e233444e889b2522272c6c882b10f4248a44e784b71d5a453404c809d12cf036c06c8730919b101c3658b1f22a9222e89982a924521e643cb8a1a8f3311bc18741dd83ba38e23afc46b1f924a9239ec0fb22810b6669d8d9a85530aa416c875e85bb3ef455542d985524df423a9233100246bc23a89a885530b6433e873d02460b7415442d98f320b6226fc12309bd1e66136812311263b1439081e7062a0aec897838c85b311cc16c81231126039c66e8fad023a045c67f879901f6065c8ba42d991160b643afca6d169e1b2c342922314490b66445867d05b21cf69b38a6e85b3048c44582d88d3f430c34f812485b300ac50582d90ebe1cf2445c88b26aa31cc2648801226646ba445c893024621bc390887f83ce0c5415d85cc90df048c9ca486b94ba32244eb47db8b3a309c9884799a20e28f21f1ca5b19122752154c98f25cd05fe0bf818884173f9486141098706042401082a904160f8a3afc98f0ed91d561938329015e30b459e40d184560344112471f8ebe5152385cca900c50c3616f809f1ac20c34706469f813e278a285d0631491137e75a8314860b0bb418a430382c639ba0cac67d0c9a487c8cf41479ea60a247a041238246051c93c87150dae079c0ca85b30e161bfa13ec4b509661fa20a3c27d028d0b462d69011226a4f020a3c123028e04a46644147832a137c13082ef152e051c1688aae828f051c33e8302824709f41308305024604a42858b4f119a2cba285c123060a0654094889318d5048e18281950246137c5594123860a25fc13b81950246098451e92930ea90c1618284df84c236e2182c12304ee065413083050252137c555847b0d3d137e23a9233100a44e44498fd2860b1e643aa8aab09be1c7c98c850b06091d5623d802b0d3e4fec26f8a8708822a4a34fca37061f1d54435430594b22a92091c27d04ee048a168c47521dd0b3e5c68b2c829300ac5944147971a2a62091c123028e06540a489d314760b3c536812926320c1418782d703c63a6a167ca7513a6098416841498246051c0ca81492112098455782dd0d8e0efc3ae8a9f27fa41e45474149832a048c0a48b4f15664a5405a880120062cba0a4c1950246051c13082cf02024a543b6913918da21ac21f814914490b3e5558aaf0d3e11d420380d7246629cc4018a8f0f9a431c54d887f232a4202091c195059e048c261802b12fe28ca091c195059e274c3ed8a6f147a101c09189d68fb70b3c13082e713a60b4625b840720010b3e0a382cf032a130c015867f198619241688320859f0b3c0ca87db23f22aa2167c19505de09841678fb90fb719fc3ed42cf8cfe12dc636931d171a0c820a3c86f032a0984445814715660b3c5a4488b832a09845338a3b2636407a0a3c86f032a09840a38aaf059e2d120a3c19510de09840a3888b12ce42245524967825209844b38063059e296654791b91535259e0948cd5059e2a7ca2d8a9a91172d0c1678aaa90df21bc0a3802b14ba00ac4e987e90c9a222a437c14710de00ac33f87e9239e1934168486f8cfe065401583218fb62a620a3c19504c2051c190469fa3d62aca190d355098631cc2648801100a02d489c8fd3252a251c5334147832a09842618c73028d0b3e167901e828f051c3cc894714d1051e33f869f18da0404167814706422d1a34fc86f246620143e891a715461a7a437c3031561209e2a98a028e1708740c143119e9a3e5a181c4730aa247844b342378e16)) (q (ReplayFast.packedGroup 6 0x49ec3f4431d862e0b3418a89b101d2459c38c80a1136a049480b87e4862f07c418a89b12182472c4da4315862a258c363880120061fa218ac315136a0c7418b895706420bbc0a2c1070db205140fe82790cd21d6c8d2902686af169c813432183e200145d3431788ea0c5c919431d861a25d218bc801273e253a18ac8870b990c3613e929085bb074c16e82e684e309c49f6430b970e2552184c13925150c1e9f88f8f1fee17dc7f74305860a3dec7c285e71f0d0c1618285f10bd63e2a182d0611ef90b9e61785ef0bea3fca16ec5ed0bee3faa169c2d3017202f46fc42d39c4e02fc6f142cf9b9e3ffc3da42a9908e45aa12ec4b70d9621c437641e78456067637f819d2779052682a8dae824714443a040f78dfe44fc0cd811881b303640a4871101ee048c0f382a9060e19a412e8c4103320b72154c149218203643888123062e0aa461e910b27ea121c03181271bad0aa617681e781b2414c0a4c0f7025205220eec24b044906e68f39306829306e41548a2503720aa406c814905be4e7c84d87c30ee621a416982cf15562d2c4b686cf03ce1c542d99279087e11140e5870709562cdc2df862b0c5e510c0ee8b0a85a7036484d876f0f121b64170810724f20aac71e8b4a855306e40a480d90a9a048c15488ed04f906e606c814905ce15349bd81b90e2a300493c91610c921b24639923d0cfa09d491041b98cfa0b4c04f939f1022210c0dc8aa885cf224c07b42dda28a319a0eec54b07be0d620a4c30503ba0b9c07b80d902460bb49ae89d30252274416e867d02910c160ee82e701ee0c140948a6c860b03dc094867d0609077617380f703ba0c2409482dc8613077417380f70252036436c8a250d0a488c93c849b24062d2a0eec2e701ee0364091830905da4d7409481dd1d5643f2184c67f01ee04a4182c0d90db200ac93c8b250292282a173c0f7112644cc1f141dda112278a0dcc47b1ea903de09180d901ee422c388831d063206e46fd81dd0bfa027c70c824f80f235ba0eec12306320aec13e81cf88ea44bc88f80f321ea035c95d41b9978a4eec17640f78246036465a81b9049e03dc0e781dd05ce2d2c38b9247137e2c3a173c0d9024632d40dc824f01ee073c167903d0e2e491c209870b1add0b3e71f8aaa839f073c5148c891655073e59189e719122a6a07bc0d90372093c0918cb50cfa03dc0e7896d13c9073e07b80d90372048c65a82cf0cfa00ac127809f10222a6207bc0d903720b3c33e824f01ee073c169c96d13c503de06c81b9059e19f412782df01ee25b454b42cf81b206e41278123196a47fc133897f13c9099e16f85cc849f048c98582e1020e454c36c8c6e83bb289438b9247137e280a0e7c123196a1c5c92387c681ef40f41ef80f68373036409181b90e9e1c5c18c8e3305d906e60e781b901b229b40918cb516963aac51241cf83720f8c0dc80d90d8e42243a6880120062a6c0918cb52616022c5068a65165506e606c8123196a06e42618717248e00ac2b7806320b637620dcc1b905ce048c06c8cb5037247fc4e941b981b2048c65a82ef03724a4c26f41b9a52600ac7558a0a824f0c2c16740d9824e048c06c812911fa430426191d7145a2d4416f939f077e1d3459f887319aa2c4a0a4d2230936480a093c0d9024604a447e90c1024e05240dc856f00c6359c6b78309061a209c51441b9a18204a42238cd5061202cc2ee93ab061a4dc470b414981b204a40938267024623f47d684c3005609d48fd886f1aba1d74184805d009a02d486d8eb7130e4b1492587010641049e06c81291f5a099c075812311fa236c6fd90c122a60c5415d81490d96049c49d8aaf14522cac8678021106a25b40e587c30cf610fc2228b3b19aa0d3c587904507f248945a241278d960efc0dc8cd5024e04044b692831e1610fc22287c30eba2834501945507fe035c1ab824f065a287a0dcca9f1632077450b4149898600ac365867d105a488c4ee4127955e2a3c85e89e70e9a21ca06cc0d9037205245a78267144e027c1828aad02020b4c09281cf161a049c5a681e70e36421a0e7d227169a1dcc434876f0f120b548aa81cf155a1b240b682e11edd0b3e3f68b0907f22c9214bc093022642c20fcc0930fb106e616780d904ce048c91481f903ce1c6c9138e4300c6421c0dc8dcc83f30b3c182922901b2099c11686cb26f61a7c3b5876d0ee61e6c863913910d24664383843f08861a0c34087eb0902282c4f188b51166288c50d859d0202082c2e0888f0dda0e2c27488190f1e1e1c0ba829703f203340794481859e48a406c83050fd64dec365869f0ee621a438385bf2332110c3b78753013e072c42f8b3515522c94105838525de46742ed8b09082e120493483391609176e95883df03ae031a167c0d90292289404f82cf15561b3408082d326ca1db43b7877323c61d4c434922303963c2c383843f088a110c59b8b4b0b7e2c9c25e849d070a510c58583f906ae0e6406142cf81b205245128937126a099c09182e1020e1b2c911867b21fe07f49fb81791e9d07760ee82d481b3052413380d908ea176c18282cf0e422c8c94184b510022cb4806922715ed176e5978c8914590b3e54e8c8913d1036625b90d1100a478c40090db08ea0b3c182922904ce048c1779291273e27744f083fd01b2279491391bb13b60aec19691db2331) (q (ReplayFast.packedGroup 6 0x19e448a80d908e207640c280e90e4a02bc1928fe3073a0cb47f8840b1209061613d801d01b614042788679030a069c7c8418584f61c92074c27b003a036c28084f10cf21c947fe40d9922a09ec49b801d016e24e406d850109e219e427e89330b6e1cac89b40958c2204a200ec0af003a236c00fc40d1189007600f801d05f9007e1ef88c4803b09f400e8c1f2522233c46b80e9135620042df82772795007660f800f003e007400b80d9030e036400784fd003a13c404a8185034a16e20c2c0d903090c2e34a8e0285fb09ec89e8936834b02bc1948327034909ee13d82fd122a0bf413d80db11b60c2c482800f002e017c18a812b1add0c5647983f9062a189c23881d90256356218ad0251bae184423881d91b290bf646088da84f7236c18580db04f6239417e84b70986003c00b805f064a04ac6b1914d01ae2fb45f0430b815e0c9488d42fd88ea036c13d88fb11d2498440080b5258a307c467427b88ea0b349a6911f10ce1c1c2df9025152a0f7c04b88ab099909de04b8a9484e330f400241f18d962eea0f6c3531b8d06964628c2d034a0f720d3c61f0c0e40920d2c6050c2604a20c2c1a509fa00740c280c0834b13c400790988253069400240e984fa132a06dc0d9000903060d38004814f19b4577822a800b030426180a70256029c0f88005062a039c0608fa719b203ec3ce89570cea036a053c005062a039c06080e91126459405340e9800a0c54074847f245203044cb9133201a25a44008c8f250625ea074c005062a039c060918512ae12dc94880e904ee04a4449929322ca2562094c005062a48a422380c081d303040028315230a255c25b929101ce48a4074889312f611d49a9909681d303040028315230a255c25b929101ce48a48b2920112f5036e88a92a2814f25fc9ab85cc814b166c41e92e4800b00140f880c108d212cc4d592910b7e13248e488012796025c54a81ed0252256443c82710abe09c400281f1059a030423484b30992200486d827b0e0a1a04341844521e203f407f9291025221ec43b93cb012e20148f18803218e40c44d585bf12ae036c0748973014a194421580a70dd903a606084690966132440291e3234625bc4b883f52449036e06d80e884e3030423484b309922004948812904e109ee060800503e20b3488f4271a12a25e2094c12922ca03042598469000a07c426488052272035c13788c2814f15d4288831f08d21ce405287f5014e20a42e885e70bca09c41ac874a83db030423484b30992200c818812903da192496f80d722ca0304234876483db0304259800503e24a440f690a512f507b606084b308d200140f881ed214a425a0f6c00503e2439c09481ed06ae4c2a0f6c00503e2030423484b3099207f440090db059a48143408683112e22548e49291135604a426189570e4a3bfc759865103ee172c18541e188d212cc26488052272110a094c0c1000a4542074c0c108d212cc2648805227200140f8826f01e9001621282ef000a030423484b3025207b40f080e912de10e481888dc84e311a425987da83c309c40f080c10b9a0b7c185427183da09dc06084b30d16445c13880d7230e09ec3a390f284f707b4060846909664a448689131100640c421c894484e303049b781ed0d1609dc88b80c1096616a487980c1096603049489131128907b60f69149018107b6060900b10024e7c4a1412983da09ec06084b30252131440090db04e2217c37b894284e309ec06084b3025213144038833100640c440090db080211a44ab8ba722ca035c2178649204e165c13889810b8a47cc4b4427b83da030423484b30252131426f880283db04a406084b3098a20045629291128904a609480c109664802094c3510252078438d939a83c3030423484b321a24a44401909709be25ea094c0c10252035c259914c82530304259916512f203a694880c1818203a40f081f1025207b413d83170c9a12ec17e80d70cfa155446942fd84f600ac06081e103e204a48b280e9105a25c213dc0c103c207c486080e904f60c5425d86cb02520c644bd916505fa035c4b487f71b450c6606081e103e204a40f692830eba515406b811d018207840f890c1025207b413d831506a226b44d1427b81820c840f0d0a309b503060f080c103e107860f0831912c9078613d81e086331b1c3ae831924620c5218cc6c70eba48a41c689ba85fb1a1418e40c1818207864dd802b133d030617780c112ae078417e897683c30b34446889112fe4a0c84489bb0f5225942af81e113710bf633482ef2382409c38689b9090209944b2812b0b4e4c2a060c1f121ce26ec17e89650256030217ed0e7137609bc363875d245203e4237831485c334ac3ae8bd8818309ec0f882e1055e25dc4a4810709b64e7c04f874d27420302170c2fd03e109ee91482ef000a09ec4bb82e1137238fc26d42e18e36489c4df899284f748a4177800504f60c5423782e10a9a0c644ab871b097626e426d885f10c2137e8188438890316bc26d444788ea425a0f0c1e11b09110e23a826501f10f8e1f8847527c6263218bc31706290e2e3f2864f10c6192489c89a50d350c5e18b832183e204a40f6835101ce45cc08e431da446136a18bd15b01d10c5618b831521ce26d218ac31513620c844d9831d242210344d34321862a26c40748927129d0c7618b831d1322) (ReplayFast.packedGroup 6 0x2fe21e6c1430351097e2dc8d42820b19dc1a7844d081a04e426b81050c22063412f4105881a19dc22684d7069e04e408282a10c06097e1ec84ad07221a7c08d41058dbe19dc0828347081a113426b860911620d34229846105de12fc09c86050d1206a40498c710d2a0342082c40d089a135c458834708a6117c23082ef097e18b41e6917900c60414083829d09620a8c12f827f087904161a380630b1e114c22f846105de12fc17481050bb6097c0e4826f04fe36a233bc6df081a0f5c1ed85bf0baa1ba42068ef92422428c3808cc30cee198c18447018e02287c9e7846f0eba45da374c40d07ae484477c86df090611f437484d30e164c2c0458701141a280c7958a1e8e1710341ed86e90c12184426983d71df2459498580d722da1c2a386ce9f1d460e7474e470b8596076472b8ea102d2007a374c40d24221b7c38486e905963f5c71a81d901763dcc0c68e008e1311f42418701141a280c50f83f9065a49346eb470185de011c50793e10fd11ba615d840d07ae12b437481d3031a046c06b86f784de007e00f82fe8dd3076495b46df881a1c4c26b8671089a17541f78b948d83351405e8d8e8d3f038c06f80208d2b03ac13f46898b62064c7ec468781be038c00e46759aaa35640ac8d528b63149c2d84671a47e0f6a297c40d027205ec7ef8359086a14bc0d486230c1a1e9426b41f5a11a1cdc0fa81f70006139c0bb466780ee014c010465f9a62008a328cb5316aa12c2309cd1b1a3212c21e2c44f25ed07e629c81f8872b0f141ca46058a3a3e522fec5fd0bde17d47fd45fd9fda17a47f745f780f202cc1c894432335176e32286de8b97058478145c982ca365a2dec7e907fa0f9c59845b9817a02ec69a45b59d3e37a405c8e108b670ff41ff8144860b1b647b742e78a222dfa16ec30505ba17cc17345b18a4218b22d7d0af10890a7e083835884b31a2c13c825903fa0a7c79c8439087516b6577866d044909660fe82590b5743fc0bc83568b5319a481345a7a2c248a4394458b8d0e1a242b5c329062a1bf2168c8d90235067638782d0800b067400240f781ee00122b0ce410009003e007800483cf079c00243098612001214bc29700090426084800480330064002447388e600122afcfc5000915369e88004887710ec00244398872001214ac295000915169fb800487eb0fd40024183830600121adc35b0009140e7d680048a0341640024315862a001227ec5ad000906660cc8004828305040024197832e00120cdc19b0009024e04980048327064c002418b831600120c7c18f000906360c6800482f705ec00240918122001227cc5ab000906a60d480048347068c00244f18b6a001221ac5b10009050e0a18004833f067c002417982f20012168c47d2356199c99e865f09e21be437f80410dae4afc1688434837306e400244f1a65219c461a44e9870a12ac8ee83b0828b036c570826f15c205145548fa52225051657084f109d2274c0a28b4b1f4a1632274c107045a099427444f195c213c44e9826525ce44e41728b4b24522d0423780f889e32d343658727020e0014570893103fa288c9fb812b1bee488c04f8dfb04c219ec70c906f088d06760ce822889d31e8c0f982eb1315137e06d814489b7287464487e8899b0f9c38484451afd132e20086c2898f07f411244c5889a118422f90f683f3163c17e400f801e07e20dcc00f03710c26007830885a3003c1684109801e0422245c00f1a3912060078d4088e7003c67c4471801e162a223c00f0d81110e00791b08877003c3744439801e4372217c00f20411006007913487eb003c6bc438d801e15821c1c00f229d0d6600792bc86af003c41a4329801e479a193c00f2205038600780e0864b003c2de4321801e420a18ec00f20690c660078382862f003c81d4315801e404217ec00f0a050086007802084af09d412b427b9bb235f40b48db684ef0d442b541a78a8a096a0d2cc9b0f722f920c3c1a1030e0f9c1f88b2483430fcc1ff84071629061e59a83fd162d06162d98004824f187c06041218d621c9207acedb000903a60d0800481b31b6494340c59bf6001205bc0a1215a4b3200fc7ad22721ea486d80b50242464c07a401d801e04e46c64017801e1bfc836848524dd003e00f801d001e005c62c847f00be3fe405b80db02561d546b740b7803a3fe406d801d04f61cac62c801d001e005c23f805f024e105c6eb40af81b61c9200fc43b003b236c057801f003a09ec057832901b602dc06288fb11f223bc474864d11c2239407480d9288503a600e80db018a23ec13d88f911de1934474850109e219e427e85b70e5644dc47b40c588e20074057832506520c9c06280e9125e24740ec8c2d07ba172459e923b0c2626f448740e981d202dc23992331002436c165919e81b316fc05b8c4f07fa02da062c4fd09f2176405b80e908e6036400e902507be131c40090db018a226449f40c584f6007406d80b701b203a4239902507be131c40090db0e5613c427e85b70a0219e445c80c5068224aa062c473204a0f7c263880121b60c943268fe31ffa03141a08916818b2a5404b902507be0e9c06240e9816e09ec4968469123600744a083fd2466200440690db238e03a454a8097091503a62df86cb05961c1a06cc01d096612dc49740b784f6007406d8929126e02dc479850109e2)))) (q (q (ReplayFast.packedGroup 6 0x2f2a099c28925a61e0c3c681330a9205ac2cac16118911526669823118ad139609a803508461b6a214cceb02c20a9c62642e7895205068b6811a80b7220c25484a7094a016c8b6865080b7129c2548883094a19440a081a5043a108c02d847316e6057c5b0405b834a1124229837f06f604d429588d90dd20504048805b0a7e31e43578b90834b0b9c0d28b8f05ce06946878c7522da04f465588d91a4e14445fa802d06a204d44a98bdb035e1e0c83b832f073a34541ba8d1f054e1b7a173c19718e9069663a916d027a0d4420e82e7034a326c3f480db17ca20fc3de88230a2a325425484a711b21bf465286e70af60e745de85a1193e1a4c2f18cad17fe045a173cc7522da04f409a82e719ce2364686850f0dce078c80a881d211a06bc5e8895316f90b9e63a835105ce2fac272883f0f6e423409a8453089210a41bd8ce912a602f45e64429a2da04f409a841d08a6112406d88d9028633bc38281af0dd22f344a9837e85cf145463a916d027a04d446c8549170a10a4373857b16b2254c5db81af0f0e1cfc17385a1073a17cc5f7837517e1152663a803b026a129420e842301b623648b681430e12254c382923b0b2a0dd42a486db809a16f604880208a9304f422984550b7a15245c145bd8bc6183c69486db17b9165625384a508421074229844906f20e342ca860909ae16f468b470981b61074229844906fe0dec374870583be078c56d470197461b9c5d946e98c16156c5c1412380da048a36fcd0f1a4e144469385f317b61b6e2bd84a9035e1e1c39f85a10b1e058429745d987ae0f641a686110bb1199e027805c8cb7335c0b18c5a8c8300fc01d811c8c27184c789815d1e61016e22b84530846016a309c16302d23c142f28f06824f049c0cf43e38b9e0f8a178c2f11ed50b1e16382ff0f523f6c3d845b1859a1b1c3d493768b3f16742ba859f22de1742240c3d1083a11fc688918d0d1a12041c6884c8b4f0b3417f91810f521eb424d90db22724a6c382455fa4aa169a262c4590989132e83384ca802f1c3c00b42578976095a24ac0db05d5124e01790fa88e704dc33341f9827207e2235c4f90abd0f8609d864105f90e2e049847286b70cb43e787e3123e11aa1acc3e102490bbe1778495092644a2177c6850f824b9a08ac2cd022a0bbc0508125016a1ea41378f70822b04548b38063059a0454965826f0c2637dc6e4801b06b50bbe08a916705de077c137838a85df484424281150166459c1ac81d3059a0bbc5d089fa87170b342c68a7115fd0d6608a916700c6184a177c1d905960bbc04f8df71c6a388c130882b1ae9045608a81050e320e2c261802b0e021c6408a810509860e2c01593ab059a196c08a81050e321c4c1c584c3059a00ac34c8b3f145a0ef422285b0822b0bbc36f81070eb6130c1c5802b022a1c641ac840d09aa103c05993ab1c12382c0ec82f7142e110450143598e321b7c1c58709022a1b241ac93ab0db6076450b812513420ef236dc0b327561ba41378e1a86b31b7c08a86db0dba12ac083933b0e160f6430180e9026a0d62385d33b278e0d661ac83f5028603a237bc14306b1045625587190dbe041c1c584c30c3a184431387090dee1134241847d09a60f5408a80b300564eac7088e0f073a3852384c2bb21fe43e237bc38b098600ac31386110c3a1c6436f838b0dee1c2415284ab25560f6400888a50de60854060470981664eac71883e70e011bde31384d90c22074c255871900360f6437493ab0dee1c068518a168def189c1c583e704de389a374c26105fe1ea405a93ab02491b7e1c5871913321b7c344465b8cb6284a344c26f0d111b7e941875d12da10fc8bb46899bee279a2dac5b5033d19de18c8d8305f90e2e38987192146283450793e107161fa21adc40d1162135c22683d70e1212ac1ad465f8cc60bf232dc445024a405c8cc461383be366a302d39f140516e616681df0ded11b6854846d05e242aa2dac61d018116c616f85cf2435016e02d80208a8714fc2a1458f98b631843738c4c8a5f129c2528613187e33aa1e6cdc11bbe1b9c6ed43c58fd20fe455c42d3959a0fe456042c985a637bc70d80bb1eb10076024801c854716d41518de1017e3822151c0bd28210a7632d8d6484bf2b0456688bd160906de011865f04bd04160828081081a06dc054807927660a8c14e82a122da18bc16484d30ce90c261ce90d68593103425f810501020a740db84a5079e3be4056805101520a8c150862d22da22c426c865725c2044ca048309262e14740fe8228853b06dc77c840d020a020415193b300f202a409c829d0c5e064c3ca429d8b8e02b40288079079e02a425288b105de103425f84d30cae0a74175918d08861a341fa85b103510a8e0828081036e3be403c88b1031a171c00d829d9fbe0bbc5b581fd04de43e46d441b7897e10340828081116216e4a1d9361078a0fbc083829d036e063430884b1023601e48ce92531952135c15183390e1214bc10f826f059236a21e2c3c5081a041409c858f26c2041c1ac843507990f162dc84bf081a041404088b105de0a843a8916d27664aac9b083ef020e0a7425882a30c0a494c65492cb09ae4b0c08983c52882089a302c60917f1176e23e82971aa116e6206933b020a020409c844908a6108426b924f07aa0fd417e80792766184430483cd22da) (ReplayFast.packedGroup 6 0x36fc1db8c7b1f9616dc2f185d1275e14dc79b45058b2a14122dbc0db03dd16560d4858f81b6411c7e8443386a210ca282ce2b1bfa02ec7e343e3a126423c1f185048b03188c7e8457f9e6e05547e54573a14a2a3a2a4c15d1a0606fc6b9408381064cac8398d768a5f36c46d583a71a6d1396953908e8917270c09f44578bea3aa222ac4311fee3fd42f48f888863495c7c685e50be63e3a214cf3905f9109e27984ff0b6e069220cd15d031e0c121f1c44f2565050606280e102810bde17b8f1e83db07b46e243c3804607b60f68dc2862b29348998ae485db041c17642f79e7605647b642e799ee2b1a168c6cb0d9e2a12051c0a307c5020e9958169010506b60d68f3302ba3c52131d18d05f9096e6d78ca11aed08c611885f10bd63c9a118cf230bca3c920fbc97d04b507d60148511074e42120eac0db0bbe47b20d1c08100ee068a0d7c5fd1f1a3e3c2f38f82810b067c04281a8835b179430941a5826a04e407440e591c612c2003c00701ca05020bbc4852285058e33083148283047408b92ff063904f638986fe82672ad41f38ab68263386405d8dec825f1a2c24286c482473e742188df4819f00f47cc408987fa03243a988072005020e0b18d7080b7226c09240458fbe0f0a01fc08317522ec41ce8baa805b107484784a9094e00b410d8221042a036c022805b007e033c0448c9b192a32348958123074e2e6c8b6813d055a0a2454282b704c607d43cf412384de2b32044c02d0436088410a804500b600fc0678597095202240b5815f0a5e163c29f93c317322e3a044c02d0436088410a804500b600fc06780db024645b409e80db024605ac0978acd0262022465b8cbb16da0e741ba8cb88263339c0a08b77073a0dd4674412f85ee044c606412383be165c566816b02462ea46858b7d06ea020a091c39d074e2eac5d6837516a5033e06d8cc51922333466f8cb10dce022409e916d173e0e9c0ef8acc8113036c25484a702da0a241568a85056e0754a0d879e80b7011401682150442086c1a88135094e108420c86e10dfa0c540c988d90a6204f4098805b198a32446668cdf19622e7c18f85150c720a240368029056e1e843cf878d20ee20ec409908d03ea07ec19886530b0215fc0b880cf084e19fc3f881ad0356474a02dc4a7005a085411086fd026a108418a821b00b6115422b825b01b602242ae8a4a8113036c22a84490d86292a02dc4a7005a088437e813508420c5422984490a7e048a01fc045005a085410d845508ae016c12d803f027a064c6528cd702d634649d78b88807f115422b802d0436085402d825b045a01140a1822106a204d4044803f198a337c66b8cb10c720a2409781f71c5a1e3c66d878502e502266558c9b192a323465286390a2a0a2446c81f503ee2e6c3db878f00da00a41978785073e05dc6568c9f0ae6229a01fc02d042a115422b821b00b6096c01f8453089204cc67788d9024605b422a845704b612a425284230a7e202c044848b16ed05060b58cea826708b401f8133197e23640a0816b197505060b6845508ae096c25484a5084614fc405808909162db2099c2f7051207d481f405b808a050c06d802d042a088410d81350952129c20e8133027a0ab402d88d919de349c6528cd7197e0bdc144816b239a2a145178d190aba08c45c181c50b1d04ce022802d0436064c6528cd70266057c62d413388a611245af93b506fd04be2298449237a0dfa02dc135005a086c1108215008a016c229844916be048e153837e80b7036c22a844900b61b0c5258c910b2a334a02dc16d0252036c716812306ea016c5cf8c91199a337c6588c4919b601b418f85150c7215f4097878716c9016e099805b02be05045cb405b894e12a40b682ad191a310c144805a8283129c254816d055a0bdc0af8c4718a63154144839f14f104ce64a8bbf1745048e5b98b7701b62db425384a902da0ab4144812305ee310c02d4123945e08c45b0405b84de28ba022c14301b600b410a822104360d4409a84a9094e115422b81970316066409e82ad0dfa0114091825b00b633bc66b8cbf1762316c14482311466020c1ba8b88824714fc6678b8280b7016c67381231745016e22a845704b6016c09986e7034a048c5ce8141172d069665b8c5302830a241188a3c8267343c0918bb280b72e7c0918ccc808b00b411084a703321bf4254821503160ab409e819704360d44099805b008904ce229844906fe46f4016405b88aa1124361805b0266048c5d98b9d173e2eb438082890d2e2aca099c45508ae096c22486c31a1e333465b8c531a161b9c118869714e9016e6628ceb02c63132022c02d0436196c68c402d834a00b402d8c7516f22da2016c4a905a212a40168141027900b61a881a50a56016c0998035042e04d4211813118ea2de44a98be5193632346528bc3019a00b418f828900e250543c18731008a16f2099c0db19ce3254677819712c214445d1813d074e237c2bd87bd1046381c2d1405b834a087410b8351026a016c173813d18ea254c46c813306ea10a45f58ce7179a33bc674802d0a2206bc1ce92c70f0510a609e821708520a245e380bd197110a60e980db094e12a410b82ad043a10a417b8bc88853075c4ec4133885204cc5f8816b17d104ce09a895309ca04cc65d8161188d04ce229845508ae11240998bd502d6)) (q (ReplayFast.packedGroup 6 0x9ac24b876f088a011212cc9af1d35073e9588038834f36ec6e282830fcd0536691902f0a7e148417e40bb81b627da023c59d017500e601c81a7039e1a5c845814d04b21c4412c814d008e1c240238c7f10d21ecc161825904e640ca12cc04704b20b2c0e78697022a17ac92442cb839e1a5c0a68047022a2a3212cc039034e073c34b908b008e045458741cf81b60b2c2f180390abe073c8058258839f036c16580390bc6157c9e68047029a069c54584b3059a073a165c2cb098605342b942cb81b600e4165814d151a157c9cb8b02859709c401c42598e36053602381a70b72459201cc46d0b3e1a2c20b8485059607f413c85ad034e041c08c8259020e045c06f8039018a053212cc41305aa242439a88a8829b09e40fe868b020e16f412c8447029a0c5a2cfc0db0b3e104c20b81a70596041c69683df0232022c4e986db1391167e06d841305aa069c1658cdd020e045c06b86cb008e325c84888630e0a44e4237940288db167c06d81a7082e104c39193190596041c08b80d705aa011c587846d1605167e16a8735008e439c501441788260b5402386970dbe105c58793211002436c38544178d2e0b5402393211002436c20b8c9705aa011c20989d30682272220bc0db034e011c209872704f209bc76244138596104c02342d58596011c16a8413822a1b7c374860485ab036c16a8697034e1c9c20b8b1085ab036c0d382cb020e34b41ef811901162c4436d8a048597036c16581a70caa34b402382d508260ed433f890712162a345799283055e07c44b68ca710a21a0c340859f23e119fe02381e50e5648344ed42d595220b2c0238b11218a1dcc43482d51409195602386970dbe195433f871524521c8238ac0470dbe195433f82cb0d2e0abc54692291516402c40090db0e5d19fe0238b13055e2a3a32ac0db05961c9c0d38ed0859719fc91480470caa276c16581150d2e2a4464291228cab011c08a86970e42011c161867f0caa074c8ab467f81b6069c02381150dbe1c945899159151d195602381150d2e1c5491481a70caa11bc38b867f146209e41378e968e2f011c08a93970d2d19560238a8b1206240432a8b06834f069c38ac1df008d17ae0ec8a00834f036c38a873d0d161c5c0238731020e116c13c81fd01d617ac24285ad1152151412c875b062e129c0d3800f0bbe16e606b85b88b5716ac86c45eb8d2e011c13785ea8e7b011c398899b1391169e13785a68e6b1cac0234731a146011a397c34113b51c865489397160d1c6e5918a8a8e2f1c6c3908a8d0e5e1c5c34b472f8e2a011c546899b1462507c54889db0e5724941a047218202011c90686cf059a1c5494187a905fe09843908697002e2c447858a04802f19a483380168e43036c8a8471b81b6011c08a812a8e2f44c44ed4573808e1a5c36f8573252212d457a4715808e071c38a8115161e3e8c5004715808e079438a80470b1a280a38ac04703ca171413792f48e232a3c08086cf1e16280a25dc11903363aa2099c0b9179d011e06d80470d2e2ad464489ea808f036c55a8047097604cc4f586858142426c2e78ee0808f036c55a804701b61a145608ab511622af42ce8dbd166627aa342c0db0e221c54342941f147d1c5606d871512da29da38ad4230e23036c55a8047808e2afa0f8d2c505ae07c2385c3411405105e20384171dd91c264ca89da8dd31ba434b92290e122c1c8058801016a426c5024709a64220343d98701224627f2380c26f128d1ba636f94210c091b7e85286968c0b1a5c36f860510011b7e8018af48d2f036c34b8aba8db72b143e445bd812616f234bd0a313fd0b8616682e08977036c55b869715f6045457e84bb16022bb482e859d166627ea25dc0db0d2e2bec55b86db15fe0b3425d942315111b6e06d8ab71f4627ea34bcaed191227ea25dc0db156e43143b58773218e21a434b8afb022a2bf4844917b149e48a4a0f8af9160212ec157892124191a5e06d8ab7218a02d4400900b24522be233fc265058d131622984c48cb73a9c7a58e468ca300c401a81a88c8b141479481671e0118fe06d827e8c27191431f82288bfb041c18b42e781b60b9c1fe8fa08bd70b345fb82fe8b2b036c1698d3f0c9a0f122c7c0db0e5d0b8e06d82e28b030204a1d4231827608a20d6c1ad02d208c20e4c2bb054a07222bfced51c1a3b5c745848b1db115f65258db6846b08d4158453786521c92282cf091eca056478b41ef8cf2468421b40bb9d9a02ec0e3c0db025502ee2bf80bb1ece3f1c05f81c71bf902ee06d80bb1f9e07bc3088fd0838f071c05e8e2a838f1d446df40bb8a0a38ac29b81c7032e37f405d858f1f8d14de6df81c71ece141471582a700c63cdc0b08fcb06ea14da282cdbf038e00d460441c79e32071c2be8dbf009216546778cf105663f2c0ae81690a0a3cda2bfc3df209d15f60e385bf1b7e15f478c85811ece059c0ac857e8b033c642c08fcb02ba3cdc0e1881b048208ec3a880c100c64d2c85c93dc8b03036c2c081ee8afb071c78c8f9f02d2056c2bf41c7838e36fa282c0611f3d071e0e38f671c56141429bc0bd1f8d14160e38f671e3214140ac8f368a0b14140e38f671e3238840b38fca838f141478c8cef19e236fc0e38fc70a6e3cdc71080611f9605a47cf453782ba1ddc7e541c79c5614140c68f49027e1e1c3fe81c70afa) (q (ReplayFast.packedGroup 6 0x65c31685d301520f4c379875100a246441f1803901de041c37b4095802a00ec02d86330706464402485f7116e02521c1c05b233a49a4849803900b600ec2068135002a12fc07781072616177c23586fb0c5a1754054814307051bee0c5801b0df518ce02d803b081a005492984dd195218cc847919d003600e4934818b01de177c37dc2150549036e06d8cce8a6f036c29b46e981b63c420e4c0db03910b4606d82d083ef036c0fb429981b60a6218ac0db06291b7e06d87048dbb036c65146db81b61f12090c0db02410b4e06d82d28d2f036c525425f81b6097a1e2c0db07891a5606d86948d1b036c5b5468381b64d022afc0db0abd1a0606d88fe8cff036c69f467181b6471232fc0db23d916ee06d85ba8cab036c641464381b6470a31ec0db1a5918d606d88ac88b7036c22d462f81b62d8a309c0db16dd181e06d88ea8c0b036c47a460381b623c22f5c0db1585176606d8aca8b73036c52045ad81b62b222cfc0db158d164e06d88e68b03036c56a457d81b62b3a2b9c0db15a515b606d89ee8a87036c53d449781b6290a236c0db15a1113e06d8a7c888f036c522444381b62b6220bc0db15b9104e06d8ad687b3036c57443d181b62b921e7c0db15bd0f0e06d8aea8767036c566438d81b62a0a1a6c0db145d0c5e06d8a7885d7036c53f42e981b61c8a16ac0db0e4d0b2e06d8728856b036c17442ab81b627e214fc0db13b10a5e06d89ec84ff036c4f8425781b627ca11ac0db13e9089e06d89c68413036c573420581b62b8a0f7c0db15b5053606d8a8481ab036c54040bd81b6291a02dc0db0076005420680d50c5a17542e9805b026a02f41a3848324760de4847852d05fa46b410282eb1fbd02f606d803901aa00ec206921100c602f42aa8fdd022a2b2a05ec40d1b2e352c05e8dce81ab016c20680770316036c4ce40ad8e261bea03bc4ab0dba0f5c2ec923e80b7016c03f90930076103403f8077007101fe8b386112059016e01d8015081a18b42ea85d300b6424c01c840d00ef018c077405b826a0d1c2418379211e14b432f8cc080771034908805b007614842b68bd70a7a0f6a01dc03b081a484402d8bd68077103401d807709b211342e383d480ef036c03b80810a4204d400a840d097e02b4a1d818b069e014425284ab095a164c77c862f09a61194970844305fa190c5ab40778076025c02d8521081a484400a81290c4613742b6801b2676018c25584ad05561034908925300b60054290856d267602aca20803900460f341fc8a9d219a2cba01dc40d2422016c2908015097e00ec8b68b7b00ee18bc2fb80ad2876014425284ab095a01fc2698f9480ff036c09a840d2422016c0a684d9022e113c3ad821b042a0ba46518447149636a202dd1670c1210341a383d5242200b41e88135071a120c66a83db0722016c25691670c12120c08d85f7233a08846618d0680b7036c25f81130cae1a34321863d044d00560c280db116201fc20680150c2a180433882eb05d20aec6548039012e494c0fe80d507aa12ac25682ad0326510411480d700b5035620680150c2a48fa03fc0150c2a32a403180db002a1804206861509ae11341ea84ad0956493c908867100fe0a849ee811b213a07f4108857c80ff0054300840d0c2a135c22683d509563dbc02fc0db1946372200ac07f095a12ac206805f002a46449298dd3007203bc5c580d51ede3f7c0c786310baa08141fa40d581b6103400a91910072017c9298dd301de0a0403f84ad0956256c175822d03de18d406a8209020a08d46d08da506a61f9a0f7c07f095612b42068015232200e402f92531ba603bc5c584d703da0fd40c785d50a8640aa0f6c0db0eb503be06d82e9194607b206ac0db055a0aac10482ea80ff103402f84d7089a493c22484dd002a46449298dd300724cec1ea83d70c0e4f1c03f80d50a4e0a7c06d82e919460f0a06ac4bf033e044c15a861307e901fe9b08435053d017e00a840d0c3a180c02f80d5033e01fc06fc58107b101fe07a840d095a0e4408d854501be01fc5fc40d5802a1c4c38c859701b646448498039081a0ecc01183f90fd2045412f82571a7d01fe010805318e1017e00a86030c3a103446c805f00ee035403f83d5095a03bc26981170d3e014c5fc40ef881a00548c8860300fe0f54252861d0e26236406a805f086a20dc38c84bf09b2044c0f782072812119402880ef01a618fc1114207801e110c23241ef81b6236421a83f503de08ac13f800f231901fe00a861d11b2035402f834f069a0fd403f83cf08a6113420684bf09621364089861280bf236420680152322180c30e83db07b2331c1a7834d095612b402f80d5826e2fe202fc45f08c2113446c843509f21c641fa8297022616f462f8207043e0f8406a4015881a0b2c01880150c06017c16580150c061d448d14015859610d400a42cb881a10d416592531f6e018a165c435081a187430180f5059600d402f91a31f6e510c024839101c20c8202fc05f24d20d3c1ed42cb8c3a067c30184f90596002401985df03110b2e4a6840d23460f6c1a7805e802b277c27c819b081a18c42ea803124a63edc934805f002a0bf416582050bf90b2e06d82e9194610347b98e35017a3f5a139d2db1fe109ae8b4861b1ac904ae06d812b0231072e1be8038815712ac37d40458396126c05581cb121a) (ReplayFast.packedGroup 6 0x44bc8bb4239828a08fc3348b2b0472120c65484d716760f7c3428a2884732cac01c83f9047228a211fc6490c9d08f66be8e251bb1080634986e1124620e406b82bb040106b6255838f085104f6191918a81db103c01c40458b9e0112068c46308a21b0c37a86c480c703b40078320807717d42f38f5c803b018c1b0836f06d6116c204817b266200dc91c90b3220219cc37e84a7003a00ec31f86ab0ccd00ee01b933102f610241b5836f06c248e48599101003a098433986fd094e409c276845b22d61044121803b04525034604813d01ae044c26c82cb01a218440c686dd0afd0346068818784fa41aa068ca971cb2097c14182f6807708fc11e401d8ce60894115845b0dfa129c277902718ce09348b580d1095613ac2068253003a1c4c0e38eb8803b035c16584d9022606a406081d3003a20941eb818707c606b401d8f2087c7130c36d865f1a5e007c0b48f1c830f061c1e983e307ce2cea206c45b0ccd10260f4923927bd0b26164868f0d2d09b64e9826504da08221bec37d0072365c6ca83531b250f8e54d8b2b1baa2c620c3c18709860f4c2c686da87a70ffc1f98b190b1a17aa1e6c4090071096612c8f72878b074c2dd80c6872b11e438f842c836700a41cf81b285ef0bdc2e5871c84b7096c46885c91af50e4629e853907b50dfe7738ee90bd23a7a19aceed08ae3bea0eec107055905460a8824103b90bd618c81ec840f19a489d41f7927a00e20e4c4b323ed06c634f832080fb01f41ca419586fe00e20bdd0932472423a07acd5f1aae25746b38d6d1ad215ec2f9809480a306a42918194805b04740d8803318120144103940f0546072408e85c7040e014419a81b100c6503c1518373072200cc02e804d01ea06a40948215005a050c0fb817b080202ba0bdc17b05e90e4691d82d4866b047410d833483ef199c251812a836306c46ae895f023a086c0d4819f261620220e4c61b05a906c69858261056a03d408e81c9033e08540d880c50d3d072608e895f0d0e014c0d8821508b906c64af805326160e42028c20701ea04749858119095e0cd43208221042a0c7437c86fd0326061410d81b112be014c02881f705c607246b041b1823a0cd43208119095e088437e821b030a064c37c80f5063a4c2c10a8207009a012402581f705460b8c0e481b11d6e3a6c0b58ed6866b046425784a309524c2c0424207823212a408384bf095e021408c8107023a085410d8335040e257c9d982b50723358412a89c4866b0cd41c1c48300c50cd626c811901ea190418e8049009a047410d8107042a018c20482f5856a0bd412a85bb138a3832103c11d0c82046407a831d020e257c02982b5040e358216fc4d31fa90b4e3048c7c84bf14143228f34840f085410d82550391080e6a8908e83b7178c2db41bfa072124a0d1d239007106560d486e3033d038e07181818062047209ec1890181042616a8180820b438c80240ef868e00e206fc21d0436338c37e40cb9c3e00e2056c483007102ae9ff8038812b143c37388210b4101fe1758c8b089d016e0df80ca80773ebc0ad8f3c802b016c01d8015012a00e405580e901821d4403f40ab812a00e48b392771162120c1a3805b0076005420684bf0272253491d807f205a151c2528ef9035219442ea860902260de4055804b009e02b4114868d045502b63eb8481209502ae2de80ab0a52081c24a81088157080c114409586a2018c02d4077852e361c1d9405b881a12fc03b8105015602b4458805b012a155401c40a98502060a04ac67f0176027c16f8b811a923714054889e80b701dc45880ad00720254082840d00b6176433f8417065a373c42a8dca80b702b401c8095002a103406f805b0e26457453180ee80b7037c056809500ee0414206805b05a6373a02dc03908ee373c1e283f900b60a5a06fc8b1015a02ac2e9809500ee041401d8015081a1824306885503060fbc09e40ad8156025401d8015081a0d1c24185991a0e191c01e81a8815722c404a8077020a005420680df095612b405680ab195218a44c2813da8820f3412f40ab802a103403b80df095602b477c838f095a22c404a8105007602ac93b8e510232045c0ed80d70c5a04f48b8916904bd04f62a5944104be406c26387eb078a165433f86970cfa1a72055c015081a01dc06f84ab1df20e3c1c884ad094a22c409c803b097e134c055818d0c46046c09e83db003641bc84e868d010504f61c8834f0d3d02ae0d4862d022602ac230834f0b7a080c1c540ab87b6195c29d80ab09de14743488229047e08aa055d40905f9025603b81390076005420684bf083a354423e9253242202541a3859921920cd430486230ab6468c0d481a30226195c103904b285d0256206925300ee00ec00a80950352184406f92af1df1025620685da80ef00ec00a840d01d2030403b8d5124a6188c8c8877e80ef00ec00a80c1081a01dc954803d068e3f0a03bc03b002a03a403b86230c22166401c803b002a03042068091255603bc25584ad03d901de2cc8015081a01dc1e6813d012901de01d801501d2166420680c109ba043c9d8803901561b84a2080ef03da01dc672801b054a084c04140ab881a135c22693b10b3200e401d801501d20654077860d288202ac1ea4195881a16641f78095822a097a02dc2df032900ee09a8015081a12fc01d805b012a))))) (q (q (q (ReplayFast.packedGroup 6 0x356c052c04d243200b2050ced71cba059c74d40898c26303c6038283001501fe1158004801701940508105069a0c5c05282eb08ea0ff4930880d238e002c044844f00fe4e1c5f981b900f245ac324881501ae071c08e808b01910226914810480ff0c5c05282eb00fe022c044407f862e0294175807f011302240eb829e80ff038c05282eb062e0ff408280a1069a09e403f81c71ac600b41d381991ad1038e05282eb062e0ff423a9261020a02841a6827900fe20348e38803206212d43af8079038e453461b80c880170c5c05282eb08ea4984401903107fa12d4050834d020a038c0058023245209e4874844e81c70c5c05282eb07fa0414050834d0d164e1c03c81331832306c02780e300b904ce0e380a5862e04140529211241200140a683ff0b3a2ccc14f4115a70e03bc604805d07ae129402740a5822a00541e68005270e078c2a980a50b6e365a052c105014a48a463140a5822a0f34082831702660cb40524133822a0f349c38d6309aa373208ac3df0a86045407680050c86078ca1e41158a86041424280a1069a1a2c1b287190fb90296914844e814308b44e280a122660baa050c0a50266041438c801501560c5c2a180a106b102960998115014901fe0829229089e130c195908f00fe3f242d74133800a04cc17580a508ea2c7414f4133800a08b408289c506721b1c1df87cf105e150c0ec83cd01de48240a682d12282490c2478499012e0f6c18b85bf026622220ecc339045a04144e286c70eba0b8c20293fd28aa3f0413080d7002e214c0a6844f228212641728316820b07641758105071a1b742e641d9820a0e34261802b062d02ae07680aa820b1a2408282eb022a434c002401d84da007401c4105898642940828aa52016200440680b5238e2a6c1fe81c706a2279a082c35d214a2acc4f382cd03b22a6c1fe810504c223b21aec35f06ba0d8c344436781ce046a1b1c77105d50d761af835d06c30454002435d86ba0d7e365838d0cfa488c14f435da1a61cac4f3435b8c4616da1a8ca39110203ec9d042c78c4e16da064c0c9259e078c2a18293800a08ac1a841e1838e045a052c0a5224e0baa052c0a505d611d42cd848d0992078441e8aa724522aca052c2eb058e09c4175826514e6068c0f082eb08ea029455240f18f5a1ebc89c875301e20a4c064435184a60d2e077826c8693152c85b822a85d7019417543478a9609b219cc1e513350cde07783da858f00140f2826508ea0b1a191c07901de00e2187c0391a0a097a180c0ef07ad0bde1f3868485cb12f41ad41c9a4c616aa0a3c1471ed1003623481c8800f003400342e186a2122216fc351066d0a561a8833884fb0d442b74039870200e2136c3790071097e1bd803884a7102c01c424386d200e211fc36b007108e61b18038846b0d7c01c423186ba00e2115c565007108362ad80388413157401c41ef86ee00e20f3c563007107561b8803883730dd401c41ad86ce00e20cec373007103de1b7803881ab11fc01c40d3869600e2053c349007101e62438038800b0014032c1df0b4d001606a80d308de109426180050c0a0f6436585ad033a120c36d830f13a61a2c13c80f700ca11143a6875d01e6035c05381b90ae632a466a83471f6e1abc2ae822b035a423c81482df114a01e20dcc3bd259e022c0ea417784f205dc097419d8b5a18d401c800507b2034c365846f01ee019422287c3244905de6a68176828b450436380fb09321f3c4c1811a81a7034c0f780d5098648a436d40f7a44608d2069c0d30dbe169a069c0d50986001407b92291986192406990c50ed6431c1218b2b19f62d4207bc00501aa0b34914901319864abc35082e90656192404592531952193c1ef8b3b20be2cac5a893a9070e12f41d640d5833a06e407b814508ea48cc40080d5041207bc695889319ba197a0dcc0f7028a11d491988032062200406a819d041234ac74888932306197a0cec0f7028a11d4919880d0f6603543b89123145103de06a8005028a28ac5a840d5828a48a426d80d50e02051206ad229028a00141ec81ef08d248cc0328800800b079c002860500ca20040dc820d0d921b6406a865f0202430c3b582310e1e06740f785ad1f5215cc654803927fa098407b4231841a1b6432f800501aa430c3b988690d9248f4104420d800a019440081b909861b6c38791be81ef005c07b41e7800a1d74032c0b500c906e60a290030b5903de0028145038e402c61981ee80cb426c11a400580ca001407b81450e1e06e44e9826d1bee0b9451441b980ca001407b81450e1e041c2a286d9250e07f407581ed087204441308df70caa217451441118cc207f414a843a81ef130c89982cb09be274a032c0650986090c00280650e1e157c5578a6b1689034e3278aae80cb197c0a28475047d001608886ff09e2449437c86d50cbe03dc0a280650d36338c46c800503ce08c413081b9048608e4a0f93b1090a162c106830101a61282121c02b12fe2a6211ccaaf203e2d12032c0d70abe09bc08880f705c20514892865f04722abc5a2846f00c908e6a0f85b113a503de08891250cbe130c0e38c2b01ee035c8c488ca822308e423a84c3038e094c0889165022e197c612912f0336462407c411184a608e426181c708ea044412f915d0485097e0ef84ba84a708e426181c708ea4c2c121c65f047f) (ReplayFast.packedGroup 6 0x16da025c0f501ee0224853804b05a9022607b80f505d2012e0258e6101123b7c28c802f1d921b8411740f798ee03d6012814d1dda359402585e30c3a03d47bb804b2531022604493311ac90226012804b011203dc06085251f4e4bac08e40f781ee066c77380051dca17947748eed1a7200f42a990b31aa2035445f82d501de007207bc089009603dc2da8eec81ef012c01e8d6501ee05649e940f7809635947728e611832306c07b815b253205a40a78e87048e3aea0adc04b02b3013494c414d8c463bb2025c025032e0224764811d042a012c050d30b00150226044818f00490226050814d0112076c0d4414d83160092050c08901420a8c0c5808901420a8c0c78eed01eb3b9c0028de91cc2009c76486111dd215d406e8eeb18d20fac3c5811c81bb144c37389cd17c5028600280a11d3e062c7768623010241bc94c40a183a60092044c18d004901ee05684d880af0774144800a80973a341448eae806b4594005402580f600940448005029a02840ac80e90252148401a80571f620acc07a81e30096300c2858ea880af057c01a802500f6056407485210112001402b80dd217e056c0b086af1d51057e01a815900ae39f4751815f1d7d0586012814d011201ec0ac80e90a42001406e853904ee075485f8693006a015c0ad8e991cde3a1474b8ea71d3a1c342bd850f0dce2ef42d28e47103a085439b92fb0eae3a520adc5f51cf2057c75d403580f60564074814d0112001401280350d720b4c7d880dd86fe320475285f51ded00d603d815901d205340448005004a00d463e8fb1068900d60ac814d004a1aec01a81b901b900d6012807b02b203a40a68c2100690566044800503c60562050c057004a02841194159805a23640ad814d0062009428d8089180a300c74b87771d3e05640f78ea90d7233442b4415981121014002414d9ab21954044c07b00ae178c044814d1aae19d46af8d591aaa05640af88d91aba35a410e820f1ada02546ad414d811201ec012814d0c2a069407486510a42116c0b08167270e083429b80af0dfa088410b868302c9059e304861504561adc354855927a62e0c0274165856a04120b0c025280a13620a6c08900ae4064012814d11b21804998807b1d523a4c6f68eed1dfa06cc771414d8bc601ec7688e931df6053410e820f1dfe02547594089804a18843bb8d6e80f7015c012807b0cea45b44af8d59032635a40ac83cb1ad617a4044800482b334cc6ac80bf1ac901ee0129405038a009403d816102ca1ae42b881591cae3a7c0b3827d03aa3a74017851909261dec3de832f0e1a0e7c1508de482cf009435c8e570ae2178c30a86091d463a942ba816726621c320b3c02518d200bc9988e9c82b300940b081c500f6059435c857102b239840b380050c2a18247328e670aea13649988e5f0a220e74a05881d0ff606d41da81df05cd059e2f785f51cce324c732416582b6474472d4161838a015c80c407b838a015c80c81c502b6015c73980250d7201ec2b88e7880f700940e2815b00ae39cc35c8e6f00f6185464980050bde39fa03dc025038a056c02b8e730d72394c5fe8bfb1cde04e40d486511cfa01ec2fa80050c1239fc2ba863f06ae4b84a0083091ced056e02b815b1cde0594729415b82be056c72b414d80ae221207ac057004a1adc44240dd84561ae419a8004806b00d406e804b27a5037622d80350a424b8468086ad014b013c9e94057804a4ebc012853f1016009414e80570caa02263108d6e80af009404480a501ba0a746018c05250a015a044c0250a7e02249e18d5881bb055401240c98c2e1952050c62f1845022604480250a7e4f0c6a981651ab90226012853f283202940128a150a7e04dc0448107213a262c18c851d0a36077c0eb9169055502260528025142a357c0648d60804b059c01280cd046e0374a2480f51c6e02840ec8651009a04dc07481a900f600842118089271e08b207ac23b019a08dc01280dd2892059c71b80cd004a0374a2481d9020903760b081591cc503260058283019103360b381e9019a03740c981050482053206ec0cd03d2059c06e802d22da38dc08240dd819a07a4012816701ba04a49d9895e81bb45b410e80f4819b059c01281e9019a08740e180dd04360c6c0d581611ce239f42f98095038a39b204ac2890af602520d5ceef1cf63ac4016916d1d1e06ac1448baf101d033610e81c301ba236410d831b032603340b08deb1d1e3ac403681ab05120a32066ce711cda18e4066828903f61cdc3cf81df056107a6107816683873a040b08ef281bb39d40b08eca804b059c75081c31ab239bc0ae8e57043a3a9c0e2829f11b2379410d820f1c8e3a5497d80cd004a2d6c3c8873b01ba10940f4865a853f057472b81c51d0a087475385091d323a8c2bd86e7041e3a5497d8639012a0adc2a891188387300c602816703b2070c1208105038a08dc026938f045a08ee150802c845b06a40308132838b45b401641c383b23a640b393b5038a070c11b895f1d4a23648b6821d1d460fa497d8ea70aea02520ecc1670476083c9da823682cf08b40b381d91ab108b61168ec31d7a0584739422d9d420c0c74b41d9854e47520b3d1d502ce05ac6ae803502c205f47394167a3aa3af40af8d67054e39ea099c2dd0265053624a8104826718b4002410591aa038e152800a8193)) (q (ReplayFast.packedGroup 6 0x34dc001806f031635dc6d380270a2608bc1d4839b03a62dc424e87a70f66200417f805b0026362405f818d00fa04cc6d88d37000601bc08e818b1aee369c0138513045e0e846d68067057e36dc80184d5144d000e03382810026362405f818b1aee016c6a7801b0efa1cfc3bd87490ef21d640c68d37004e04cc6d8807d011e000c0348ba51a8a10949b08db318ba088c6db81571b5d019e0098d89017e062c6bb8da700361dec3a48779067e063469b8027026636c415b806f011e01a4033406f9b6e02fc1d0859d1b5a01ae313800480cf369c0998db100361de419f80131b1202fc0c58d7700b6353c15b86eb0dca1df439f877b0e921d640c68d37004e144c32481d316e2023c001806f00d62e943f887f308de42d43a980c708560f7ca05832b038606ac6d9405b8f16035c00d877d0e7e1dec3de87490ef20cfc3ba87370026362405f818b1aee063469b8027026636c403e86491b4e2dc46d5852f11be06f4047842500ce000c037806b00d2351410c8d9d00b60a049b081891b6613ec62e8db70d5e36ba02dc1fb056e18ec37592812895006e0098d89017e062c6bb818d1a6e009c0998db10a264122009c1331b6203246bb815b002605543c14013813603240998db102da01cc3bc801b012e01c402d938d027e50546c08da9182a0a041258013043233b2039c1331b6203246bb87ff0432353a00dcd451b4e02fc0398285003636a2039c33f02da04cc06480c1011636c46d380bf03a62dc4a0a807300ea0adc37286eb26e61fca04dc1331b6203246bb816d1b4e02fc6ce828909c2002ca0a82a50136351400dc01b1ab9056e0998db11b56056c1ce8dad017e36dc31380da82b703246bb8dab005e04cc6d8857b18d2178c06d41578d5e415a064c133017e065c0648dab0a5e055a064c1331b62369c05f81971a6e14ac2bd80c882af04cc6d88da7017e065c69b806d005241d43a2908d042e05e4a0a4133817e036c30e8db680a702fc6d3819b1a6e01b40b68775211a36dc2da81d1267e36cc09f87330ace36a46c080530496055a03ec1610dc202fc6d38db100fa065c0c5852b1a6e3624036857b03ea36ac064c043042e08846ce907f1a9d01f66d880c91b5e35dc0998d89018236dc0ad85e30bca17c46d98dad00fa05cc334815e82e72dd45b981679816002a0afc0bf16ea369c5b98281050a0a246d48d9d117e0b2c17183c9099e09320adc0c91b5e141c37080bf000a4054313881f03860556838878b0ffe353a099cdb11b6e35dc05f818d1a6e009c06d85e30c4e18446d68db3074215d463440db8b6e02fa064c0c91b6e1abc05f8db70c460b2a064cdb702ce032400280bf1b5a101405684d70dea36c42f380db1b65032605f81d30c4a0fbc05580151b5a482400583f907da17ac9248b18817f363c099815f1b6602fc6d680c91b6217a40ad80048193363c09980bf019236b205fc13302be36cc6c785ef000a06cc3608133017e0554a2640bf8266057c6d98db11b1e17bc05f8d3722da36240998d8f1b4e057c6d981df036a36d410b8d9d02e60a243b341b58a1e1b9c80490148267363c0da8dad017e1b0469b825b087a23649a78132838736b46d78dab06a6072a0dacdaf1b1e06d46d885f3000a36dc30781c3038e35720e1cd8f1b5e36c42f9800521aa35720dacd8f03c6001430d8db6836718546db41ab83fe057e6c7815f0c1619520bcc2891b39059e26a8d5c82bf057c6d641618dea36da0afcd8f02be180432a415f9b1e36c42fa80050c1236da0adc6211b6d05660768004827f35146c4813f1b65054e3088d0881c7002c0718290827705e400540e38276038a0a7c22b04a60c8a0a6cdff039504ee0a78310827304ec09c926300160a440a6814f850a0a0c7a1414d827604e4931800b06220a420a0c0050b66101c48941379f560a147a3403b9c9600ec7ad8f5881571c4c0554131802a0012085c03327a503de26b8dff015903d626c804b080a02b2008c01127a502c636e82b51b91012622a862b000900360cb80f70c46184400680491cce3bc40ae8e7f1eee35aa006c091033606340cb80f70c4e188c308800d0216399c7788f7702ba39fa006c04b07e2072c006803908c2117c229845901a603bc0a98a070162359c2a48d54801b0cac03c80d50fd21f5c00680d718521bf4057404981ee04dc48980f70c4e012c3088623032e06340988f77028203bc07a804907b505065058b1525fa0edc70241378c4e012c3118197031a355c6b38d53091605a40ae8d3d1aba355409b805301ea4dfa085c0f70c4e012c1f886230bc6065c0c6819b0216399472a8e631eee15d42998c5d1ca6192c40e410b81ee188c0cd810b1dde05747bb8e7c82633ddc75c410b8bc6144c2ba85a3103e042c838881d0ff6423407b86270096188c0c681311d1e04fc3ff8e1328523922098c3f10a66155c13385d081ef065c02a8e6b0c4a3bd40ae8e831eee35ba07ac0ef012616f407a814100ba0c3a07ac0790d29015602a802481130fe4201859e80ab012c07a804b011235bc02a87511c31015677d818d1d2615ec0cb8e6b0a2603dc002804b02623bf4314813f26621e1c771873f10da0152098c60d27223bd40ae8e8281ef012c07b83451df617c406d8ef481ef012c07ac19b011304c4062824e80ab144c1ce805480973bb40258e9f01ea) (q (ReplayFast.packedGroup 6 0xd840768133098604bc03b802b0263011405d40778dc203b4099836100ee1762097c0ed026604c409783610b0104be09884c3005604bc2f540ed86c203b2097cfa3140d03b60ac8131028a17ac1a18479088212448d982610bb2152c076812f05de16e20a2c15907be04c4261824f0056160407682530afa12e4196839501ae05f40bb8413028a125a129c131049e130c01592290b01093e0ac876102b21f848e38773258a0b1496780d70116057a126c0af01c6007201ec03d052a0cec294869a818335bc0608d6a849730c483e42438486167a123c0790525090e015820484774e1c02e80d304d908de0e3805480eb3a0c735815d1de901a62f180748037178c03440058bc6006a000c0010009054e0a98004846b0d2400242338bc633ca118c5e306c9053e0a78004845f178c20a400d801a0012005c2f5001505062f181408223044400540ab815600120eec1dd001501462f18050845b0a0473441098bc60422115c26b000907260e4800a82ff0a040bf42238dd2002a110c4190015086e2f184268433178c36f408585020212072c0e50015083e84e800a841b19dc00542038bc6157a0ffc00b0a9a00120fec5a9001507ee182800a830b061400241f580160fbc00241ef8bc613d206cc0d9001507b62b0800a8033006400541e98bc60a0434041df8bc61bc20ecc2810b21075e1b6800a83ab178c8b141d18872002a0e2cfdf0015070e21780048383178c31e41bd8bc60cf20dbc5e3217d06d62f18d3883670a044e241ad8bc60bca0d5c5e30e59064643e800a83170a04633418997ce002a0c1c5e3129505f6138800482f7409c0054179a2ba002a0b9c5e30e8505b60f6800a82cb2cf400241618bc607420afc5df0015056e2f18a3482af002c2f18ece82ab178c27141518bc64eda0a4c5e3242d04fe66e800a826b465c0054133a4220012093d1c10015048e18c800a820f1b6400540ed8e320012071c62300090376310800481b7187c00240cf8c3a0012064c61b0009031e30880048183183c00240bf8c1a001205cc107001502c60fe800a8137178c17440958bc60b2a047cbb517ba02e46564083a1fe002a03ec0ad04bd01d6200853b0ad101ce0e3804a807318c401c407188fa071a037c2a501c501b6292841d1772010a034c5dd0b6e0122023c2af008d019e66e86dd1db9018e0e38fa680bf178c16a405b85020ad202cc58327e5014e0748bb9033d001e0038243047e004c02f8007048608c411f81ad0026016c0098007035a08fc118824300b2004c003823f04860ccc12d8231035a00140f18b6900a5016602c862704b60ccc0298b5d16d1017e5fc82c70479016e2db862700b309ec5c98b9100a710443c04043883a4bac63a4007800e014c02d804300ce0162021c01300860b7c21a81a880b3016c029801300be016427684350305017e02d8053002606a4093852509f2186c19d803727ba0b6202dc053270e018c313805b00bd018e00380630086019e0e38cdc80c7001c083812a80b70ad401d805b000e014c189862700c612ac01d80cf00860164156852901ce48a4346905080c700ec260801300b6010c02c8ccb0a524ca4425829b01ce08a202dc11b0082039c14a405399e6001e029852500b20cec16f8037008211f400385df09aa02c2029c0530a5210cc02c85df00a610cc2948059023a135402d80370161016e294833a80b300f419d40538026330c02180c100a6330c08385450529014e14a82df00124e4a021c03d052900e61838004803700141ee845509aa105200ac2530009004e60e908f0a5a010c19d80d502f6107c029801303224d141e680ed0462005417490ca802b039c6608663115e116c26a80150b6e02cc16c4015826a23640cb810f0092016c23280630d2e36da009c053211e14b4021833b01aa330410b88af01ce05ec20f813504060054009803908c2034c1c583208027135c6608663042e116c09a817d00ba302402782e900b2006c0cb818b255e0ad436e82550d2e004c091401b803618b202cd31500b6095401dc1070569006e09a88d905920fd200ac0530a5a010c847833b01aa135c66088af01ce05ec20f81d5046a006c1ad8014803718543a1401589ae0b4c10b845b026a006c23280630d2e00ec0028135002a083405981b700b245b400785fd0d2e271424a80128037085c22d84630a7632cc00a904b003603ac09a916d0bfa0ad4005916d04aa11cc36e80591b160a246cf401380263d1202dd0370a820bf2029d08f0a5a010c19d80d51982085c0e38fa719ba45b40b2401b816606da009c16d054a002c14482851f25000e05f85b7000302fc00081971a6e06646d8818b1b1215ec0018db51b4e1b9c03681f51b56178c04a8d9d042a1392000c003017e35dc06d8225002636240008db1030a10d40cd86191a6e36bc01380530f7500060098d89017e036c2f18da7000636d46bb85170dce15ec80a80dd103a1784000908d282a0a041428da90036360404181c10c1a36ca00dc2250496054427b8c668027036c2f18da7000636d46bb8517017e063c0c68db11a6e1b9c01380dd2092139c2ba87791b6642ec30686110292194a001c0131b1202fc0c6805b00064b440334003826636c40098d89017e063469b800300de062c6bb801b0efa1cfc289857703b61682033c0131b1202fc0c681331b62) (ReplayFast.packedGroup 6 0x41a4000401d80020f7c20280ad003a482400a84bf03de00840d686a5036e01a41c8816f039d0086000840507be008404980331c3a073c29c90688043000420283df022a302403483010a3a146c944401580020fcc1ff85eb03ca0f4a006c00107fe101c0a081a1080a0f7c0068001002a2c9c869859e802b03bc33480791ec21be400e8471039d00360008203080a068407784c107be02543348079003a1ae43548501022a0c3a001c001080e10141ff83df00f601942cf400180ee019400081c70006018c00a808907fa00340124015800601dc0e38001005a11d400a8cd9095a018c0459233101a471c02580070042314422680c3012e059402d8066802b000c03b81c7027d000e0008475005a48cc40080b500ca0054080891126ca1b3408f809904fe000c3248001005a12dc23a92331006431c37685af1e3614442bc8397027900560008475005a48cc40080b500061924032806b057607ac88e911f024a03fc850809f013a01fc14b8001000619242d7831f102a01dc0e3806507fa238402582b1002a1e84303896680ff000423a802d2466200405a806b0576049404f806504fd01ae000806500d61fa4644827e80d700040168077038e000c3248065102a035c614820f016201ac86f85b880d70004001864900ee071c40a80d7023a022c1fe88e10096005405f8bd2805b01dc0e3800100061924032807f20060ff40168801009602d403583cf102a238406b8015018e00d2035c00100fe12d494880770002071c03f83fd009607fc035802480ff000403283b302fa04cc2ec402d800212d403b81c700024a4409f402381aa10da010c077049d000603b8065048600840008003004619b4016896b048d00b69c38000804719bc001402180ca01dc2cf846d0042071c121817d07a21e4c05040218126022c032807708da0b9c2cf8243016e4b3c080874d264a0aec0e482988003000c011866f0002019403b802302fa0f44301859f095a02e40e385030f260c740128d6f08da0d3c0a9400180ca01dc2cf80030c92110c01182350cda116c3018545216600045c88dcd005a0cb481b81f7014e0c9a000c54500ca01dc2cf80030c92008c11a865d0cda116c0be86030242000413480bd01d603040fb807f08a6029c06984b105fa0e4c01040c180061924032807701120cb485b8dcb02d601ac6c9407f82fa07dc0a280a701a601ac06481230b7a0764094402d80ca01dc2cf80231b9a3774196814f08da173c12b402380ca01dc12140038006008c0328077005a110c2cf81c7048601fc9c391b8800701dc0118065017a000c1e882db04ad00b6073806500ee008c9a482428047008c9c3807700ca008c04481c7009603b423a8003025e132440691c71ade00b41158d5901160aac0dd80c0818f01944888412817f01942dd40238046019405f80cd052d02fe23a8065000604bc44e402380ca01fc01185d90153322405d402380ca000c01180a38766322415540239072008c15d82d70162071203fc07900fe45aa011c003004602a40518301093611d4032812f0992200405a8097023d028e0118003014502a60118003002a028e03286cb0556028c2094023804602fc00a81cb019e000c03b80af00ca04bc05484750992200486d82550cfa1c0c2c780c708ea0194001812f099220143e8880121b648f415d81390cfa200c8638bdf000e44b413f8d990c9a469c62286ef044e0c2c1308287001e02c410040cf80ca000c0978015015201e403f8065018e0194001812f17be45ac066c849044d02fe23a8065000604bc2648801017e4e7c14b40bf80ee0ff403940238046033c06d8077046d008e05f8022818f32242b640bf802a0f7c23a8065000604bc264880d238e0f12054c0650bd62f7c14b402388ea0194001812f0992200486d802301520c040e780970b7e02fc06383fd0766092c38185d90cf608f2063c1d308ea0194001812f21da1322054c00300ca01dc17382730766163c1dd84128047019403b80c7039e0b9c0394003830a05ec37e86ff25121b241298003004602a406380dd01c6037c15d812b039e046c066412b81ce038a08dc185061a05ea06fc0d700ee05f403280df04c2068c0c340e3830a47940bd86fd04a6008c054811b032e08a206fc077098a38a412640dd830a47940bd86fd004602a436a807702fa18fc0c58197025502a60c286d701520694364817d0286070c16b825b019b019403b825e8047061437e86d702f61bfc03580a901ba01dc0e380cc8007061437e86d70daa129c37f817b00ee05f49c3802300d60c4c0d280a901be081400140df80ee05f40c2863f115e037c007814305c2098a011d38700ee01940448253030a1bf436b86ff02f6008c0d3822501524f6412080e302b1097e12b859f099a11b212dc06500ee0b9c802880121b645fc12ac06504b602ea129c18502f60954129425b8146160212ac26102fa0816476830d00ca01dc13a820484a7094c0c291e500ee05f447681e100ca01dc06b8187830e090a129c18523ca01dc108c21103c1093e003831301aa314211ec0790d7907d615e82fa839700540594159847a01ac167414580fe072a099c267052d04be25b84b5076503b603589be8157022c0164077825e130c03b80ed005612440558361076503b603b80ed026604bc1b085d9078607d472780aa80ef)))) (q (q (ReplayFast.packedGroup 6 0x266420b4075879a01ea034c06f04860194037815518e6005425a80692626200c3e68075011613a46118c2102ce01940348c3880eb019425a9291014101be334815500de01d408c91e509e2047499184fd0206031428180810cc209e402d83248103019436782ed036630447698de7074a0e6410540758cd201d48f2819b004901d603280670096001c22d908b018a1b840f0805b05ae3b1c7698c13057205fc3d0810520e208542498e5c80df02e408380a1044607f2032c065052e01660018124808f426c80b80c88087007435f402980b241b403b4023808600a401180951449010e011802a8053090c011c0230dc202bc0148951272900a60548c890ee20b3480188071066200c3e6880121b601a425e807d0136010c00785330f3a4f2c8cc80c104ba126407f80fd013a18dc28483ab07620c7c01488bb0e71008e01186e100dd008e3708047015e01f41218069004601d405d89b704fd01d61218069097a01d48038b21100101d603e86e1015e011c12180690046105c9d287ee80471b8405c80050045011e37084bd008e01d41218069102d01d63708047000a01d4040864d017502063708005008e02ec13f84bd04c2330407380d500d6090c80380c7100901d636684bd00fa1bb442c910d04ae01a493087ef200e119c6608416808f0984023406f812a01ba011c0e700463eec7f6406f84c201bc023c6cd055e011c067812f10a2216c86d87b303ea0074130827902363f341618707017e0be2037c07d04c201bc03a8279144a051433e847b016e019c06e407580de2744365809b212101be00e84bd00fa098404d90d1101a201c3d9883305fe034c0a982bb0b7e052487c815b0012020a020c0410249018605985bb0286030c71d405d824a09fa028c04f014a042c0c04049a21e30d40b580d4807704340954039a61e3932002c149000a147401c845b043e0874109805100ba02bc030866300de0a8401d804880df03a401181f902e50186002803901b50176002803901b60874028800500720ee424f802d24a500ee01d806e804705ac00380228093148c071841d0255001601c802d0426087400280a7010201240a4814701d20774291858500ed01260c68d9a804f071c0538ea8800b00e4109802d007218fc10e8049000a09140378249270e017426b83cd0102029c97e9237004d01760e38074809300e402492970706038c170819d00063fa47f6807f02923e0a024c3830241001622d8049006200e43a88667043e114c20e8421094a12a40718f570cf208ec08b814902660012024c21d010100e6336866f043a1ac4359845b00ba01840a480510fae00e42a7810f02560122030c05d08b61a9c35a821d00c202060a4805080c300c4333405d843a09e435886b31722348461d815d276a319201cc039029901266cd8ddb00fe376201cc16b02c5009e0dc8f891e1e01747118f0f03723e241e6803926b2012401382a1281d00e67878cad195e067c03081691ebd00260c781931e1e152c01c8cad195e0a8409480090102021c711940f05b2023c1ee844d08be02940774129831e064c787854b00720a8409485c7078e388c16c81c7270e009a094c18f03263c3c02e818f054208b46568caf02ce04549d993c305b1023e0b28161004f063c013805d82ba3cba013c4d1097e025c00382a10326063c001854b011e0b646f98239004e017402881691ebe01342088ce1040e18fa02ecf790a1a452c5f1877b0f7a0cc48de85d6806712fc027805d012600cc0af40958136025406991b7025103ce29280f3019a073a0c1c1491b2905f67ac82f11ec5058e0b0800701de07da00dc07904f219a4833884f0412079c19481630df9000600d8000808f011c0004173835e0002002c005000105be444800082d708cc0004165846200020b0c22f000103de07b800081eb03d4000414d829a0002028c05100010426084800082b710c40004159843600020abc21900010556101800082a73a240004151878200020a7c7bf0001052e0f480008293076c000414583be00020a1c671000105060ea8000827f2ccc000413d8296000209cc1c1000104ce0da8000825f3264000412b83560002094c341000104968ec80008247060c000411fa84e000208dc173000104560b0800081e7056c00040ed82ae0002071c1550001037e0a8800081bb20c400040db82920002069cbcf0001033e6258000819b4dac00040c990be0002063c3550001030e9a880008183170400040bf8bda000205bc5510001029e0f180008137079400040958b8a0002044c5c3000101fe2f9800080fb1674000407784a20002039c3e5000101ae1fb800080d30fec000406787fe0002031c4070001017e2fc8000808717ec0004041880a0002016c09b0001007602f8000802b0254000400f8bfe0002006c0730007000c0e380010006003400a840507e60ffc1ef80ad09ae026c03285eb076600b4345800f003a25b494181f1087e1d742df80f3039e035c70e401d803a057a007c001080a03bc05684bf07be003a016c00107fe16e47558296801f024c0078115208a0c3a00ec0010d1602e420280ef015a12fc1ef8113003a01f4191851f00821e2c0218209037a06441068356803b00cc08a401580020ffc0328592801b000420283ff07be0034904801501de00742c990d31231007600e800c8043) (ReplayFast.packedGroup 6 0x201dc26f000100e61328000806f01cc032403380122ce2017c2ff000100b60048a1880530024516402780122882012c00913ad00760a4801d004d00860a48013079a071c012401781d602e408380b102da15140e88110802700a4010805902920004032800900ce026c7b18c9d1efa004c00b8f751be20e5c1d1916d1e7e00b40e6880e805b00cc000402980020194010805900ce012c04d819911b2064c0098f63193a3dd46f88f3f011a0e941cc802d19c600a4017803385820a3c105402f80ca00240098f7502e2085c3c189511f0220ec28a80390cb100b603280010136019c0108199193e149c02584c1007600b408382c100b63daa016c19903260854014c00100ca019c04d8f3f1ec6015c7a840218292019400480010052019c025809b09823d8c64f8f0d0042000403280670136327c260802d054200bc0868367264500be671808502bd00b600080650a4a019c04d84c100a6067c0388113021e50bc0a086f51f0500a6004800100ca0164033809b02923d8c7ba8f0d0a3200bc014802d1e7e067c04584930eea1de43bd908d067e1ef415b82c102020a3c807809902ea0e24862876b0ede33f43a983af066100b600080650012019c04d8f0d1ec606fc00080650012026c03382a11be20e641d285891e1a04b428c831f193a3d8c08084930eea1de485d90c50ed602d43e5880105161b4436990d11ea21fe401585310ca63e0429183e080530194004800100ce026c0a48f0d193e3d8c02584c1004306a47be80e90122044c0878e4d0ffe1de419f817f056d002e0008065013e019c9b2876f0ea64482004c00100ca0254032806700020194014807d0012026c0a4911080131b8408a802102920004014802d0136002c28d85250a4e13cc83282af0172151401b8775211a00f45b380330542002426a8f7b1e1a0df4021813b0361010e026815d1e5900260048f88807b00a47c784d51efd00de014803709aa3dd42498f0c806f3de42498f0e806743ac014402d8dc200b406f8024805b00b4050400b805a1b8403b80b9022a13fc2c4800a805b0194000809b055e033c16b87aa805300a4370810880531b8400e806500020abc05c809b00fa071c25d8efa8043160c0104023803a3e0a00bc0651fce3df2007c4f10cca1bf2002c16b01960582000c001038e008a000c005270e005c00081150b2e003c2428005004612fc01484d5079a08fc8268047005a00cc02c856c8067019436584bd00ce022408f89891fc2055c3ae885108de451c376402d80a20192014c065002e019c000800f005a00a40f380cd0246161c0e78060805b019403380f300c100a60078485000200b40148597000a09b41a5845f0066019436584bd001e12140a89283211221441548496805b114c036826c8053005c000800f090a001425f802908be19ec136896d017203b2000c001002e01641554029897e199c0198841006e0d2c0a5400180ca008c00084d5001e12140028067097e01f468980290d721aa4357907b0ccd00a6032802300ce000426a806100ca008c033800109aa003c242800501de0d2c1958037007a16fc01680650d9612f403e83ab00521f4c3ea87032272215c33d843f01f24424376403d81de0f545788336805b0e1460483d68003001400793b103720f34000400f80ca005c0118067001e019403e89510785003e01e813f01750016032801700460014007802d01ee01142688007065a010a007c0650046001402c801700ce003c26a82ab00fa48a46e8805d065a372c29282de801f01942428023000a005c03384bf09ae001c6e6800f065a01f46ed805d008f2fb40868140801f01945c88dcd065a0f3c5f680490cd6044c01d8e2e800b00f402a804701760194027802309aa0154003807d015a005c03384bf000a152c0f380a7001e2e446ed882f02564a0c05c4005832a408c002925c80ab019402783cd00a3005c20982f70555013e0328067014e060a022c4d5000e3732021cc5100f5005e00b80650046254402c80ba802f4824003933d0e1e12148858127002e06cc130901f088e1e5c13f402980ca218443287cd10660eac02f832b068d008e032805100521a4c01e80230146090a01ec99900c900a6032802900ce00f403e8043027e15b2021c0650d9612f41c3811f029e074c3e780ab02dd00f60288413008a0aaa014c06500a200f403a80ef003a01541ef800700d201e402781b900d601f43658efb008600a4002804904f2110c3cc80bc8053007401486c5012e1a2c93280bc8087019425e807d08ea4c4c800880304c2431c423804280d7019400e83d1062a12d4800868b220901a603280230785013e00e8d6e807b00f4032806b02d6012a01ec0650982014409c8031007a035ca2a875d0ec64a0c3a980b90142022c1d781d302b203140038069083a11f498c804901c2050401686a30d5e013c6b3807f1ad101a6032806b00b900f6032806b023a00f4643805c8063019421284b9065a46e41ca8bf301ae305c7718117023a133c05c8031213e0292028c06502aa01bc03480510232028408e807b01f61b3c06b841b09723e6c040858100ea32f494187e2810301944cc806880a30194034806f00a201d44cc81310b010146032815500de01a403d84b9012612fc14a832d01ea3b8c8dc8395182e133c02880d70cf625b401a407b80ca)) (q (ReplayFast.packedGroup 4 0xa62000c0090002001c08381fb02be083c150821302f5001e0a482d70015000600280a70006000401d90431f7e00347da8137000e063c0c68048801b001400182d7231d00060048005014e000c0fd815f006a0a840c6817909aa0002005c005014e000c12c40058006001461c800d000a003c01c800b13a1003e6dc80058012005408380a70cd207f400281dd041e06240c982bb01ae0894130801e800b002406c8015024e075c083800f0cd215ac00880b903e608440024011814e000c00a835b04124e1c0b58d94800b002400a81fd09fa0364083800f0cd2162c05c854500060344265844900f2112c00280130fce00449814015801a029c00a801b00961b3c0218a6c8037000c61c8015814e00540e38022801b0024053800d038e05ac00e802300360052011c009017212ec0bc401d838e029c02d82d700390086053803b007900760a48e9a8013002400e8021014e12fc261802b009a00a40168013000e011c0129013004e00c426a804e80430104004c0230006008402280c30166002429a40238292008401980a702c2008a019c063006e00ca000c17d0001013e0bb8064809b000493d80648097492400040499a4a019201fc03f00c900260048698803f007c000404793820002022c0090279010e8488000805700ac032403da226) (q (ReplayFast.packedGroup 1 0xba002c261092a002406c801680030084002800908b6000408380b9003207ec00381ed0442063c0c684d502f6004c3c5803f01c9001e004800b026a) (ReplayFast.packedGroup 0 0x8405c80010576029c001800501e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33808 : (runProg 6 (evenMask 217) (s33808,get4 s33808 0) p33808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h20 h22 h63 h64 h76 h78 h79 h84 h87 h90 h94 h102 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have good : Claims4 f s33808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1284 90),(R Z5555 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2066,(R Z6244 u16 16),Z2066,Z2066⟩,⟨Z2867,(R Z7015 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z232 65),(R Z4332 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,Z5713,Z1466,Z1466⟩,⟨(R u107 Z2271 107),Z6434,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7318 u16 16),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z4597,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1656,Z5800,Z1656,Z1656⟩,⟨(R u113 Z2518 113),Z6616,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u63 Z3229 63),(R Z7402 u94 94),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z5465 u22 22) u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1888,(R Z6006 u4 4),Z1888,Z1888⟩,⟨(R u49 Z2700 49),(R Z6796 u4 4),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3517,Z7676,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1353 90),(R Z5575 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6290 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,Z7115,Z2883,Z2883⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z4377 u87 87),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1509,Z5738,Z1509,Z1509⟩,⟨(R u109 Z2320 109),Z6472,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3078 u64 64),(R Z7338 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),Z4656,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5825 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6686 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3311 u127 127),Z7474,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z5484 u22 22) u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1959,Z6064,Z1959,Z1959⟩,⟨(R Z2756 u22 22),(R Z6832 u4 4),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3601,(R (R Z7740 u64 64) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1391,(R Z5664 u102 102),Z1391,Z1391⟩,⟨(R u43 Z2216 43),Z6352,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R Z7171 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),(R Z4416 u87 87),(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨(R u15 Z1575 15),Z5759,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6524,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3101,(R Z7359 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u90 Z926 90),Z4724,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1784,Z5853,Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z6734 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3331,(R Z7577 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z1161,(R Z5504 u22 22),Z1161,Z1161⟩,⟨(R Z2021 u47 47),Z6120,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2789 63),(R (R (R Z6855 u4 4) u64 64) u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩,⟨Z3651,(R Z7770 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3882,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1413,Z5690,Z1413,Z1413⟩,⟨(R u107 Z2239 107),Z6394,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2979 90),(R Z7301 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z492 78),Z4553,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1599,Z5779,Z1599,Z1599⟩,⟨(R u49 Z2491 49),(R Z6566 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,(R Z7381 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u20 Z996 20),(R Z5447 u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1867,(R Z5974 u4 4),Z1867,Z1867⟩,⟨Z2666,(R (R Z6771 u4 4) u16 16),Z2666,Z2666⟩,⟨Z3434,(R Z7652 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1219 20),(R Z5536 u87 87),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2050,Z6180,Z2050,Z2050⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6885 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,⟨Z3688,(R Z7831 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1293,(R (R Z5560 u87 87) u102 102),Z1293,Z1293⟩,⟨Z2080,(R Z6253 u16 16),Z2080,Z2080⟩,⟨Z2871,(R Z7056 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z244,(R Z4348 u22 22),Z244,Z244⟩,⟨Z1471,Z5718,Z1471,Z1471⟩,⟨(R Z2294 u76 76),Z6442,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3033 107),(R (R Z7323 u16 16) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4606,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1660,Z5807,Z1660,Z1660⟩,⟨(R u49 Z2524 49),Z6630,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7425 u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1094 u87 87),(R Z5469 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1898 45),(R Z6014 u4 4),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2714 113),(R Z6808 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3540,(R Z7681 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5581 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2175,Z6300,Z2175,Z2175⟩,⟨Z2887,(R Z7136 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u15 Z318 15),(R Z4386 u87 87),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1515 u94 94),Z5743,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),Z6484,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3083,(R (R Z7342 u16 16) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z819 78),Z4676,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5830 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6698 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3315 u127 127),(R Z7503 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z1147 u94 94),(R Z5489 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨Z2762,(R Z6840 u4 4),Z2762,Z2762⟩,⟨Z3614,Z7746,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,Z5668,Z1395,Z1395⟩,⟨(R u107 Z2226 107),Z6362,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z7183 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z4496,(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨(R u15 Z1580 15),(R Z5764 u102 102),(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6538,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3105,(R (R Z7364 u16 16) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5422 u22 22) u87 87),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u107 Z1818 107),Z5860,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z6742 u4 4),Z2626,Z2626⟩,⟨Z3378,(R Z7601 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z1166,(R Z5523 u87 87),Z1166,Z1166⟩,⟨Z2028,Z6130,Z2028,Z2028⟩,⟨(R u63 Z2801 63),(R (R Z6862 u4 4) u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨Z3656,(R (R Z7786 u64 64) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5696,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u43 Z2243 43),Z6402,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2985 90),(R Z7305 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4560 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),Z5784,(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2505 49),(R Z6578 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3177,(R Z7385 u16 16),Z3177,Z3177⟩⟩,⟨⟨(R u20 Z1004 20),(R Z5451 u22 22),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1875,(R Z5982 u4 4),Z1875,Z1875⟩,⟨(R Z2676 u84 84),(R (R Z6775 u4 4) u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3460,(R (R Z7659 u64 64) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5540 u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2054,Z6194,Z2054,Z2054⟩,⟨Z2844,(R Z6926 u16 16),Z2844,Z2844⟩,⟨Z3712,(R Z7836 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1336 90),(R Z5566 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6261 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2875,(R Z7062 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z281 78),(R Z4352 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1477,Z5723,Z1477,Z1477⟩,⟨(R u45 Z2306 45),Z6454,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u127 127),(R Z7330 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4624 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1670,Z5812,Z1670,Z1670⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3303,Z7445,Z3303,Z3303⟩⟩,⟨⟨Z1127,(R Z5475 u22 22),Z1127,Z1127⟩,⟨(R u109 Z1931 109),(R (R Z6026 u4 4) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R Z6820 u4 4) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3560,(R Z7687 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1362,Z5654,Z1362,Z1362⟩,⟨Z2195,(R Z6316 u94 94),Z2195,Z2195⟩,⟨Z2891,Z7146,Z2891,Z2891⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4400 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5748,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6494,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3091,(R Z7348 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4694,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5838,Z1755,Z1755⟩,⟨Z2575,(R Z6713 u4 4),Z2575,Z2575⟩,⟨Z3321,Z7527,Z3321,Z3321⟩⟩,⟨⟨Z1152,(R Z5494 u22 22),Z1152,Z1152⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨Z2773,(R Z6844 u4 4),Z2773,Z2773⟩,⟨Z3618,Z7755,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1400,Z5675,Z1400,Z1400⟩,⟨(R u107 Z2230 107),Z6372,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2963,(R Z7256 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 Z1585 63),Z5769,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2479,Z6548,Z2479,Z2479⟩,⟨(R u45 Z3124 45),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5426 u22 22) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1837,Z5869,Z1837,Z1837⟩,⟨(R u20 Z2646 20),(R Z6758 u4 4),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3394,Z7637,Z3394,Z3394⟩⟩,⟨⟨Z1173,(R Z5527 u87 87),Z1173,Z1173⟩,⟨Z2038,Z6142,Z2038,Z2038⟩,⟨Z2810,(R Z6870 u4 4),Z2810,Z2810⟩,⟨Z3672,(R (R Z7793 u64 64) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4322 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1431 20),Z5702,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2247 43),Z6412,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R Z7309 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R u12 (R (R Z586 u4 4) u11 11) 12) u16 16),Z4570,(R (R u12 (R (R Z586 u4 4) u11 11) 12) u16 16),(R (R u12 (R (R Z586 u4 4) u11 11) 12) u16 16)⟩,⟨Z1626,(R Z5791 u102 102),Z1626,Z1626⟩,⟨(R u113 Z2509 113),(R Z6588 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3182 u64 64),(R Z7389 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z5456 u22 22) u102 102),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1879,(R Z5989 u4 4),Z1879,Z1879⟩,⟨(R Z2680 u84 84),(R Z6779 u4 4),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3465,Z7664,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R Z5545 u87 87),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2058 8),Z6214,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,Z6976,Z2852,Z2852⟩,⟨Z3719,(R Z7842 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1343 90),(R Z5570 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2102,(R Z6270 u16 16),Z2102,Z2102⟩,⟨Z2879,(R (R Z7067 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R Z4362 u22 22),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1503,(R Z5728 u102 102),Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z6464,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3073 u64 64),(R (R Z7334 u16 16) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4638 u102 102),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R Z1674 u94 94),(R Z5820 u102 102),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3307,(R Z7457 u94 94),Z3307,Z3307⟩⟩,⟨⟨Z1134,(R Z5479 u22 22),Z1134,Z1134⟩,⟨Z1950,Z6050,Z1950,Z1950⟩,⟨Z2737,(R Z6825 u4 4),Z2737,Z2737⟩,⟨Z3579,(R Z7729 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1385 u11 11),Z5659,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2204 u110 110),Z6340,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u49 Z2902 49),(R Z7157 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4408 u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5755,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),Z6510,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3096,(R Z7355 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4704,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1779 u102 102),Z5845,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2602 113),(R Z6725 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,(R (R Z7538 u64 64) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1157,(R Z5499 u22 22),Z1157,Z1157⟩,⟨Z2008,(R Z6108 u16 16),Z2008,Z2008⟩,⟨(R Z2783 u102 102),(R (R Z6849 u4 4) u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3635,Z7763,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,(R Z5683 u102 102),Z1409,Z1409⟩,⟨(R u107 Z2235 107),Z6384,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2972 u26 26),(R Z7296 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u12 Z463 12),Z4536,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u15 Z1589 15),Z5774,(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R Z2483 u110 110),Z6556,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u109 Z3141 109),(R Z7374 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u20 Z990 20),(R Z5443 u22 22),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1862 u4 4),(R Z5962 u4 4),(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨Z2659,(R (R Z6767 u4 4) u16 16),Z2659,Z2659⟩,⟨Z3417,Z7646,Z3417,Z3417⟩⟩,⟨⟨(R u8 Z1209 8),(R Z5532 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2046,Z6160,Z2046,Z2046⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z6877 u4 4) u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,⟨Z3679,(R Z7811 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4326 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1443 90),(R Z5709 u102 102),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6422,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2993,(R Z7314 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R (R u12 (R (R Z590 u4 4) u11 11) 12) u16 16),Z4580,(R (R u12 (R (R Z590 u4 4) u11 11) 12) u16 16),(R (R u12 (R (R Z590 u4 4) u11 11) 12) u16 16)⟩,⟨(R Z1647 u64 64),Z5796,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7393 u16 16),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z1076,(R Z5460 u22 22),Z1076,Z1076⟩,⟨Z1884,(R (R Z5996 u4 4) u94 94),Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R Z6787 u4 4),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3493,(R Z7672 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z1278 u26 26),(R Z5549 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2062 8),(R Z6236 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2861 u64 64),Z6995,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3737,(R Z7848 u64 64),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1286 90),(R Z5556 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2067 8),(R Z6246 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,(R Z7036 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4338 u22 22) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1467,Z5714,Z1467,Z1467⟩,⟨(R u107 Z2273 107),Z6436,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7319 u16 16) u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4599,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1657,Z5803,Z1657,Z1657⟩,⟨(R u113 Z2521 113),Z6620,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7403,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z5466 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1889,(R Z6008 u4 4),Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R Z6800 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3521,(R Z7677 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5577 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2884,(R Z7117 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u8 Z310 8),(R Z4379 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1510,Z5739,Z1510,Z1510⟩,⟨(R u109 Z2321 109),Z6476,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3079,(R Z7339 u16 16),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z4660,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5826 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6688 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3312 u127 127),Z7475,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨Z1144,(R (R Z5485 u22 22) u102 102),Z1144,Z1144⟩,⟨Z1960,(R Z6066 u94 94),Z1960,Z1960⟩,⟨(R Z2757 u22 22),(R Z6833 u4 4),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3602,Z7742,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1392,Z5665,Z1392,Z1392⟩,⟨(R u43 Z2217 43),Z6354,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R Z7172 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z4480,(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨(R u63 Z1576 63),(R Z5761 u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2435,(R Z6532 u64 64),Z2435,Z2435⟩,⟨Z3102,(R Z7360 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z5419 u22 22) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1789 43),Z5854,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z6736 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3339,(R Z7587 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1162,(R Z5506 u22 22),Z1162,Z1162⟩,⟨(R Z2022 u47 47),Z6122,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 Z2795 63),(R Z6856 u4 4),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3652,(R (R Z7775 u64 64) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3883,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1418 20),Z5693,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u107 Z2240 107),Z6396,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2982 90),(R Z7302 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4555,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5780,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2492 49),(R Z6568 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3165,(R (R Z7382 u16 16) u64 64),Z3165,Z3165⟩⟩,⟨⟨(R u20 Z998 20),(R Z5448 u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1870,(R Z5976 u4 4),Z1870,Z1870⟩,⟨Z2668,(R (R Z6772 u4 4) u16 16),Z2668,Z2668⟩,⟨Z3436,(R Z7654 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u20 (R u8 Z1220 8) 20),(R Z5537 u87 87),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2051,Z6182,Z2051,Z2051⟩,⟨Z2840,Z6891,Z2840,Z2840⟩,⟨Z3707,(R Z7832 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1299,(R (R Z5561 u87 87) u102 102),Z1299,Z1299⟩,⟨Z2081,(R Z6256 u16 16),Z2081,Z2081⟩,⟨Z2872,(R (R Z7059 u16 16) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z247,(R Z4349 u22 22),Z247,Z247⟩,⟨Z1473,Z5719,Z1473,Z1473⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),(R Z7324 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4607,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1661,Z5808,Z1661,Z1661⟩,⟨(R u49 Z2525 49),Z6634,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7426,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z1122,(R Z5470 u22 22),Z1122,Z1122⟩,⟨(R u45 Z1899 45),(R Z6016 u4 4),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2718 113),(R Z6810 u4 4),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3553,Z7682,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5582 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2176,Z6304,Z2176,Z2176⟩,⟨Z2888,(R Z7141 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z320 15),(R Z4388 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1516 u94 94),Z5744,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),Z6486,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3085,(R (R Z7344 u16 16) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4680,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨Z1731,(R Z5832 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z6700 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3316,Z7504,Z3316,Z3316⟩⟩,⟨⟨Z1149,(R Z5490 u22 22),Z1149,Z1149⟩,⟨Z1964,Z6078,Z1964,Z1964⟩,⟨Z2764,(R Z6841 u4 4),Z2764,Z2764⟩,⟨Z3615,(R Z7747 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1397,Z5669,Z1397,Z1397⟩,⟨(R u107 Z2227 107),Z6364,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,(R Z7186 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z406,Z4498,Z406,Z406⟩,⟨(R u63 Z1581 63),(R Z5765 u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6540,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7365 u16 16) u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z962,(R (R (R Z5423 u22 22) u87 87) u102 102),Z962,Z962⟩,⟨(R u107 Z1819 107),Z5863,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z6743 u4 4),Z2628,Z2628⟩,⟨Z3380,(R (R Z7604 u64 64) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z1167,(R (R Z5524 u87 87) u102 102),Z1167,Z1167⟩,⟨Z2032,Z6132,Z2032,Z2032⟩,⟨(R u63 Z2802 63),(R Z6863 u4 4),(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨Z3665,(R Z7787 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4313 u22 22) u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u20 Z1422 20),Z5698,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u43 Z2244 43),Z6404,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,(R (R Z7306 u16 16) u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z554 107),Z4561,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5786,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2506 113),(R Z6582 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3178,(R Z7386 u16 16),Z3178,Z3178⟩⟩,⟨⟨(R u20 Z1007 20),(R Z5452 u22 22),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1876,(R Z5984 u4 4),Z1876,Z1876⟩,⟨(R Z2677 u84 84),(R (R Z6776 u4 4) u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3462,Z7661,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5542 u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2055,(R Z6198 u94 94),Z2055,Z2055⟩,⟨Z2846,(R Z6927 u16 16),Z2846,Z2846⟩,⟨Z3713,Z7837,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1337 90),(R Z5567 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6262 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2876,(R Z7063 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z290 78),(R Z4354 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1489,(R Z5725 u102 102),Z1489,Z1489⟩,⟨(R u45 Z2307 45),Z6456,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3052,(R (R Z7331 u16 16) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z708 78),(R Z4630 u102 102),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1671,Z5814,Z1671,Z1671⟩,⟨(R u49 Z2529 49),Z6658,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,Z7449,Z3304,Z3304⟩⟩,⟨⟨Z1128,(R Z5476 u22 22),Z1128,Z1128⟩,⟨(R u109 Z1936 109),(R (R Z6028 u4 4) u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R Z6822 u4 4),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1365,(R Z5655 u102 102),Z1365,Z1365⟩,⟨Z2201,Z6320,Z2201,Z2201⟩,⟨Z2892,Z7149,Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4401 u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5750,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,(R (R Z7352 u16 16) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4696,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5839,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R (R Z6715 u4 4) u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3322,Z7528,Z3322,Z3322⟩⟩,⟨⟨Z1153,(R Z5495 u22 22),Z1153,Z1153⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨Z2775,(R Z6845 u4 4),Z2775,Z2775⟩,⟨Z3619,Z7756,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5677,Z1401,Z1401⟩,⟨(R u107 Z2232 107),Z6374,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2968 u26 26),(R Z7293 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4524 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u15 Z1586 15),Z5770,(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨Z2480,Z6550,Z2480,Z2480⟩,⟨(R u45 Z3125 45),(R Z7370 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5427 u22 22) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1849,(R Z5954 u4 4),Z1849,Z1849⟩,⟨(R u20 Z2647 20),(R (R Z6764 u4 4) u16 16),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3395,(R Z7642 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1201,(R Z5528 u87 87),Z1201,Z1201⟩,⟨Z2041,Z6148,Z2041,Z2041⟩,⟨Z2816,(R Z6871 u4 4),Z2816,Z2816⟩,⟨Z3674,(R (R Z7795 u64 64) u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4323 u22 22),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u12 Z1432 12),Z5703,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 Z2248 43),(R Z6414 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2990 90),(R Z7310 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R u12 (R (R Z587 u4 4) u11 11) 12) u16 16),Z4572,(R (R u12 (R (R Z587 u4 4) u11 11) 12) u16 16),(R (R u12 (R (R Z587 u4 4) u11 11) 12) u16 16)⟩,⟨Z1627,(R Z5792 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2510 113),(R Z6594 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3184 u64 64),(R Z7390 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z5457 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1881,(R Z5990 u4 4),Z1881,Z1881⟩,⟨Z2681,(R Z6780 u4 4),Z2681,Z2681⟩,⟨Z3467,(R Z7666 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1254,(R Z5546 u87 87),Z1254,Z1254⟩,⟨(R u8 Z2059 8),Z6218,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,(R Z6981 u64 64),Z2853,Z2853⟩,⟨Z3724,Z7843,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1347 90),(R Z5572 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6272 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2880,Z7108,Z2880,Z2880⟩⟩,⟨⟨(R u8 Z303 8),(R Z4373 u87 87),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1505,(R Z5729 u102 102),Z1505,Z1505⟩,⟨(R u45 Z2311 45),Z6466,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),(R Z7335 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4640 u102 102),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R Z1675 u94 94),(R Z5821 u102 102),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3308,(R (R Z7460 u64 64) u94 94),Z3308,Z3308⟩⟩,⟨⟨Z1137,(R (R Z5481 u22 22) u102 102),Z1137,Z1137⟩,⟨Z1953,Z6054,Z1953,Z1953⟩,⟨Z2745,(R (R Z6828 u4 4) u64 64),Z2745,Z2745⟩,⟨Z3591,(R Z7733 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1388,Z5660,Z1388,Z1388⟩,⟨(R Z2206 u110 110),(R Z6346 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u49 Z2911 49),Z7160,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4409 u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1572,Z5756,Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z6514,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3098,(R Z7356 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4710,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1780 u102 102),Z5847,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z6730 u4 4) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3326,Z7541,Z3326,Z3326⟩⟩,⟨⟨Z1158,(R Z5500 u22 22),Z1158,Z1158⟩,⟨(R Z2017 u47 47),Z6112,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2784 u102 102),(R (R Z6850 u4 4) u94 94),(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3637,(R Z7765 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1410,(R Z5684 u102 102),Z1410,Z1410⟩,⟨(R u107 Z2236 107),Z6386,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2973,(R Z7297 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z474 12),Z4540,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u63 Z1590 63),Z5775,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R Z2484 u110 110),Z6558,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u109 Z3150 109),(R Z7375 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u20 Z991 20),(R Z5444 u22 22),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1863 u4 4),(R (R Z5968 u4 4) u16 16),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨Z2660,(R (R Z6768 u4 4) u16 16),Z2660,Z2660⟩,⟨Z3418,Z7648,Z3418,Z3418⟩⟩,⟨⟨Z1210,(R Z5533 u87 87),Z1210,Z1210⟩,⟨Z2047,Z6162,Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R (R Z6880 u4 4) u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3680,(R Z7814 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4327 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1446,Z5710,Z1446,Z1446⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6426,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2999,(R Z7315 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R (R Z1648 u16 16) u64 64),Z5797,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6604,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7394 u16 16) u64 64),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z1077,(R Z5461 u22 22),Z1077,Z1077⟩,⟨Z1885,(R Z6000 u4 4),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z6788 u4 4),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3495,Z7673,Z3495,Z3495⟩⟩,⟨⟨(R Z1279 u26 26),(R Z5552 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2063,(R Z6238 u16 16),Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R Z7000 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z3738,(R Z7850 u64 64),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1287 90),(R Z5557 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2068 8),(R Z6248 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,(R Z7054 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4340 u22 22) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1468,Z5715,Z1468,Z1468⟩,⟨(R u107 Z2274 107),Z6438,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7320 u16 16),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4604,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1658,Z5804,Z1658,Z1658⟩,⟨Z2522,Z6624,Z2522,Z2522⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7407,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5467 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R Z6010 u4 4),Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R Z6801 u4 4),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3522,Z7678,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5578 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2155,Z6296,Z2155,Z2155⟩,⟨Z2885,(R Z7128 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z315 15),(R Z4380 u87 87),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1513 u94 94),Z5740,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),Z6478,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R Z7340 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),Z4664,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5828 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3313 u127 127),Z7476,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R Z1145 u94 94),(R (R Z5486 u22 22) u102 102),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1961,Z6070,Z1961,Z1961⟩,⟨(R Z2759 u22 22),(R Z6834 u4 4),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3603,Z7744,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1393,Z5666,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z6356,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R Z7174 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4484 u102 102),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u15 Z1578 15),(R Z5762 u102 102),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6534 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3103,(R (R Z7361 u16 16) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5420 u22 22) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1807,Z5857,Z1807,Z1807⟩,⟨(R u113 Z2616 113),(R Z6738 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3372,Z7589,Z3372,Z3372⟩⟩,⟨⟨Z1163,(R Z5521 u87 87),Z1163,Z1163⟩,⟨Z2025,Z6124,Z2025,Z2025⟩,⟨(R u63 Z2796 63),(R Z6857 u4 4),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3653,(R (R Z7781 u64 64) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3884,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u12 Z1419 12),Z5694,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2241 107),(R Z6398 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2983,(R Z7303 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u78 Z503 78),Z4556,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5781,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2494 49),(R Z6572 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3167,(R Z7383 u16 16),Z3167,Z3167⟩⟩,⟨⟨(R u20 Z1000 20),(R Z5449 u22 22),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1873,(R Z5978 u4 4),Z1873,Z1873⟩,⟨Z2671,(R (R Z6773 u4 4) u16 16),Z2671,Z2671⟩,⟨Z3437,(R Z7655 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u8 Z1221 8),(R Z5538 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2052,Z6186,Z2052,Z2052⟩,⟨Z2841,(R Z6920 u16 16),Z2841,Z2841⟩,⟨Z3708,Z7833,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1306,(R (R Z5563 u87 87) u102 102),Z1306,Z1306⟩,⟨Z2083,(R (R Z6258 u16 16) u94 94),Z2083,Z2083⟩,⟨Z2873,(R Z7060 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z251 8),(R Z4350 u22 22),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1474,Z5721,Z1474,Z1474⟩,⟨(R u45 Z2300 45),Z6450,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R Z7326 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z698 78),Z4612,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1668,Z5809,Z1668,Z1668⟩,⟨(R u49 Z2526 49),Z6638,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3301,Z7428,Z3301,Z3301⟩⟩,⟨⟨Z1124,(R Z5471 u22 22),Z1124,Z1124⟩,⟨Z1913,(R Z6020 u4 4),Z1913,Z1913⟩,⟨(R u113 Z2719 113),(R Z6812 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3557,(R Z7684 u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R Z5584 u87 87),Z1360,Z1360⟩,⟨Z2177,Z6308,Z2177,Z2177⟩,⟨Z2889,(R Z7142 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z4392 u87 87) u102 102),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1517 u94 94),Z5745,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6490 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3087,(R Z7345 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4684,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R Z5833 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R Z6708 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,Z7506,Z3317,Z3317⟩⟩,⟨⟨Z1150,(R Z5491 u22 22),Z1150,Z1150⟩,⟨Z1965,Z6082,Z1965,Z1965⟩,⟨Z2769,(R Z6842 u4 4),Z2769,Z2769⟩,⟨Z3616,(R Z7753 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1398,Z5670,Z1398,Z1398⟩,⟨(R u107 Z2228 107),(R Z6366 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,Z7232,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),Z4500,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1582 15) 63),(R Z5766 u102 102),(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6542,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R u45 Z3115 45),(R (R Z7366 u16 16) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z982,(R (R Z5424 u22 22) u87 87),Z982,Z982⟩,⟨(R u107 Z1827 107),Z5864,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,(R (R Z6747 u4 4) u64 64),Z2633,Z2633⟩,⟨Z3392,(R Z7611 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1168,(R Z5525 u87 87),Z1168,Z1168⟩,⟨Z2034,(R Z6134 u94 94),Z2034,Z2034⟩,⟨(R u63 Z2804 63),(R (R Z6868 u4 4) u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨Z3668,(R (R Z7790 u64 64) u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4314 u22 22) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u12 Z1423 12),Z5699,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 Z2245 43),Z6406,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2987 90),(R Z7307 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z558 107),Z4564,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5789 u102 102),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2507 113),(R Z6584 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3179 u64 64),(R (R Z7387 u16 16) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1042,(R Z5454 u22 22),Z1042,Z1042⟩,⟨Z1877,(R Z5986 u4 4),Z1877,Z1877⟩,⟨(R Z2678 u84 84),(R (R Z6777 u4 4) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3463,Z7662,Z3463,Z3463⟩⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R (R Z5543 u87 87) u102 102),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2056 8),Z6204,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2847,(R (R Z6931 u16 16) u64 64),Z2847,Z2847⟩,⟨Z3715,(R Z7839 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1341 90),(R Z5568 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6264 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2877,(R Z7064 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4357 u22 22),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1490,(R Z5726 u102 102),Z1490,Z1490⟩,⟨(R u45 Z2308 45),(R Z6458 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3061,(R Z7332 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4632 u102 102),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1672 u94 94),(R Z5818 u102 102),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2530 49),Z6666,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3305,Z7450,Z3305,Z3305⟩⟩,⟨⟨Z1131,(R Z5477 u22 22),Z1131,Z1131⟩,⟨(R Z1939 u102 102),Z6032,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,(R Z6823 u4 4),Z2731,Z2731⟩,⟨Z3575,(R (R Z7704 u64 64) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1371,Z5657,Z1371,Z1371⟩,⟨(R Z2202 u110 110),Z6332,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2893,(R Z7151 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4403 u87 87),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5753 u102 102),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),Z6504,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3094,(R (R Z7353 u16 16) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4698,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z5843,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z6719 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3323,(R Z7534 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z1155,(R Z5496 u22 22),Z1155,Z1155⟩,⟨Z1996,(R Z6098 u64 64),Z1996,Z1996⟩,⟨Z2778,(R Z6846 u4 4),Z2778,Z2778⟩,⟨Z3620,(R Z7758 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,(R Z5681 u102 102),Z1407,Z1407⟩,⟨(R u107 Z2233 107),Z6378,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u26 26),(R Z7294 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z455,Z4528,Z455,Z455⟩,⟨(R u63 Z1587 63),Z5771,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2481,Z6552,Z2481,Z2481⟩,⟨(R u109 Z3137 109),(R Z7371 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5428 u22 22) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1858,(R Z5956 u4 4),Z1858,Z1858⟩,⟨(R u20 Z2648 20),(R (R Z6765 u4 4) u16 16),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3399,Z7644,Z3399,Z3399⟩⟩,⟨⟨(R u20 Z1206 20),(R Z5529 u87 87),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2043,Z6150,Z2043,Z2043⟩,⟨Z2819,(R Z6872 u4 4),Z2819,Z2819⟩,⟨Z3675,Z7803,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4324 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5705,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6418,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u90 Z2991 90),(R (R Z7311 u16 16) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),Z4574,(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨Z1630,(R Z5793 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2511 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3195,(R (R Z7391 u16 16) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z1065 u22 22),(R Z5458 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1882,(R Z5992 u4 4),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z6781 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3488,Z7667,Z3488,Z3488⟩⟩,⟨⟨(R Z1275 u26 26),(R Z5547 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,Z6226,Z2060,Z2060⟩,⟨Z2856,(R Z6992 u94 94),Z2856,Z2856⟩,⟨Z3733,(R Z7845 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1348 90),(R Z5573 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2881,Z7110,Z2881,Z2881⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R Z4375 u87 87),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1506,(R Z5730 u102 102),Z1506,Z1506⟩,⟨(R (R u45 Z2312 45) u47 47),Z6469,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3076,(R Z7336 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4644 u102 102),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1677 u94 94),(R Z5823 u102 102),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3309,Z7462,Z3309,Z3309⟩⟩,⟨⟨Z1140,(R (R Z5482 u22 22) u102 102),Z1140,Z1140⟩,⟨Z1955,Z6058,Z1955,Z1955⟩,⟨Z2748,(R Z6829 u4 4),Z2748,Z2748⟩,⟨Z3595,(R Z7735 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨(R u43 Z2212 43),(R Z6348 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z7167,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4412 u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1573,Z5757,Z1573,Z1573⟩,⟨(R u45 Z2337 45),Z6516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3099,(R Z7357 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z883,Z4712,Z883,Z883⟩,⟨Z1781,Z5848,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R (R Z6732 u4 4) u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3327,Z7552,Z3327,Z3327⟩⟩,⟨⟨Z1159,(R Z5501 u22 22),Z1159,Z1159⟩,⟨(R Z2018 u47 47),Z6116,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2786 u102 102),(R (R Z6851 u4 4) u94 94),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3639,(R Z7767 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3880,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1411,(R Z5685 u102 102),Z1411,Z1411⟩,⟨(R u107 Z2237 107),Z6388,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2976 90),(R Z7299 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4544,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u63 (R u15 Z1591 15) 63),Z5776,(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R Z2485 u110 110),Z6560,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u109 Z3151 109),(R (R Z7376 u16 16) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u20 Z993 20),(R Z5445 u22 22),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1864,(R Z5970 u4 4),Z1864,Z1864⟩,⟨Z2662,(R (R Z6769 u4 4) u16 16),Z2662,Z2662⟩,⟨Z3432,Z7649,Z3432,Z3432⟩⟩,⟨⟨(R u8 Z1211 8),(R (R Z5534 u87 87) u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2048,(R Z6166 u64 64),Z2048,Z2048⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z6882 u4 4) u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,⟨Z3683,(R Z7822 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4328 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1452 90),Z5711,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2269 107),Z6430,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7316 u16 16),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4592 u102 102),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5798,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7396 u16 16) u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1078,(R Z5462 u22 22),Z1078,Z1078⟩,⟨Z1886,(R Z6002 u4 4),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R (R Z6792 u4 4) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3496,Z7674,Z3496,Z3496⟩⟩,⟨⟨(R u90 Z1281 90),(R Z5553 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2064 8),(R Z6240 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),(R Z7005 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3741,(R Z7851 u64 64),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1290 90),(R (R Z5559 u87 87) u102 102),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u8 Z2069 8),(R Z6252 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,(R Z7055 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),(R Z4346 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1469,(R Z5717 u102 102),Z1469,Z1469⟩,⟨(R u107 Z2276 107),Z6440,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),(R Z7321 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4605,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1659,Z5805,Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R Z6628 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7408,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1093,(R Z5468 u22 22),Z1093,Z1093⟩,⟨(R u45 Z1892 45),(R Z6012 u4 4),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R (R Z6805 u4 4) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3525,Z7679,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5579 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2172,Z6298,Z2172,Z2172⟩,⟨Z2886,Z7131,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z317 15),(R Z4384 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1514 u94 94),Z5741,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),Z6480,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,(R Z7341 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u47 47),Z4668,(R (R u15 (R Z750 u11 11) 15) u47 47),(R (R u15 (R Z750 u11 11) 15) u47 47)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5829 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6694,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3314 u127 127),Z7483,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z1146 u94 94),(R Z5488 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨(R Z2760 u22 22),(R (R Z6839 u4 4) u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3613,Z7745,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1394,Z5667,Z1394,Z1394⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),Z6358,(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,⟨Z2942,(R Z7176 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z4494,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨(R u63 Z1579 63),(R Z5763 u102 102),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6536 u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3104,(R (R Z7362 u16 16) u94 94),Z3104,Z3104⟩⟩,⟨⟨Z936,(R (R Z5421 u22 22) u87 87),Z936,Z936⟩,⟨(R u107 Z1815 107),Z5858,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R (R Z6739 u4 4) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3375,(R Z7596 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1164,(R Z5522 u87 87),Z1164,Z1164⟩,⟨Z2026,Z6126,Z2026,Z2026⟩,⟨Z2797,(R Z6858 u4 4),Z2797,Z2797⟩,⟨Z3654,(R Z7783 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1420,Z5695,Z1420,Z1420⟩,⟨Z2242,(R Z6400 u64 64),Z2242,Z2242⟩,⟨Z2984,(R Z7304 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4558 u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1621 u79 79) u127 127),Z5783,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2499 49),(R Z6574 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3176,(R Z7384 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5450 u22 22),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1874,(R Z5980 u4 4),Z1874,Z1874⟩,⟨Z2675,(R (R Z6774 u4 4) u16 16),Z2675,Z2675⟩,⟨Z3439,(R Z7656 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z1242,(R Z5539 u87 87),Z1242,Z1242⟩,⟨(R u8 Z2053 8),Z6188,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2843,(R Z6924 u16 16),Z2843,Z2843⟩,⟨Z3710,Z7834,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1335 90),(R (R Z5564 u87 87) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2092,(R (R Z6260 u16 16) u94 94),Z2092,Z2092⟩,⟨Z2874,(R Z7061 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4351 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1475,Z5722,Z1475,Z1475⟩,⟨(R u45 Z2301 45),Z6452,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3045 107),(R Z7327 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z699 78),Z4616,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1669,Z5811,Z1669,Z1669⟩,⟨(R u49 Z2527 49),Z6646,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3302,(R Z7433 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z1125,(R (R Z5473 u22 22) u102 102),Z1125,Z1125⟩,⟨(R u109 Z1930 109),(R Z6022 u4 4),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z6819 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3559,(R Z7686 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1361,Z5653,Z1361,Z1361⟩,⟨Z2178,Z6312,Z2178,Z2178⟩,⟨Z2890,(R (R Z7144 u64 64) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4396 u87 87),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1523,Z5747,Z1523,Z1523⟩,⟨(R u109 Z2327 109),(R Z6492 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3089,(R Z7347 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4688,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R Z5835 u102 102),Z1754,Z1754⟩,⟨Z2574,(R Z6712 u64 64),Z2574,Z2574⟩,⟨Z3318,(R Z7511 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1151,(R Z5492 u22 22),Z1151,Z1151⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨Z2771,(R Z6843 u4 4),Z2771,Z2771⟩,⟨Z3617,Z7754,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1399,Z5673,Z1399,Z1399⟩,⟨(R u107 Z2229 107),(R Z6368 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2960,(R Z7237 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u1 Z423 1),Z4516,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u15 Z1584 15),Z5768,(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨Z2478,Z6546,Z2478,Z2478⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7368 u16 16) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5425 u22 22) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u107 Z1828 107),Z5866,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R Z6754 u4 4),Z2645,Z2645⟩,⟨Z3393,(R Z7626 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z1172,(R Z5526 u87 87),Z1172,Z1172⟩,⟨Z2035,Z6140,Z2035,Z2035⟩,⟨(R u63 Z2807 63),(R Z6869 u4 4),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3671,(R Z7791 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4321 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5700,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6410,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u90 Z2988 90),(R Z7308 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4568,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1625,(R Z5790 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z6586 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3181 u64 64),(R Z7388 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1056,(R Z5455 u22 22),Z1056,Z1056⟩,⟨Z1878,(R Z5988 u4 4),Z1878,Z1878⟩,⟨(R Z2679 u84 84),(R (R (R Z6778 u4 4) u16 16) u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3464,Z7663,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5544 u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2057,Z6210,Z2057,Z2057⟩,⟨Z2850,Z6972,Z2850,Z2850⟩,⟨Z3716,(R Z7841 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1342 90),(R Z5569 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6266 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2878,(R Z7065 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z300,(R Z4359 u22 22),Z300,Z300⟩,⟨Z1492,(R Z5727 u102 102),Z1492,Z1492⟩,⟨(R u45 Z2309 45),(R Z6460 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,(R Z7333 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4636 u102 102),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R Z1673 u94 94),(R Z5819 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2531 49),(R Z6670 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3306,(R Z7456 u94 94),Z3306,Z3306⟩⟩,⟨⟨Z1133,(R Z5478 u22 22),Z1133,Z1133⟩,⟨Z1949,Z6046,Z1949,Z1949⟩,⟨Z2734,(R Z6824 u4 4),Z2734,Z2734⟩,⟨Z3578,(R Z7711 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1383 u11 11),Z5658,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2203 u110 110),Z6336,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2895 49),Z7152,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4404 u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5754,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2332 45),Z6506,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3095,(R Z7354 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4700,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1778 u102 102),Z5844,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6721 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3324,(R Z7535 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1156,(R Z5497 u22 22),Z1156,Z1156⟩,⟨Z2006,Z6102,Z2006,Z2006⟩,⟨(R Z2781 u102 102),(R (R Z6847 u4 4) u64 64),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3632,(R Z7762 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1408,(R Z5682 u102 102),Z1408,Z1408⟩,⟨(R u107 Z2234 107),Z6382,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2971 u26 26),(R Z7295 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R u63 (R u15 Z1588 15) 63),Z5772,(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨(R Z2482 u110 110),Z6554,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u109 Z3139 109),(R Z7372 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5429 u22 22) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1859 u4 4),(R Z5960 u4 4),(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨Z2649,(R (R Z6766 u4 4) u16 16),Z2649,Z2649⟩,⟨Z3412,Z7645,Z3412,Z3412⟩⟩,⟨⟨(R u20 (R u8 Z1207 8) 20),(R Z5530 u87 87),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2044,Z6152,Z2044,Z2044⟩,⟨(R Z2834 u127 127),(R (R Z6873 u4 4) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3677,(R Z7807 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4325 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1440 90),Z5708,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2250 43),Z6420,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2992 90),(R Z7313 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u12 (R (R Z589 u4 4) u11 11) 12),Z4576,(R u12 (R (R Z589 u4 4) u11 11) 12),(R u12 (R (R Z589 u4 4) u11 11) 12)⟩,⟨Z1636,(R Z5794 u102 102),Z1636,Z1636⟩,⟨(R u113 Z2512 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3205 u110 110),(R Z7392 u16 16),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z1067 u22 22),(R Z5459 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1883,(R (R Z5994 u4 4) u94 94),Z1883,Z1883⟩,⟨(R u49 Z2686 49),(R Z6783 u4 4),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3491,Z7669,Z3491,Z3491⟩⟩,⟨⟨(R Z1276 u26 26),(R Z5548 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2061,(R Z6232 u64 64),Z2061,Z2061⟩,⟨Z2859,Z6993,Z2859,Z2859⟩,⟨Z3735,(R Z7847 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1349 90),(R Z5574 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,Z7114,Z2882,Z2882⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R Z4376 u87 87),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1507,Z5735,Z1507,Z1507⟩,⟨(R u109 Z2319 109),Z6470,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3077 u64 64),(R Z7337 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z4652,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5824 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z6682,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3310,Z7463,Z3310,Z3310⟩⟩,⟨⟨(R Z1142 u94 94),(R (R Z5483 u22 22) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1956,Z6062,Z1956,Z1956⟩,⟨Z2751,(R Z6831 u4 4),Z2751,Z2751⟩,⟨Z3598,(R Z7737 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1390,Z5663,Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z6350,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),Z7170,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4414 u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1574,Z5758,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6518,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3100,(R Z7358 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4716,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1782 u102 102),Z5850,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),(R Z6733 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3328,Z7572,Z3328,Z3328⟩⟩,⟨⟨Z1160,(R Z5503 u22 22),Z1160,Z1160⟩,⟨(R Z2020 u47 47),Z6118,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,(R (R Z6852 u4 4) u94 94),Z2787,Z2787⟩,⟨Z3641,(R Z7768 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1412,Z5688,Z1412,Z1412⟩,⟨(R u107 Z2238 107),Z6392,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R Z7300 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4548,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u63 (R u15 Z1592 15) 63),Z5777,(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨Z2486,Z6562,Z2486,Z2486⟩,⟨(R Z3153 u127 127),(R Z7377 u16 16),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5446 u22 22) u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1866,(R Z5972 u4 4),Z1866,Z1866⟩,⟨Z2665,(R (R (R Z6770 u4 4) u16 16) u94 94),Z2665,Z2665⟩,⟨Z3433,(R Z7651 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u20 (R u8 Z1218 8) 20),(R Z5535 u87 87),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2049,(R Z6168 u64 64),Z2049,Z2049⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z6883 u4 4) u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,⟨Z3684,(R Z7829 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4330 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5712,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2270 107),Z6432,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),(R Z7317 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4596,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5799,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6612,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3210 u94 94) u110 110),(R (R Z7397 u16 16) u64 64),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z1088,(R Z5464 u22 22),Z1088,Z1088⟩,⟨Z1887,(R Z6005 u4 4),Z1887,Z1887⟩,⟨(R u49 Z2699 49),(R Z6794 u4 4),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3501,Z7675,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z1283 90),(R Z5554 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2065 8),(R Z6242 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2866 u64 64),(R (R Z7008 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33808 ok33808)
