import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s40761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1153035863212032012) (lf 57349)) (node (lf 12886196368) (lf 878304192522305566) (lf 12886196368) (lf 12886196368)) (node (lf 1613893) (lf 954873077803057176) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1135006070466150452) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40133852274697) (lf 3195187) (lf 8781587017975575740452) (lf 40133852274697)) (node (lf 128105521160357) (lf 1144013269854871604) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291179273090748661770) (lf 927843783054671900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860261) (lf 950340894362599432) (lf 860261) (lf 860261))) (node (node (lf 43432789794823) (lf 3473761) (lf 1153025970157371442) (lf 43432789794823)) (node (lf 31339638579237) (lf 927820693310210064) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 9297996769550045495326) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 1826864) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840616371454885892) (lf 11544059928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 98959536390168) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 864790096044884020) (lf 729173) (lf 729173)) (node (lf 8523833459) (lf 7231754255613330292744) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1335443) (lf 3244303) (lf 17181032462) (lf 1335443)) (node (lf 99517413531813) (lf 878307491728326696) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 138546787385368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 7822347331036307374138) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3350935) (lf 1153035864956862502) (lf 900799099506311300)) (node (lf 102815948431499) (lf 1144016568389754938) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 1135017065582231580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 14161117196) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3506545) (lf 8707800052675719594040) (lf 1187857)) (node (lf 134702591025331) (lf 1143993478645252112) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912656949392) (lf 9298113863140357341214) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852679219) (lf 950363987328352312) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 112163272884248) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 918821190502694936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 105564659777600) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 91268592222216) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 9002839851673342902292) (lf 11074084997)) (node (lf 11342766215) (lf 102266125443130) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 810740295393411100) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 7822347334334842257472) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3342663) (lf 13153894448) (lf 13624270987)) (node (lf 16040583339) (lf 954873085252239432) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629901) (lf 1144052852273938460) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742797) (lf 950349691261059092) (lf 7315742797) (lf 7315742797))) (node (node (lf 114908697059469) (lf 3391869) (lf 130855037943876) (lf 114908697059469)) (node (lf 4228325415) (lf 837764098355052560) (lf 4228325415) (lf 4228325415)) (node (lf 134704738771093) (lf 810740298346299432) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564565) (lf 15973638254) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080595979) (lf 11544059932) (lf 2080595979) (lf 2080595979)) (node (lf 11732696719620923932702) (lf 105564659515416) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 2056403) (lf 7084387492795500675124) (lf 2056403) (lf 2056403)) (node (lf 1153060609204256988) (lf 17180983304) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 11006246948) (lf 9597689991)) (node (lf 26940786647049) (lf 878304193998700596) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 116559775957020) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 1135017065582428232) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3424597) (lf 1071971067906097200) (lf 112709673787531)) (node (lf 3959857203) (lf 1144030862041055267) (lf 3959857203) (lf 3959857203)) (node (lf 131405532717199) (lf 954857689606422558) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930401964) (lf 1071972720797663268) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10403111059) (lf 107212047581200) (lf 8781695118660283990078) (lf 10403111059)) (node (lf 3825541145) (lf 7822284257551779889168) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 9371846801737359360040) (lf 1777875) (lf 1777875)) (node (lf 9298262528114529304756) (lf 1062977069569114216) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302559) (lf 116553869975580) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 1144013269854748696) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369885) (lf 7600959377255090946100) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 6789167508031340363788) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7674584203072756809742) (lf 1106053)) (node (lf 352291) (lf 927848736225869854) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 927853678659469336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 7600923351756606799930) (lf 942181) (lf 942181))) (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 11140464678) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 900827140340645946) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772278987) (lf 1144016568389681180) (lf 15772278987) (lf 15772278987)) (node (lf 7047028777) (lf 950357387037261832) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956875) (lf 3162467) (lf 107764488110136) (lf 9731956875)) (node (lf 64324987412517) (lf 1143993478645219344) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 7822284265248361283614) (lf 5436448785) (lf 5436448785)) (node (lf 7449944145) (lf 127557509644336) (lf 7449944145) (lf 7449944145))) (node (node (lf 116558232961156) (lf 98966985670680) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 112155286536216) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288921) (lf 98967590010932) (lf 6510288921) (lf 6510288921)) (node (lf 17114833147) (lf 8781289765007005958152) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 872488965) (lf 3391763) (lf 1153035863346249742) (lf 872488965)) (node (lf 125906229469349) (lf 954855485616750627) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 94568603435036) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 9371900854828492554298) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3506497) (lf 129753781469226) (lf 1006739467)) (node (lf 95119232770189) (lf 927848738507571264) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 112156629106716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 1071979316256817164) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3309941) (lf 9003056044246666379320) (lf 44531361898505)) (node (lf 101716973625493) (lf 7822131135164449013776) (lf 101716973625493) (lf 101716973625493)) (node (lf 679955) (lf 9372080983420424912926) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 1071972722139840568) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846089) (lf 6442737688) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 1134993975837704216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 1135017068803883080) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 882780298319101960) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 129752305074196) (lf 13221601413)) (node (lf 1384489) (lf 113262785298510) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 918826688060915740) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 9298113881832055013440) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3244363) (lf 15972810800) (lf 1155085)) (node (lf 16040386703) (lf 954875282128011340) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 7084306415907579953182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 14161182740) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731940489) (lf 3506557) (lf 130855843250256) (lf 9731940489)) (node (lf 1396149973103820838) (lf 1135001673762045968) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 9003002018649834406084) (lf 7527109343968265453608) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676543674628493180980) (lf 2097363) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579275) (lf 98960543219740) (lf 10671579275) (lf 10671579275)) (node (lf 12953575583) (lf 116559775957016) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 7822257255745224917044) (lf 2056347) (lf 2056347)) (node (lf 1720444884026638398) (lf 639588116121894924) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 140748494602276) (lf 10134610055)) (node (lf 57727112224777) (lf 918841538447507508) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 837768490630152220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 9298113888429124780108) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 3424599) (lf 140753326932016) (lf 112711552868493)) (node (lf 7718002739) (lf 138551552344160) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092566125265038) (lf 6862999530218191224862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735147) (lf 14966636582) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 810727101253836816) (lf 8707908152260916215888) (lf 1220629)) (node (lf 4362543157) (lf 9371846788543219826704) (lf 4362543157) (lf 4362543157)) (node (lf 1777815) (lf 9371864816135868874792) (lf 1777815) (lf 1777815)) (node (lf 139654554599654) (lf 1099005867393450088) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10551960982613777367054) (lf 6442737692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 927843783054671896) (lf 12953575609) (lf 12953575609)) (node (lf 138553297895628) (lf 9371846808334429126708) (lf 138553297895628) (lf 138553297895628)) (node (lf 17249059068) (lf 1062926485121531916) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 9529851918) (lf 1597573)) (node (lf 1400995) (lf 107212987695134) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1144026463994478616) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 9371810782835944980538) (lf 942187) (lf 942187))) (node (node (lf 92918464454791) (lf 3424567) (lf 97867675353126) (lf 92918464454791)) (node (lf 1400875) (lf 954865381221621818) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 954868679756480540) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108541542600) (lf 1004417075240370184) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124972175) (lf 3342691) (lf 134152767569976) (lf 113810124972175)) (node (lf 64325255864341) (lf 810727101253779472) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 900806793335734302) (lf 6510223377) (lf 6510223377)) (node (lf 7315726385) (lf 17180549168) (lf 7315726385) (lf 7315726385))) (node (node (lf 116560313360516) (lf 102265520603160) (lf 116560313360516) (lf 116560313360516)) (node (lf 11585104749883086422042) (lf 138546786828312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 954865387127341114) (lf 14564368585) (lf 14564368585)) (node (lf 17114816755) (lf 738665108900970504) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 9002776801278559600660) (lf 1409392645)) (node (lf 125906229436549) (lf 92365419733032) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 900806791724777500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 7600959383852160712768) (lf 1597603) (lf 1597603))) (node (node (lf 2885902347) (lf 3195205) (lf 12348489776) (lf 2885902347)) (node (lf 95119165653132) (lf 954870336271843392) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886871693) (lf 113256140750876) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 14161133582) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398541) (lf 3424633) (lf 107764890763326) (lf 44533509398541)) (node (lf 828761849185206420) (lf 7084306408210998558736) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728659) (lf 900814494748966952) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 14966882372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252196339615170568) (lf 138549404860440) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956091) (lf 837761893560287256) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 1144026467081896012) (lf 1810643) (lf 1810643)) (node (lf 141304224719069) (lf 140746615554056) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 9002866873271107174420) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 11543511107) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 1134999473395925020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 9372081002112122585152) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932933) (lf 3457357) (lf 1062953972912341040) (lf 42333143932933)) (node (lf 130853293572238) (lf 1144026468625399884) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523139599) (lf 7822176178857304195102) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307900154029) (lf 950350791846445092) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936828446616682632) (lf 3408255) (lf 130857453863016) (lf 936828446616682632)) (node (lf 1396149972701069334) (lf 7822230214356251344912) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9003002017000365523092) (lf 9297996775047603634216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1062957271447396420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 837756402512576650) (lf 105557411520540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 837768490630152216) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 7379562419573154644020) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985919) (lf 7674512144379207122956) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 104464611000356) (lf 13356032135)) (node (lf 57728185999369) (lf 954862082686738484) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 927840484519739420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 954876377143345230) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7010591508201761865778) (lf 7527046280383705464964)) (node (lf 133602810945683) (lf 711647907975200784) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412365) (lf 810734800788160542) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 140752454991910) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944596496389) (lf 878307490117713936) (lf 1153052360450097232) (lf 15944596496389)) (node (lf 4362543129) (lf 954842292282884112) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 9371873823335123632168) (lf 1827015) (lf 1827015)) (node (lf 206715971371064) (lf 1099008065611399276) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 12819095707) (lf 138549404860444) (lf 12819095707) (lf 12819095707)) (node (lf 140750441922744) (lf 1144016568389681176) (lf 140750441922744) (lf 140750441922744)) (node (lf 1040479) (lf 9371864822732938641460) (lf 1040479) (lf 1040479)) (node (lf 17249042624) (lf 7674674273965792755724) (lf 17249042624) (lf 17249042624))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 104463134605326) (lf 1597575)) (node (lf 10773348927599102173218) (lf 107213927809064) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 117111747289221) (lf 1144027563506122776) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 9371846811632964010042) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3391803) (lf 127554489745446) (lf 110510650499205)) (node (lf 10994736881380117200906) (lf 1135009369000722467) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388872717) (lf 918844280247222300) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541313192) (lf 1071979315988381704) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671480967) (lf 3375473) (lf 1153025970560024632) (lf 10671480967)) (node (lf 11363716797751741530132) (lf 918813493921284112) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912724066449) (lf 9298077834343338311710) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657385143260282928) (lf 14161428530) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 204823) (lf 105564055535640) (lf 204823) (lf 204823)) (node (lf 138001528610987) (lf 810734797835190296) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 900825490133680192) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 8560027915313891016712) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3473689) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1135014319756378152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 86867861291036) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 7600977398250670227520) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3342661) (lf 1062950674377408560) (lf 11476770955)) (node (lf 12819194023) (lf 1135014321366990912) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323533) (lf 1135023662652096540) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 1044957718626762766) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750792) (lf 3539321) (lf 134153170223166) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 7822176171160722800656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 1144008874627416104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679221) (lf 15571083368) (lf 7852679221) (lf 7852679221))) (node (node (lf 2080612379) (lf 89620801110044) (lf 2080612379) (lf 2080612379)) (node (lf 4228341791) (lf 1134999473395925016) (lf 4228341791) (lf 4228341791)) (node (lf 1827019) (lf 1144030865128407124) (lf 1827019) (lf 1827019)) (node (lf 1153060609606975724) (lf 114358336749576) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 91270471270436) (lf 4764803079)) (node (lf 31338833174537) (lf 138551552737404) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013061) (lf 105564659515420) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 7822347338732888768584) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797112474236461066) (lf 3457359) (lf 1044942872669356080) (lf 9887797112474236461066)) (node (lf 3288670225) (lf 1144027568137027662) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 810742501530304542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 14966620196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 17181802604) (lf 82814444134824463330082835)) (node (lf 466997) (lf 7822257235954015617040) (lf 466997) (lf 466997)) (node (lf 729111) (lf 864783493874843688) (lf 729111) (lf 729111)) (node (lf 1135041812513980628) (lf 1062972121565462608) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279072873654468628) (lf 109962102112284) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581121) (lf 927840484519739416) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 864790090944610356) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 8560027917512914272268) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40133852209159) (lf 3211569) (lf 17181212708) (lf 40133852209159)) (node (lf 101716168335497) (lf 107214464090164) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 1144013269854748700) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 1144052852273938528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3318163) (lf 127555295051826) (lf 1171471)) (node (lf 1089970077883973778) (lf 837748699420622864) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436465225) (lf 7379535385880762466334) (lf 5436465225) (lf 5436465225)) (node (lf 140203773452495) (lf 1004417077522071594) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 13086457880) (lf 1153052362329145452) (lf 46732801155093)) (node (lf 12886417588) (lf 1143993478645809168) (lf 12886417588) (lf 12886417588)) (node (lf 9076798002143725928598) (lf 1134999473396383784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523849851) (lf 5239505895649074839560) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140077751713934) (lf 756694358199435294) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 954868679756480536) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 9371873829932193398836) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 127552744914956) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 1153052355886694412) (lf 90117)) (node (lf 1573008) (lf 864780749256523806) (lf 1573008) (lf 1573008)) (node (lf 46734412161093) (lf 109957605818392) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 1144013269855109172) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40134926082057) (lf 3227955) (lf 1153035864822644772) (lf 40134926082057)) (node (lf 128104447385737) (lf 1144021519816441908) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 954865381221548060) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 1004384089891045384) (lf 7047258185) (lf 7047258185))) (node (node (lf 9961376916589078724614) (lf 3490145) (lf 1153029268692303922) (lf 9961376916589078724614)) (node (lf 31339638579221) (lf 954842291477086224) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448841) (lf 9371783745845017919518) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 114354779979824) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136283283) (lf 11543273496) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576115755) (lf 102258473926680) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 900818893063913524) (lf 5973385241) (lf 5973385241)) (node (lf 8523833451) (lf 6051171642093026263048) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1597587) (lf 3293455) (lf 1153025967741452302) (lf 1597587)) (node (lf 95119098552453) (lf 900827139132686376) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 139646433230872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 927843784262795322) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3375425) (lf 1153049059096592422) (lf 7379454313395251101828)) (node (lf 12550758539) (lf 1144021520219095098) (lf 12550758539) (lf 12550758539)) (node (lf 100344237589254090412032012) (lf 1144024264971190300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 14966423564) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 3359091) (lf 1153035866164822072) (lf 9346855575561)) (node (lf 99517816152213) (lf 6198817656675055681552) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 9371900839435329765406) (lf 1728595) (lf 1728595)) (node (lf 13651140117478999998514) (lf 1044936275599712312) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 86871553228934) (lf 113262784528408) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078618) (lf 927828389891653656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007699) (lf 1135012670757371968) (lf 1007699) (lf 1007699)) (node (lf 1711436586065756268) (lf 8560036922513145774088) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 1153022669609173012) (lf 13221568645)) (node (lf 15503532199) (lf 107214867365946) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 837761893560287260) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 927847082797678656) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3375433) (lf 13959299120) (lf 11476885643)) (node (lf 16040419471) (lf 109964249792584) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 774711505487986718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 950350790772703252) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 3416479) (lf 17181474884) (lf 9731956873)) (node (lf 3825524759) (lf 927836090902626320) (lf 3825524759) (lf 3825524759)) (node (lf 134705007206597) (lf 9297969753449839362088) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 15973736558) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959676955) (lf 13087637532) (lf 3959676955) (lf 3959676955)) (node (lf 12953575611) (lf 109962706092056) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 7379535397975390371892) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 1153049057083326472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 1044925280483147812) (lf 10134560903)) (node (lf 57727649128485) (lf 864790095440904244) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 11543511068) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1144024264971386952) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3490133) (lf 140751447654448) (lf 112711552835723)) (node (lf 3557187603) (lf 1144030864524427348) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125297862) (lf 94568603975710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 950357389050527782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 107212047613968) (lf 8781713133058793504830) (lf 12013723795)) (node (lf 466985) (lf 7527172381168909221904) (lf 466985) (lf 466985)) (node (lf 1827033) (lf 7822338313941447966760) (lf 1827033) (lf 1827033)) (node (lf 1135041811574325428) (lf 1062977070374420584) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960965571011592206) (lf 116559171977244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 864793387331960856) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 7822320306140008218676) (lf 14832804045) (lf 14832804045)) (node (lf 9445881518900173848766) (lf 9395634188) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8781388847497343172622) (lf 1138821)) (node (lf 417827) (lf 954852741804097566) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 954875276826345496) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 7822284280641524072506) (lf 827459) (lf 827459))) (node (node (lf 79791760605869319544422404) (lf 3506485) (lf 1044926379994775590) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 918841538850160698) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 900825483422728220) (lf 13893197963) (lf 13893197963)) (node (lf 7047028777) (lf 950360685572194312) (lf 7047028777) (lf 7047028777))) (node (node (lf 113809185431691) (lf 3195235) (lf 114361557975096) (lf 113809185431691)) (node (lf 64324987412501) (lf 711647907975233552) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 864777996316704798) (lf 6510223433) (lf 6510223433)) (node (lf 7449944113) (lf 127558314950704) (lf 7449944113) (lf 7449944113))) (node (node (lf 116560313360530) (lf 98960543219736) (lf 116560313360530) (lf 116560313360530)) (node (lf 67623924949035) (lf 113254932381720) (lf 67623924949035) (lf 67623924949035)) (node (lf 729161) (lf 1135006073687605300) (lf 729161) (lf 729161)) (node (lf 16980599027) (lf 6051198663690790535176) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 8781695092272004923406) (lf 1409359877)) (node (lf 99517413499013) (lf 954855485616971816) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 810734797835190300) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 1135009369001033786) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3522881) (lf 134151828045866) (lf 2885787659)) (node (lf 130303739125925) (lf 954868679756480547) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 1135019264605519900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 950349690858405902) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 3252619) (lf 1153049060304551992) (lf 44533509398543)) (node (lf 134702591025317) (lf 9371657637358869921808) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745107) (lf 810742502201393192) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 14161526846) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330428896601853558792) (lf 10939531288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 1144001175226662936) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 954875282731991116) (lf 1007643) (lf 1007643)) (node (lf 1711436585663037532) (lf 936823494652854280) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 130851816718356) (lf 11074183301)) (node (lf 26940786663461) (lf 116561320181844) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 927833887449874460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 9371900858127027437632) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3375437) (lf 16375513136) (lf 15944059559947)) (node (lf 16040583311) (lf 954875284275494988) (lf 16040583311) (lf 16040583311)) (node (lf 8707854107422429315212) (lf 7379454321087469649950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 950363984912433172) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697043081) (lf 3539325) (lf 134154378182736) (lf 114908697043081)) (node (lf 1396149973103820822) (lf 6862999522521609830416) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 8117540287063797563540) (lf 7600896320263237877800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 2097247) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 107214463729692) (lf 12550660251) (lf 12550660251)) (node (lf 17114341567) (lf 11543511064) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 837768493180338228) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 78074720927756) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 97867541135396) (lf 11208351879)) (node (lf 31339370061833) (lf 927848737702264884) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 864790088797028380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 9371900864724097204300) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3473751) (lf 140753461166128) (lf 112711552835717)) (node (lf 92487031319405306755432466) (lf 139651063988320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 7379508364282998194206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960527) (lf 1004417077253636134) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496403) (lf 878300893047848976) (lf 1153049061915164752) (lf 15944596496403)) (node (lf 3825639465) (lf 7600977371862391160848) (lf 3825639465) (lf 3825639465)) (node (lf 1728711) (lf 7822347321140702724136) (lf 1728711) (lf 1728711)) (node (lf 7852597305) (lf 140753058463827) (lf 7852597305) (lf 7852597305))) (node (node (lf 86441664369572064459407374) (lf 10939531292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 954865381221548056) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 7822338320538517733428) (lf 1826911) (lf 1826911)) (node (lf 141304291885248) (lf 1071933684510490636) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 140747018207246) (lf 1138823)) (node (lf 1466531) (lf 1135014319085289502) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 954876376337989656) (lf 117111478853765) (lf 117111478853765)) (node (lf 942147) (lf 7822320309438543102010) (lf 942147) (lf 942147))) (node (node (lf 110510650499207) (lf 3506487) (lf 101166210285606) (lf 110510650499207)) (node (lf 1342104577679573002) (lf 954870335869190202) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 42336231399437) (lf 105559559241756) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542568) (lf 1044957718224109576) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892722831) (lf 3309933) (lf 17181376568) (lf 13892722831)) (node (lf 64324987297813) (lf 837748699420655632) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 9298059819944828796958) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315529777) (lf 17181597744) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237015) (lf 102259078152216) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 139646432673816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564360392) (lf 102266124894266) (lf 14564360392) (lf 14564360392)) (node (lf 17114816747) (lf 6789140484234552836104) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 140747420860436) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 107213658783784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893181639) (lf 918821190502694940) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 7822320312737077985344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3227973) (lf 855785088431358000) (lf 5033517067)) (node (lf 129753983303844) (lf 105564055797824) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323589) (lf 1135020364117164060) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 14966439950) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 3449251) (lf 127556100358206) (lf 44533509398537)) (node (lf 1098979476296319140) (lf 7379454313390888255504) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 918828893258481704) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 14161674320) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 138551552344088) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 864783491727163416) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 113261241172046) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 101164197019656) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3490079) (lf 1153035863748902932) (lf 1105927)) (node (lf 31339370061863) (lf 13087637600) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614661) (lf 1144006672784883740) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 7600977402648716738632) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887580933094851559428) (lf 3490125) (lf 1071961172301299760) (lf 9887580933094851559428)) (node (lf 130854635782286) (lf 954876383787122766) (lf 130854635782286) (lf 130854635782286)) (node (lf 61028331806735) (lf 756691605259616286) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 950357388916310052) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 3441023) (lf 17181769832) (lf 1204243)) (node (lf 1515577) (lf 810727104206766096) (lf 1515577) (lf 1515577)) (node (lf 729171) (lf 9371783751342576058408) (lf 729171) (lf 729171)) (node (lf 139104664461493) (lf 1062972120760156228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129237020685) (lf 105564055535644) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866527) (lf 864790088797028376) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402717) (lf 7527136372163099492404) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953199) (lf 6125057699778824273932) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 127554355527716) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 954870335466537012) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 954862082686615580) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1135023662652194900) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 3440987) (lf 9002839868166017318962) (lf 918828891648401546)) (node (lf 133603213598867) (lf 756683904919994384) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465229) (lf 9297969747952281223198) (lf 5436465229) (lf 5436465229)) (node (lf 69826438324303) (lf 14161362986) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 29139004497941) (lf 900827137522073616) (lf 1153051262549065832) (lf 29139004497941)) (node (lf 3825541145) (lf 9298113855443775946768) (lf 3825541145) (lf 3825541145)) (node (lf 2023623) (lf 954855486422417448) (lf 2023623) (lf 2023623)) (node (lf 206715166064696) (lf 1099008066416705644) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10671546511) (lf 138551552344092) (lf 10671546511) (lf 10671546511)) (node (lf 1597507) (lf 900825483422728216) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 7822347327737772490804) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 8560117989505461846028) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 114358739402766) (lf 1204363)) (node (lf 10773348921001831055364) (lf 837761893560287267) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377182341) (lf 116554675683352) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 7822338323837052616762) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3440955) (lf 129753513033766) (lf 110512261111941)) (node (lf 12550774955) (lf 1135009369000796218) (lf 12550774955) (lf 12550774955)) (node (lf 59929625501773) (lf 927851479636181020) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108407095464) (lf 1099000913752653832) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 113810124955783) (lf 3441009) (lf 7674728341350577111096) (lf 113810124955783)) (node (lf 11363716797751741415444) (lf 954842291477118992) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912791199944) (lf 9371864810638310735902) (lf 114912791199944) (lf 114912791199944)) (node (lf 1657385142991847472) (lf 1071972721737187378) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 253975) (lf 105557613084696) (lf 253975) (lf 253975)) (node (lf 102816351084699) (lf 837756396002066456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 918839888643194944) (lf 1007709) (lf 1007709)) (node (lf 9372081034555501134010) (lf 8781388844198808289288) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 9002812830075578630164) (lf 4630814725)) (node (lf 1368103) (lf 98967589650467) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1134993975837704220) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 7822338327135587500096) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3162439) (lf 1071957873766367280) (lf 13624254603)) (node (lf 11476983951) (lf 1144021520621748288) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 1144030862041055260) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1062972117136277518) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605734408) (lf 3187075) (lf 17181425726) (lf 10035389090457605734408)) (node (lf 1098979476296204436) (lf 756683908678221840) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632852) (lf 6862999535715749363752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 15838576723) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378251) (lf 107212987154460) (lf 1946378251) (lf 1946378251)) (node (lf 8523341883) (lf 1144006672784883736) (lf 8523341883) (lf 8523341883)) (node (lf 2056415) (lf 138550008840288) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975708) (lf 127552476479496) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 57728185999399) (lf 139649520484419) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 109962706092060) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 927851480844189768) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797112474035109892) (lf 3490127) (lf 140750642249776) (lf 9887797112474035109892)) (node (lf 4362477585) (lf 116559172075604) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465358) (lf 837764099294576670) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598604) (lf 950363985986175012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 13086515224) (lf 17181818990) (lf 10134659219)) (node (lf 4362543145) (lf 837748701971038224) (lf 4362543145) (lf 4362543145)) (node (lf 680007) (lf 7822320299542938452008) (lf 680007) (lf 680007)) (node (lf 1135041812513980596) (lf 1071972723750453328) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1279072873654468620) (lf 109964249595932) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356228145) (lf 954862082686615576) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820701) (lf 9298023803242437673012) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388927) (lf 8781388846397831544844) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13745036271621) (lf 3244337) (lf 1153025969217847332) (lf 13745036271621)) (node (lf 128105521160359) (lf 1135006073083625524) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 864793387331960860) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 122605076635662) (lf 1908841) (lf 1908841))) (node (node (lf 43431850270731) (lf 3375457) (lf 129754318340146) (lf 43431850270731)) (node (lf 8929061900174174208146) (lf 864770297587499024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223439) (lf 7600896314765679738910) (lf 6510223439) (lf 6510223439)) (node (lf 17114718439) (lf 1044957720505810986) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509573) (lf 107212987154456) (lf 1153055660864077932) (lf 46731190509573)) (node (lf 12416614568) (lf 86863432089624) (lf 12416614568) (lf 12416614568)) (node (lf 1777753) (lf 1144006672785342504) (lf 1777753) (lf 1777753)) (node (lf 8389615731) (lf 6051162634893771505672) (lf 8389615731) (lf 8389615731))) (node (node (lf 12953313425) (lf 878294296917508126) (lf 12953313425) (lf 12953313425)) (node (lf 1614019) (lf 105559559241752) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 954862083492184116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 129751768203276) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 6125057700878335901710) (lf 90119)) (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1135017065582231576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9372080995515052818484) (lf 843877) (lf 843877))) (node (node (lf 79790579942186610048679940) (lf 3277107) (lf 93469628776486) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 864793393975787578) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 102261024309276) (lf 15772262603) (lf 15772262603)) (node (lf 860233) (lf 950350789967396872) (lf 860233) (lf 860233))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 1153055656971763762) (lf 9961593089371192508422)) (node (lf 64325255864371) (lf 79171279847440) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223437) (lf 7379562407478526738462) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 116012436029488) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136283269) (lf 13087637528) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 105557411463192) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288969) (lf 918833291573428276) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 6124958618387998687240) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 8560172033800502018062) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 918841537642201128) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 1144052852273938456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 954865382027067450) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3408193) (lf 1153052357631524902) (lf 900812293645844612)) (node (lf 15772115115) (lf 900827140743299136) (lf 15772115115) (lf 15772115115)) (node (lf 100344827885064449117683724) (lf 927853678659469340) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8255266859) (lf 1044951121422778380) (lf 8255266859) (lf 8255266859))) (node (node (lf 26939175854093) (lf 3178869) (lf 8707908139066776682552) (lf 26939175854093)) (node (lf 134702322573477) (lf 6641539514444890226704) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 1134993975838244894) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 1044957721445335096) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 116559171977240) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998013082) (lf 954849988058529816) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 679963) (lf 954873083708735560) (lf 679963) (lf 679963)) (node (lf 1711436586065756252) (lf 828737101985349640) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 104463537258516) (lf 10000375941)) (node (lf 15503515783) (lf 109964250415176) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 864783491727163420) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 9298086860234290741312) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3424585) (lf 15570108464) (lf 13624500363)) (node (lf 12819161231) (lf 1135017070347386952) (lf 12819161231) (lf 12819161231)) (node (lf 8117504253868195217548) (lf 6641584558137745408030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 1004396185324437524) (lf 8389501029) (lf 8389501029))) (node (node (lf 114908697059465) (lf 3441021) (lf 127557308317776) (lf 114908697059465)) (node (lf 4228276263) (lf 954857688666898448) (lf 4228276263) (lf 4228276263)) (node (lf 121510330671253) (lf 7084387486198430908456) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 16376291444) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959644179) (lf 98959536447516) (lf 3959644179) (lf 3959644179)) (node (lf 106115691405471) (lf 112161729380376) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 7527109350565335220276) (lf 2056395) (lf 2056395)) (node (lf 1720444884832075870) (lf 6051171644292049518604) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 1062939679261065252) (lf 11208302727)) (node (lf 31338833158153) (lf 900818892459933748) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 138550008840220) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 927853679867445324) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3359063) (lf 140753058463792) (lf 95117487743109)) (node (lf 7717953587) (lf 1144030862041055299) (lf 7717953587) (lf 7717953587)) (node (lf 8191291231262545068174) (lf 1135001674701570078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413527748780) (lf 950360687585460262) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013756563) (lf 878294295977984016) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 466969) (lf 7600959357463881646096) (lf 466969) (lf 466969)) (node (lf 1777863) (lf 918826689403387944) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 1071984262045827155) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 116553870237724) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 900822184887795736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 900818887963639860) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 882782497342357516) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1153011674090078222) (lf 1204357)) (node (lf 1351843) (lf 954870333990141982) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 112156629106712) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 864793389479493690) (lf 876647) (lf 876647))) (node (node (lf 79791760605869320014209030) (lf 3359031) (lf 1062940778772693030) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 927848738104918074) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8634004080183119200394) (lf 918839882200645660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 14161084424) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956871) (lf 3228003) (lf 127555697705016) (lf 9731956871)) (node (lf 31339638464533) (lf 756683904920027152) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 9298023791147809767454) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449747505) (lf 129756532932656) (lf 7449747505) (lf 7449747505))) (node (node (lf 954862087049461892) (lf 107214463729688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957909018) (lf 116553869918232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973286937) (lf 1144013272942362676) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 666607514862911496) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 1153052356020912142) (lf 2483101701)) (node (lf 125906229502117) (lf 954870334661230632) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912860231) (lf 837756396002066460) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 1144016568389992506) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3547567) (lf 17181261866) (lf 2885804043)) (node (lf 130303739125901) (lf 954868685058244672) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1144026463994478620) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 122605076348942) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 3375481) (lf 8781713129760258621496) (lf 26939175837705)) (node (lf 134702591025301) (lf 774711504548462608) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728707) (lf 837764099965665320) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 14966833214) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 6442999832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592315) (lf 94569274605592) (lf 4362592315) (lf 4362592315)) (node (lf 104576584825608356753915930) (lf 112161729544268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224768237) (lf 1044909887320358920) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 134150351650836) (lf 13221666949)) (node (lf 31338833174565) (lf 11543511075) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 954855485616750620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1135012667535917120) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3391821) (lf 2097200) (lf 42333143932939)) (node (lf 104465014505614) (lf 112163273048140) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707854109071898083468) (lf 7527028273677414498334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 1044957719029415956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940557) (lf 3359103) (lf 17181573200) (lf 14026940557)) (node (lf 1396146674166186006) (lf 7379508356586416799760) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 9003002018649834406036) (lf 7822257249148155150376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 2097375) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627475) (lf 102265520603164) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 138550008840216) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 9297996781644673400884) (lf 1810525) (lf 1810525)) (node (lf 141304358985975) (lf 8781289767206029213708) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 101166076067876) (lf 13355835527)) (node (lf 57728186064937) (lf 954862082686615587) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560226109437932765320) (lf 900818886352863260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1135019264605683788) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 3490135) (lf 140753863868464) (lf 774698310208405636)) (node (lf 102816485367955) (lf 1144052856904466556) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 7527082316872943042590) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1044957720237375526) (lf 8523735143) (lf 8523735143))) (node (node (lf 46730922074131) (lf 878304191582781456) (lf 9003074071839315427408) (lf 46730922074131)) (node (lf 3825639449) (lf 918813495263854608) (lf 3825639449) (lf 3825639449)) (node (lf 2023635) (lf 927833888658145320) (lf 2023635) (lf 2023635)) (node (lf 206715971502168) (lf 140753059340392) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10671579287) (lf 6442999836) (lf 10671579287) (lf 10671579287)) (node (lf 17248559295) (lf 102261024309272) (lf 17248559295) (lf 17248559295)) (node (lf 794719) (lf 918833286473154612) (lf 794719) (lf 794719)) (node (lf 141304291885248) (lf 140746883989516) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 101164599672846) (lf 1204359)) (node (lf 1351717) (lf 1144021518340046878) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 113256140750872) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 900822186498523194) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3522871) (lf 8560118003799113007142) (lf 110512261111943)) (node (lf 1342130966965346338) (lf 102265520914490) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928551710733) (lf 1135012667535654940) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 1062965519663857672) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480971) (lf 3342701) (lf 8707718987882426777656) (lf 10671480971)) (node (lf 11363446580124630417428) (lf 864770297587531792) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 114912858316945) (lf 7822338308443889827870) (lf 114912858316945) (lf 114912858316945)) (node (lf 7047094321) (lf 17181696048) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910035) (lf 107214866432024) (lf 1677910035) (lf 1677910035)) (node (lf 105015911276715) (lf 756691601501437976) (lf 105015911276715) (lf 105015911276715)) (node (lf 778333) (lf 1135009372222488634) (lf 778333) (lf 778333)) (node (lf 17114816699) (lf 90169080578056) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 6789203541226405904404) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 1134999473395925027) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 927828389891653660) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 900825485033406528) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3260741) (lf 936849882931986480) (lf 9597722763)) (node (lf 129753983303820) (lf 107215269396544) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912724033677) (lf 1144027563506122780) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1004410478573158414) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 3473785) (lf 129755123646526) (lf 10035389073414974177288)) (node (lf 1098979476296319124) (lf 7527028265980833103888) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 954857690277511208) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566579) (lf 14966980688) (lf 8389566579) (lf 8389566579))) (node (node (lf 10330573028832560971784) (lf 139648916504600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523358271) (lf 954855485616750616) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 116559776055380) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 8560117987306438590472) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 747687701318516772) (lf 1006706695)) (node (lf 26940786663433) (lf 138550008840227) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 98967589650460) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 918844281589432392) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3359055) (lf 140750239547440) (lf 81000833945388945089052676)) (node (lf 130854635749518) (lf 113262784675918) (lf 130854635749518) (lf 130854635749518)) (node (lf 61028197523471) (lf 9297915704756752678942) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 950360687451242532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812111379) (lf 3473791) (lf 130857722298476) (lf 1812111379)) (node (lf 4362543157) (lf 9297969740255699828752) (lf 4362543157) (lf 4362543157)) (node (lf 778329) (lf 7600923341861002149928) (lf 778329) (lf 778329)) (node (lf 139104664330421) (lf 1044951125986181200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279038238836817932) (lf 105557613084700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325151) (lf 900818886352863256) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 7600923348458071916596) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953151) (lf 7231862344203410636812) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1122313) (lf 3326251) (lf 129753378816036) (lf 1122313)) (node (lf 92919941079177) (lf 98966986031156) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 98962489376796) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1144030862041153620) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3490139) (lf 104465550524466) (lf 918828891447050372)) (node (lf 837768498751226002) (lf 94567663861776) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 44535523155985) (lf 9371756724247253647390) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485263) (lf 14966669354) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 918841536031588368) (lf 1153052362060709992) (lf 46731190542357)) (node (lf 106115288703145) (lf 9371900831738748370960) (lf 106115288703145) (lf 106115288703145)) (node (lf 1630359) (lf 9298113868637915480104) (lf 1630359) (lf 1630359)) (node (lf 1693417238545760312) (lf 140753327775852) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12819095703) (lf 139648916504604) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 918839882200645656) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 927840485727911988) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 107761535320076) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 127552879132686) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 837761894164414504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 1135023662652096536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 918836585008037946) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3506491) (lf 17181229094) (lf 110512261177481)) (node (lf 11611234443) (lf 1135014320964337722) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 954873077803057180) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1004380791624548364) (lf 1925227) (lf 1925227))) (node (node (lf 13892837519) (lf 3457393) (lf 8560172056890246201400) (lf 13892837519)) (node (lf 101716973740197) (lf 79171279880208) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912791199888) (lf 927828391100006430) (lf 114912791199888) (lf 114912791199888)) (node (lf 1657384043480219696) (lf 14161477688) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 188423) (lf 107215269134360) (lf 188423) (lf 188423)) (node (lf 138001260109995) (lf 864777994168942616) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 927847087897952320) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 747672308155727880) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 1153019371074240532) (lf 9463472261)) (node (lf 6912548903) (lf 98967590559796) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 1144001175226662940) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 918839883542921280) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3211591) (lf 140749836845104) (lf 10403045515)) (node (lf 16040419495) (lf 918844288233209928) (lf 16040419495) (lf 16040419495)) (node (lf 121509793800333) (lf 138546787385372) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1071979316391034894) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3219847) (lf 127556503011396) (lf 79724190736521)) (node (lf 4228325427) (lf 9297915697060171284496) (lf 4228325427) (lf 4228325427)) (node (lf 134704738771141) (lf 7379508369780556333096) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 15839420524) (lf 8389566549) (lf 8389566549))) (node (node (lf 3959660571) (lf 92361661374492) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705567) (lf 98967589650456) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 139649520484448) (lf 1826971) (lf 1826971)) (node (lf 1153060609606910172) (lf 129751499767816) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 57727112241161) (lf 139651064365182) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 112161729380380) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 954873078608461896) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797112474236461060) (lf 3375445) (lf 1044949469739221040) (lf 9887797112474236461060)) (node (lf 1369129474381381648) (lf 116561319559252) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 100949364644900102929432590) (lf 900814494077878302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598572) (lf 1044951123033391140) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403094675) (lf 13086515228) (lf 17181868148) (lf 10403094675)) (node (lf 4362543129) (lf 9371783738148436525072) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 900812290893873192) (lf 581655) (lf 581655)) (node (lf 1135041812513849524) (lf 140751447679056) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164980977407000588) (lf 112163272884252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 98962489376792) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 9371810779537410097204) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1153011673955860492) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40133852209157) (lf 3309873) (lf 7674728330355460833316) (lf 40133852209157)) (node (lf 128104447402121) (lf 1135014320561684532) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181295691) (lf 900822184887795740) (lf 7181295691) (lf 7181295691)) (node (lf 860263) (lf 116009617580070) (lf 860263) (lf 860263))) (node (node (lf 43432789811215) (lf 3408225) (lf 134152364916786) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 900799095143333904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412305) (lf 7822257243650597011486) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 1099000916034355242) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 107213658325016) (lf 1153055660998295662) (lf 46732801187861)) (node (lf 12886417576) (lf 92361661317144) (lf 12886417576) (lf 12886417576)) (node (lf 6510288981) (lf 9372080988917983051816) (lf 6510288981) (lf 6510288981)) (node (lf 8389615723) (lf 630578717843881992) (lf 8389615723) (lf 8389615723))) (node (node (lf 1294480) (lf 810737553727979550) (lf 1294480) (lf 1294480)) (node (lf 1630403) (lf 1135012667535654936) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 9298113875234985246772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 130851279847436) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7231862345302922264590) (lf 77978150488493595035746308)) (node (lf 319523) (lf 900827138461597726) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1144024264971190296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 7527136375461634375738) (lf 876645) (lf 876645))) (node (node (lf 79791760533807327459983364) (lf 3309875) (lf 828753594659766310) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 878307492936286266) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 1135009369000722460) (lf 13758980235) (lf 13758980235)) (node (lf 860201) (lf 122604673695752) (lf 860201) (lf 860201))) (node (node (lf 9961593097067841052678) (lf 3539297) (lf 104465953177656) (lf 9961593097067841052678)) (node (lf 29140480991253) (lf 1134986279256260624) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 7527136360068471586846) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976881) (lf 122609505796144) (lf 7449976881) (lf 7449976881))) (node (node (lf 98966046916740) (lf 98959536447512) (lf 98966046916740) (lf 98966046916740)) (node (lf 67624193450027) (lf 109955994845208) (lf 67624193450027) (lf 67624193450027)) (node (lf 794713) (lf 954862088592457780) (lf 794713) (lf 794713)) (node (lf 8255266875) (lf 78074452492296) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1089541) (lf 3358995) (lf 8781532962685419290638) (lf 1089541)) (node (lf 99517145063557) (lf 927848736896958504) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 756691601501437980) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 9298113878533520130106) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3440961) (lf 127554758180906) (lf 1138699)) (node (lf 8633913990596238000266) (lf 918841539252813888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 954875276826345500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 1044957718492545036) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 3195253) (lf 8781695115361749106744) (lf 26939175854089)) (node (lf 134702322573461) (lf 6862900443329807499280) (lf 134702322573461) (lf 134702322573461)) (node (lf 942163) (lf 1144001175227203614) (lf 942163) (lf 942163)) (node (lf 16846332147) (lf 1062965522885083192) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 116561319460888) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 86867861291032) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 109962706288712) (lf 1007691) (lf 1007691)) (node (lf 1711436586065690716) (lf 9127198728) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 127553281785876) (lf 11074117765)) (node (lf 1035920284480454790) (lf 112163273670732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 900812289282998300) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 954868680561950784) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 15838576688) (lf 7453250302387237781643)) (node (lf 16040583335) (lf 1144024269602144328) (lf 16040583335) (lf 16040583335)) (node (lf 8707800064226900869260) (lf 6862945487022662680606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 950360686377500692) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 3473789) (lf 129756331606096) (lf 14026940559)) (node (lf 4228177943) (lf 94567664451600) (lf 4228177943) (lf 4228177943)) (node (lf 134704470204565) (lf 7379535391378320605224) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 2097235) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 98966985670684) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 113261241024536) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 7600896326860307644468) (lf 1663131) (lf 1663131)) (node (lf 1720444884831944766) (lf 6124958620587021942796) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1071946878650023972) (lf 13355786375)) (node (lf 57728185999397) (lf 900827139937992756) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906121) (lf 139649520484380) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 954875277631717452) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787525) (lf 3408215) (lf 1071986461069115440) (lf 112709673787525)) (node (lf 3959840787) (lf 1144030866671910996) (lf 3959840787) (lf 3959840787)) (node (lf 8781650092566125297806) (lf 1144008873956327454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 14161330214) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 107213927612432) (lf 1153035866970128452) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 900799096754339856) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023641) (lf 9298077839840896450600) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 1099005866588143720) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399822) (lf 116561319460892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926222979120) (lf 918836583665713176) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353229) (lf 9298059832039456702516) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002305) (lf 936825693676109836) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 7231871352502177021966) (lf 1335429)) (node (lf 1368227) (lf 89620801650718) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 1135019264605519896) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 9298023806540972556346) (lf 843843) (lf 843843))) (node (node (lf 79791760605869320014209028) (lf 3408183) (lf 140748628820006) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 954865381221548067) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 927847081589604380) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 14966390792) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671497359) (lf 3309923) (lf 129754720993336) (lf 10671497359)) (node (lf 64325255864357) (lf 94567663894544) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 9371810767442782191646) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 130856849883184) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087049461892) (lf 102258473984024) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957843482) (lf 6442680344) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729113) (lf 900822191598796858) (lf 729113) (lf 729113)) (node (lf 16980598971) (lf 6125057697579801018376) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 90169885884436) (lf 4630585349)) (node (lf 125905692565637) (lf 92365419511843) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181895) (lf 864777994168942620) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 9372080998813587701818) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3178821) (lf 1153035865225297962) (lf 5033287691)) (node (lf 130303739076749) (lf 954868679756505152) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 954876376337989660) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 950360685974847502) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3408249) (lf 1153052358839484472) (lf 44531361882121)) (node (lf 134702322458773) (lf 6862945479326081286160) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 864785697729937448) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 14161576004) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 13087014936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244511) (lf 810740295393411096) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1135019267827138636) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 1071931485487235080) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 17181081620) (lf 13221798021)) (node (lf 22542605918217) (lf 11544060000) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 92365419511836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1144019866924875840) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3440973) (lf 1044939574134423600) (lf 42333143965709)) (node (lf 130854635782310) (lf 1135019269370642508) (lf 130854635782310) (lf 130854635782310)) (node (lf 1695823) (lf 7600815249972386922526) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1062972117538930708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940553) (lf 3383707) (lf 129757942218856) (lf 14026940553)) (node (lf 1396149973103722518) (lf 7527082309176361648144) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9002984002601856041108) (lf 837761896110571560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 140752455188542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550627467) (lf 107214866432028) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 139649520484376) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 9371783757939645825076) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 1152999579327774732) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 57727649128457) (lf 954862087988478004) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 918833285130780700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1144026463994642508) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 3359067) (lf 101167015591986) (lf 918813498284261508)) (node (lf 133603213615283) (lf 79166716444688) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 7822230222052832739358) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 1062972118746890278) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 864780748316999696) (lf 1153051260938453072) (lf 46731190509587)) (node (lf 4362543145) (lf 927820694518611984) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 9298086847040151207976) (lf 1728663) (lf 1728663)) (node (lf 206715971502136) (lf 1071986467847127148) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10671579279) (lf 13087014940) (lf 10671579279) (lf 10671579279)) (node (lf 17248559289) (lf 1135009369000722456) (lf 17248559289) (lf 17248559289)) (node (lf 778319) (lf 9298077846437966217268) (lf 778319) (lf 778319)) (node (lf 17249059008) (lf 101164465455116) (lf 17249059008) (lf 17249059008))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 7674674275065304383502) (lf 1335431)) (node (lf 10773132748219717271556) (lf 94569275613224) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125908377247941) (lf 1135020364117164056) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 9298059835337991585850) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3359035) (lf 104464745218086) (lf 92918464454789)) (node (lf 1342130965958639626) (lf 107214866743354) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928820162629) (lf 1144019866924613660) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 1062972116733624328) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892706443) (lf 3285391) (lf 8781505964177399201848) (lf 13892706443)) (node (lf 11363716797751741530148) (lf 900799095143366672) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 114912858284177) (lf 918821191845249054) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657385143260479568) (lf 828760193541537842) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2080579607) (lf 105557411520536) (lf 2080579607) (lf 2080579607)) (node (lf 105015911211163) (lf 94568603435032) (lf 105015911211163) (lf 105015911211163)) (node (lf 761939) (lf 1144016571477246010) (lf 761939) (lf 761939)) (node (lf 16846315707) (lf 7231862342004387381256) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 97866467393556) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 1134999476013858856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 954849988058529820) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 9298059838636526469184) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3293509) (lf 1044936275599491120) (lf 10403029131)) (node (lf 129753983254668) (lf 1135012670153392192) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510062301325) (lf 116554675683356) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 1004417075643023374) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750796) (lf 3506553) (lf 130854635290686) (lf 10035389090457605750796)) (node (lf 9002839869819446395028) (lf 7600815242275805528080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 94569275064360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679253) (lf 15570985064) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269787) (lf 139651063988248) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 92365419511832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1135023665873649748) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 104462731952136) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 6789149506826970382372) (lf 2617319431)) (node (lf 57727649128487) (lf 138550008840259) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 102266124582940) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 9298077857433082495048) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 936856480001851440) (lf 9887797105876965343236)) (node (lf 4362477609) (lf 1135020368882270286) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465414) (lf 9371702681051725103134) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 14161313828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422724115) (lf 3506559) (lf 134156257230956) (lf 3422724115)) (node (lf 3825639449) (lf 9371756716550672252944) (lf 3825639449) (lf 3825639449)) (node (lf 729159) (lf 7822284270745919422504) (lf 729159) (lf 729159)) (node (lf 134705544077493) (lf 1062965524495695952) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164980977407000588) (lf 107215269134364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 918833285130780696) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820749) (lf 7822284277342989189172) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887615) (lf 7674584201973245181964) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13745036271623) (lf 3178801) (lf 134151425392676) (lf 13745036271623)) (node (lf 128104447402149) (lf 98962489499700) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 1135006070465789980) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 3539291) (lf 114361155321906) (lf 918828891648401540)) (node (lf 1089973376486105250) (lf 810727101253746704) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 53331750412361) (lf 7084387480700872769566) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 1004410480452206634) (lf 17114718443) (lf 17114718443))) (node (node (lf 29138736029701) (lf 10938974232) (lf 1153055660595642472) (lf 29138736029701)) (node (lf 105565532881064) (lf 1134986279256850448) (lf 105565532881064) (lf 105565532881064)) (node (lf 2023575) (lf 9371900844932887904296) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 140753462091886) (lf 2056315) (lf 2056315))) (node (node (lf 12819095695) (lf 139651063988252) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 927847081589604376) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 9298086853637220974644) (lf 2089183) (lf 2089183)) (node (lf 3227907) (lf 114358605185036) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597579) (lf 3162383) (lf 129751902421006) (lf 1597579)) (node (lf 10773348927598900822020) (lf 878304193193394216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 1144030862041055256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 9371864826031473524794) (lf 1876131) (lf 1876131))) (node (node (lf 756683911430455428) (lf 3244351) (lf 8560226090190170095654) (lf 756683911430455428)) (node (lf 15772000427) (lf 1144016570873266234) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 109957605818396) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1004393985764278284) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 8560226100085774745656) (lf 7600770206283894702214)) (node (lf 101716973740181) (lf 1134986279256293392) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912791167120) (lf 954849988864278558) (lf 114912791167120) (lf 114912791167120)) (node (lf 1990771) (lf 14966784056) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 109964249595928) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 900806791724777496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778315) (lf 954868685662224448) (lf 778315) (lf 778315)) (node (lf 68727732084845) (lf 6789149491433807593480) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 101165002326036) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 98967589773364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 94569274605596) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 9371864829330008408128) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3293511) (lf 12751192112) (lf 11476787339)) (node (lf 12819193999) (lf 927851487487967304) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 139646433230876) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501035) (lf 140752454795278) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956877) (lf 3375485) (lf 129755526299716) (lf 9731956877)) (node (lf 3825623079) (lf 9371702673355143708688) (lf 3825623079) (lf 3825623079)) (node (lf 119311307415701) (lf 7822230227550390878248) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 15839518828) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080595987) (lf 107213658325020) (lf 2080595987) (lf 2080595987)) (node (lf 8523341855) (lf 102266124582936) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 1144052855360962684) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703836) (lf 130851011411976) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 828752495148138532) (lf 4765048839)) (node (lf 31339370061861) (lf 837768497676632116) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906181) (lf 113261241024540) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 9371900862525073948744) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3391829) (lf 1062963868517138480) (lf 95117487743115)) (node (lf 1466419) (lf 1135023667417153620) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 918828892587393054) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 1062965521542905892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 107214866432035) (lf 8707908142365311565886) (lf 12013707411)) (node (lf 532537) (lf 7379562399781945344016) (lf 532537) (lf 532537)) (node (lf 12617996333166321254422) (lf 9298059825442386935848) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 1103514964915290292) (lf 140752455336016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279072873654419468) (lf 113262784528412) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047669808) (lf 1135006070465789976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 7527172400960118521908) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 91268860657676) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 8781532974780047196196) (lf 22541666230281)) (node (lf 101716168319113) (lf 1144013269854748707) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214667) (lf 918836583665713180) (lf 5302214667) (lf 5302214667)) (node (lf 7047274569) (lf 1004380791356112904) (lf 7047274569) (lf 7047274569))) (node (node (lf 43432789794827) (lf 3440993) (lf 17181327410) (lf 43432789794827)) (node (lf 1482805) (lf 918813493921251344) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 837756398552432670) (lf 5436465169) (lf 5436465169)) (node (lf 17114718415) (lf 1728560) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 11543011352) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881064) (lf 11542954008) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973385289) (lf 837768498280611892) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 76974940848136) (lf 8389615675) (lf 8389615675))) (node (node (lf 1573022) (lf 878300893987373086) (lf 1573022) (lf 1573022)) (node (lf 1663171) (lf 1144019866924613656) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 9371900851529957670964) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 17181016076) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p40761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c264a189410f4d4c1e3c292fea60b1e3c3dd5303914622a44a789051096240c0f2859d0bfd4c0693881e4a5ff0ed494ed29d254949b6936894ca5bf0ed42f885d525bd4ae695c884aa5fb1e4c3c88632a5f714bc3c88730a5f3253c425919aa5ef17dc3ca83d30fc94bd608884e4a5e714ac2f1854ca4cf2eb403a814324ce07e2978c52b0a994bbe2058548a5db066c94a43e38ba617b445188fb127e0f8c30087130f4d4bae32486dca5d311d426552e78d921eaa972c52b0a914b8e4828902a4a71aa492952e182be0bd296fc58925bb4abc2ff52db833206ba96cc1bd03b14b5e0ec92d5a4f620d2934c1b9032e49a40f251a9a35206ba969c1a1086e15e2968c5f707aa1f7a967c35d07c14b3633492cb8c921a52964c6f70c654b1e17090fea58b1bdc37d8632a58705d4942c52525094b063bf87a4a57f0b8487a52bd8bda462c47d894f1096462295dc5f1256d4ae64a788faa56b17c495a52b78bfe23ec4a792b5929a1f1a959c2e107414a2e2c18525251522564568894a563462c957c3e1255b240c48288a8a55723ec954c94f12994a9e3bc92a58be20ed43e352a38be20efc3e352a1854a18ca94fc5890bfd4a764a6894f11460f8294dc1c30efe4a662f9819b05c20ee41c68899128621340f252979286250294ac5f3075e070c0f248e1928a238429d529391c624144a487a4a5231e948e0918a91c324cc470528f8a4a15f429d91cd23154a364a0894312a14a2e29d81af11bf237c4a18834a5130f443ef52879096253c47d85fea50b14ec470893310860762941c6690fb94a063d285ff238347044a0527f8d6218ca429c90510a549f68e181d8a4f7250c42052798efa1e9a93bc77124eb240c4828936a4e70ecc8cd927187c249be425926d929e228a935c7790f4949a60ec884b129e20fa933c19306ba06ca10dc03b043549962f1840b0a95498e1b8858f03652186044886112762032930c6770cea15e292fd2410e52008c319522b841e19dc915525d808a03d292dc93724b3241441d525790fe215a92ac66f2461494e32486de922b1abc05c82ad054d03de16e891510b103ce079800b01ed49463ea8768a497084c925524f8cae1d6a926c6a3249121b602d820510da08fc302860d0432490c924486d840a2184431893b127a215c43682190c0e4922925c15f064e0bea924c0ad052d491e1fa849f081149162e580bb095e03d2921c86b10ad490610983210e520be245bc8f9116d48fe9068856a47b186c31386dea47710d42385239897a172a91bc3f50a6a101a8bfc21322fd48d6054812501a548ce2c88578a4631924349522f84921a4a916c64b0d2548ae0388246a39f01348e75229839e0734012522787860e7a40cc93d103148962f387baa44721bc3fc91f08fe71fcc0035221824a0b7290fc1cd07454876430893b243721dc16e47f58fea001a90cc6550db910961fd84bf0849485e1fa86430a6a102290ac5910a99484e25d84ad0b9521fe49d887e907b06cc405c80b107924a62e284c88f831d240c0880112511ee63dc85b50f8101b60368578a4230fec212520f8cd21a5248ac93d10f120164028914a41b24ec430520b841a013c32d823690cb19a434947f98ff22192904c875122318544028910a40f1a8414a52058db6480e35586ad0b954806430893b10ed47fe10687290cb208e400682f8a3fb218c442c93d10d91ff63fe8884a3f721ac40b51f987f6013c32d842090630fec027865b08452006400883090d724ec43551f790c6220649e8880a3eb014c12344cd8bc6130a263c4cd0b66131a40ec8f9103947ce40d88b3925622ca17dc72905f52436106804f0cb608d242dc92b10b51b963208037043d1b863fc890d0c29186637086190dc947c6104805b047d47be4a7884aa3db193434851eb8ca61eda8f3c729064a1d7a5b2cb650a1e140c8f34b65a3d6479c2798b64a3d7142427f8e529caf395c39f8ddea3d3140c3429168a3cf2dac27c8b62a3cb015c331823ea3c70a34143864f0d21478606285ca918f1ca4325875890130f944988933114d201e3428687199506c649a8937100e2024463883b089e15740d851df926a477648f88c68d371a1467546998d36185c34c51db84ae092c7cc51b38bea46ca8ecc45f08aa15e28ebd1d70e2a1c4c89251d7a16e1c3c85c51d58d621c028e9c3a723a31e643cb863288e7468c0fc81c9004911b6239856508d9473e1fd85470cae1092358c6b30d62172a8e6c8fd2397250c46f51c98392031a8e3c933108547162ea81d70bfa470e42091c1928623f28dfc477094546f624584ea8fb317dc2bc87d90b95236e40488daa37717d421984830a2613928dcc29b05a546de3c791b585360e928d9c43309d146c63ca87e0a35f1e3c3df51ad85860e928d5cf9d1f4a096c7d651a99096253c41951a78f8e4696429890512ad0e860de838c873f0e842e4839ea347067c0e381f8a343192c348519f86d20f828cec6cd0da618ca8cdc5f30372463a8ccc6cf0daa18ca8cbc355075a4656170834aa3270b8418c51918b1e0d943b8518f876646228c6c7090e0a453a8c5c5ed0afa173c2ff5189833607928c3c5d10a0e128a8c2c5ed0a22162430151838ba217b428391818b1217ea05dc0b70176172a8bfc15f05f13f56102821a9f033f54019802d1f013f567ea80291f2d) (ReplayFast.packedGroup 6 0x2382a01c8d5129150060dc81d8a7ff1b9c38b53fd8c9e1a529fdc7790bc21e92470c7a502fa238294fc5f70f2a4a22481c5ed253e240c482893727bd4c8e2f69322a6af163c2f09356a7bf163c1b993dea7f311b4235864b0cda1a4a942c5e125094fde2c38687279617fe2f685fea7eb17b493b85fea7d7161c9f553f38efe34e29f8c58f06e6020c34593ef907606ca9f6c7790bc21cfc9f5c771125e25064a189410f494fa62c78772a7cf17cc0cb81e4a7cb176c0ba92d8a7c713dc9de53e18a161c6a936c16925e10f7e93683dea7bf1a2c3b9478d8f1a1e2c31953dd8a2a130a9cac5ed2729231649988c4915b4c440d543dd87ba4e8c0d94849915a21229edc1b923114f663b992b51259220e4958882a7af17b4991894d91f6253c4a693418f0a4d029eac5d50f0a4f4e0de83bd25774aec9e8c559234d4f3e3c283bb25654c9e2f887850ee624b44a7894d264d4f362f683730b1e1a1c9919399a732240a974c71709ae1af497452f58bf210cc28b92f4a797240c482893727514f2606484a681cf039c01248e38b0e175499f45398a4a14e22a4c54925de104436f483791c620da9e3c1730bb61d1494553c58bb64f0e0ba928aa63b17cc98e53c18d5234ba9dfc68721c920ee9cc883aa77b10a4227536f8bbe4dba48dc71d126224cc48d53bb841a0cca943c5f3250e463a9dcc5050a1613ec6cd8d9923763672942c17d25091536295854ca76f22441a747ff800e23e43ff53b58baa06e498dc5f326354ece0cb81aea5f317cc9a192f911f54ec603f81b28a9b17942a651898be60efc8c4454d83b205a42a653af86c61dc29d6c52502d214ea420c8fd128621040ed53ab8d164ea61b18772a73705a406481d69073477441c48e392664e6a46ac90511c520964568824836b253c46a41ab836a15640d553a78b56166c0ec53a586960c2c0ec53a3a61e229a9d0c5250b0205f43a285db0a754bbe29592eea4cb14ac932539f876a0f828cfc5ed26864ab48cf491d923e24729cec4110a914e6e45383e6a42b14ac2f2875524294e6648289370ee50d6e1ad83e0a64317e499081f8a72f223447d53498b064d228d5d08b04e246aa9cac5872686240c482893727194e4e481890511520f9a9c8c199069a09740d9538f86c64e363438772a71705d40ec53018be64c029b2c771252b4d944a0526f875e065c1f0926f25294e268cf935f252e22929c3c5e1270b05cc9959383a5aa06ba9c0c3bd234f17c48d3537f86da05cc39f93698b1e4da28e3c5df019e20dc8e381d6a6fb163c2f0852502ea1cf429d9271a4e21dc29bdc77926e94d5e292817526ad4de69bb83350e9e1d5c3195377830a060c01253758e7e34e29b9c1bd26554dc62f287bea6df033c0eb536d8906172a9b5c58723161d1493b52b78bda174c3bc92b6a6d306bc92d8770a6cf05f42ed874525094d964a1892ea6c7211c4828948a6c3176c0ba819725154d7e3bf935d8e7e1e928d3d1a703c94d3e2fb87e7269d4d6e2da85b707454d6629293578e7a14ea9aac52b0eaa15329a9c5e10b1e1cf4961531d83ca49bc1f252ed819e076a940c7030f4149c68e5892e9a7317b42c385d3250134de1a5838d111e22664a18898911b253c4464d358dee34ba699d2a9125934c621488e5929e23942af4d2f8eca1d9c3194d2d8f761ef435486510dbd34ae1d9927125d9330e16f834a987f4ab41f24bad8b564a8a596c7330ee122ae45688aa9433255446cc91f11b1106e61f841b1a5d285e0ba873d2515212e36480cf094d106e5968cc3033606e42f98a17143234dc5d685870baa17fc1b288fb120623fc98a894f120a24cc0b4817302ea212c4468937106e34ac69a918903c61dcc3b881b307560efc1dc80f90e6601d469c8d2d0836164498e441b8f2a17dc295854d0a9e16dc48683a3074a0cec16f82ed05de0a9415183ef069a46c43ef823b0df615dc2b9863300e6106c0124b2d83f62cb469b8bad0bda161c2ea85ff03320d9447e890311fe4c544a18905126605a40ba8841119a24dc41b8d350ee206cc2958733010234c42c892650a9e34cc8c3c401019e461c9a8c5a903b54d3e3c487dea69b02040d952678eaa17943dd4d2fa4ce30fc697857b06be2eb469b81990bda4d0c98a890302ea241469a89370b221dcc98ec6851a61499e697835f187e4c7469b8d2f06be30fc2f6934312062414454934d1a5e30fc9a583ad1a5a072c1d5835f0b0e17b49a18903120a24dc3b986851a621dc4399867b11fe24cc41b85f924ce043c5d6837d03f2066498a857502d205cc2378d2b121a0cea9a5c5ed26954d3659682db07cd4d2e9a18903120a22a41af83e0a69305d40d7530b8be60efc98553478e7e1dc28cac35923294d161af9272a687161c2ea85fea68317c4993533f8bda1e141dd92b6a67b0eb41f052dd86be0ed42f885870baa4b7299dc58b26731a143b95337862206b22fdc5850a1617ea99ac11123754cce29785caa66319bc34a532f8f161eea996c77925454cae0b981d8a65302040d6532787761f1a985c77926164622992c11323754c8e2ea929ea643043c101531f8dce0b4a98ed27319854c6e94f8197120e079442ac8ad10a94c662e487baa62f0d2c448c93311214c562ea8589253e4c4e0d7931191fe4c3e4998836a61b1b248bd52b5929e4ad2985d1a52545)) (q (ReplayFast.packedGroup 6 0x5a4a1b546f8f0a1f1a936c73324d9138635884e1091951b61b28772a8d710cc27254698806516aa33c19906ae06caa32c19906ca06caa31c73d28c31a143b6545f87aa07e2a2ec95710a607a2a2dc5cf0e7a462c9dcd1cd0a6d36862ea85ff037223ec8f781e2978336849dc8bc0a8b34aa43e25457a39623f42ff5455911a4652a29c23b0515514629c91cb289f23f42fe48db89ae1c5c46d8920a89b0d940d7544b833e0092a24c7790f8d51162e384eaa8834e9c3d2543b8eaa15423b1c48309c51d763b1861b0eb9507e2c18da38e7a17646cfd2710a75366e2e7873d0bfa473429d4c59833e059a5e0cbc106ca31626ccc55123f20cea6c0c6bd0f71316662c8bc11b4236640cc92e911fe4c3c2c79349035e36046cf4d99978206645e08c591b4650ec6cf8da125d223fc98788e711fa23342ea8d9b029e163c0d781690b1e46443b987330cf6507c3428d98a8471ffc477541f8b22153c22994229b372f046d08365178231642ea8d9b283d1ba637488bd11dd50f61b29348a72310fc4724d9ba88a367c5e08c591b4201d4a1e83651b35367632684209b374ba447f930f11ce23f446688fb036a17542c78d81035e15743b887730e6619ec34294411b3210042c892ef284a366c6ce847709421c0c26b4d818bca163c0b48173272236046cc8755288f1644978544598b22f046d092e911fa472c2ea81750b1e14e420088ff00ea5104a21c36527d3239c9f454418cf61a142368d98a87b2f041b2943ca87f1784960543da87a31646d185e11782507c6d0543d97820d9462c8da30bc201d45e0943b1b3e368497488fb11fa233447f88e71b4636842f68bc10b1e1fc47ae81990ee6239433d8685084e36642c89422a8774d5c8e588fd25d23682a1cc733232150de3998550a86b21f416e54338fe620aaa18c73d232150be027865b04714fae3c487dea77f49d4301539fa3de23ec301539191ce4ce29a1c58f0c054cae3c487dca62b11dc26b5303a4f6245a974c5d528554b4e25085a70f4d4b0e0268420a51f4a3c06b529189061392947c7f710351fd63fa880ea4d30d84a0f525f8e661e82924c03f0086152a033c0670af1491e399920782d2153a8fac5ef25d147961b093908a9314ac2a451db8ba64faa8e2c5d32521253e2f69314928717b4981493d8be649a249dc5db258506c62c681b09267083c8fa44738bf211ca498c5ed238924ae16b93be924f173c947492386be4e7a48fc587267d245e2f0932a921f084c92f421b8c8e086a485c5ed268524262fc92d2920b081c92448f98c7e491a47bc25523b523d612e91e491e7082490346e5840a1b920f3c5f303cd180e2f6860285d7082c175423f840e08fa14bc209052d0a4e10482928533082414c429584120a52202c3f50809101e1fa840688130fd42044219840a086210fc205043d13662f784d88a77149429d45378a4a14da300c5ed0c011f1e2f887c683d717cc0f541e38be6078a0f4c5f303d11f162f887c48f9717c43e544dd8bde137226bc5ef09ad136e2f784da843b081410e4217840a085a474c90511d122fe48288be908f241442347f792561fda416c92b10592046495881091db24f447647f5927a1fd2478c93d124d22c649e88b090b324f442c48d1923e2342460c9331181239e49989309193250c46448039286200a466c943119922264a188888e47253c39148a1929e239a0acc94f02b1225e4a78896904f228441348b9914222e245ec8f91179208e47c8822902723e4409482f922e20ba30ac93b0c2910c649d84308fe724ec3f9481f9276207a391c9230e451856484861491df243c30a48ed921618522d6c8f70b5923ae47985ac91d323d42d648e791de16b2464c8f10b59157e475855e918323a42af48bf91da157a45dc8e70abd12064648480886322ec21848bd917e10c2414c8bd0861209e460843082b3209c0ac480390520562003c803000d1fee3fd80068fef1fdc00353818f0a070c9c045fb8bda17eaa16c19b03cb17cc0f2542b8b1217f62f685fca8530c84394942782c60be2977c5910bc64bba3e4c5f10f91463e2f9918ea73b17949ce52838bee4a0a970c21325c1485e01c9216a49b082492651e78cb2479a17dc21305f547fe19291fea36317dc8d851bd8bea46f211cc20d047108de1068236883b0fec20e442387f6108a398c52f0e61059e2988166846b083411a4233841a08ca123c20f048d154629585508a9714ac2a5454f8a56153a246c3ff0919107e1fd841e88430fec21044e58bea1392153c211054d139e2fa84e689c717d427144e98bea13a2275c5f509d51f962fb87e48fbb17dc3ee47e18bee1f8217ec21305f90be610982f885eb084c17a42f784260bda3efc5f70fbd1f8e2fb87e2a5f71d9497d4915842224528d1c5f9234507e62fc81f8a84750946ce847108de146420094231b355096219851708e14ee627d93b902263672a11c6c9284311dc250541f833246062c485ed03664c448c0541d8332506e2c4918b107b20f448354199a661dc2a0bc03d013d505628c846aa827188c349541183320d3a9cec52b0ea24e72941c7672505503e30c86c9221d4a262fb9288a81b0c44189906ca5170664945540b88021af426348e18e8e2382a04c2d90e35501e2f092d8a50b1d1c942540583724c2a469c949120a234a470c5250bc2) (q (ReplayFast.packedGroup 6 0x294c3f383ed1b7a4d046c9878f03960e8c1d282df05da0d3411d82a32ab5551e3708480aa8315a4a8ec78f03960e9415d81f8aa332f04aa08bcb19c60664a1e883324b252148f792a9126e3624a668bad28da364c6de86872a3a5462aa0d18b11fe239c47e91cb11f64aa48f78bc1296e2e5c9d094cd175a2ef45df8bcf2a3254f61a983752ad152dea5b918aaa331f9ca2dc3c707e14b9e32194228ef719243dc417baa4652ac5e092e702f61dec670537f89060474275484b922201dc003477b9b6a07ec5a285112a4636dc2f085ff11fe239c5e4951903320d948c8946d08364dfc399867b1b0e07ec5a2819911fe4c3caa3952a82f72f040bd8bcb283e36ea0bdd18b11fe4c3c0bd943d179905ee8c588ff11ce23f494b91cb119a23ec95485db0a4a56644bf8983172e07ec39e945b2a7a2bd4a1f853b179e1db42888bbf02f60f343ca86850d0219f40e583a305be55042d3877b0efa1854457884aaa831e8439186c90d7e5502accd18b11fa472c9ab484b90961012acbc6c9094d564626f851eaa87185445752e7aa4652ac5e081e103fa4b9c5e48db7037236d499188fd24f6245c6c388ff11ce51b48c886870e66106c1ba9542a5cf176cac88bcb179a1cf4a2d918b080223f447f929711ce4ebc3b6841b0cf61a145e1809d08da14649738bc4ab2306e4ac893531b7548663579218a4fb05d42ed927cab2b501cac9d1c3264556460ba85db2646563e47e927b280149f693e9322ab1b0db49b5558b8a0e49a2ac4c2ef0c65561e394875eab0b0d5c0d753b186e64ec2aa3c35306ea551c0d955838e66554aac0d48711f555fe4468832aafb0ffc2e5557b8e7a34e2abcc2a3004955de1ba828caaeb549c2ff557387860fc2ab8c5cf0bf955be95c918aaadb1ccc98251a5a34a1f22696c78907d234b43f054ab98c652aca918b7f18c2316c2e786850bfe49d4a36556ba3de5332aafc57703f154be8c595278772070c47d91ef285952aea918bc12956159ca978b7f18c6549caaf5569a71a106aa93c3e9269e549aab3c1c307724f9aab2c65308dd52aea558c62aac7224c44888532ac3254c5d654ab978254bca55952316fe557e630918b11fe239c8c887330e8a550c62a555d808e08e2aadc28d012a026c012468f8d1a1a3c3195559904e001aaabc241050d5556aa6918aaaa7239c8c855518f7a19449a793c10fc152aea9194ab2a4e318aaa7c6510ebd549e6308b7f231623ec2e783532a4e1444934841b06ea31548c588ff261e05e496d5527a55247bca938bad18cd52aea9194ab18c5552e3548632a9570fa49a787650ece15cc1f787890fc20d4ca5587332a963182aa6d2752321552e1a99549a4ee462aa55c7b90d522dfc4e08c61138618cc0cc86490ca652aca0d552faa5e3182aa3c07f0835551603f8373230154bea978c64aa8723fc473836528da1a1c33d952b0835550647788b7080954fe3ca83a2aa7b1de43d0876d0e061f12a9dd1f308091dd61b986870ee954e635a8632a98f03f4a6384daaa6f0a941d2553583c207f2a95c8ff261e23ec4468199035e06cc0b480752a5554bea978b7eaa674a5c2ec87a4aa6322cc202552f98c654b68c588ff11ce50c2a95c335051a54a616f823b0699549e587952583f630a2a91d523179216246da55238b0615f45e555218e7e4642a8fc199290954761ba841aa4d301fc934551b9172217aa8ccb45179236dc6da807f0ba649a2819d0db0a6a40ca37ac6f90dea18caa8bc653084154560dc81e4aa2705f4827551183364e02a87c75d2a1b1d1c0be904caa1722fc49b54618b165182a84c6230eb5541e2ea85872a01541642a8938aa07470c2ff5501926e53fe97185fea9fb1c9c3ad54fb816a03b2a7cc8e70ee153de3ca87e4a9eb10cc27154f386b21dc2a78c8fd288349ec94b9440a9df1ccc3b654ed8b4e129aa75d1ad03f153a64a494e7a5c61802a72c4771141107e024841ea9c710a498a54518b9e15f4280840328a1515ea2b853aa9c307e4a6fc11502320092a6ec8ff29b7239c3b654d9848201caa6bd2b90bf9535635e84caa9a7196c90848c78662231c19d54d191b22402a67c51908d6054420780e1004953361dc81c32859532e33d876ca9931bfc27154c78b52078aa62c4330a39530e35486dea983019414454bfa4f6075aa5ed31125d152ee0409464a97315cc2755493819e524aa5bc8ff261e50f60cc943ca8e30204a3854b58dce1f12a59c049084152c6397917ea8e717c40cc88bf12ae1f1250cc4d714321f12226c58d0e661544200845128e61132a57c5c5099552b606484caa95701d423754a9894e234442252d18f124b42a53c061014152963bc9494a9470284a50c015030d527e1ea949d8f2a1f7aa4dc8d910a152663bc945ca75b1ccc9d6549786da1dc2a4ac6f10f89524e2ef927b119a075c2d484a2a92301140765271a7421d14938548fa33a1214261548d89ae522e2d387c4a9130a8c1d25487a3de4aa45d6cbad231152161b6874502f24da2a40c58f2901520e3bc85e10e7a4a4c9ab548186da4fb2a3fc7790f894a8e9518d33232151f6040858d0d0a496ea32925b28d951ee0e581f8a83f05d41b2941ea8f3006c0c35477a8ca496c8c854758e221e82a2ec3bf28ba4a8a5e0cbc1040551ce2ae876b036551c63428451089e10042ae81ad0eda) (ReplayFast.packedGroup 6 0x57fc5f693c71c494a2eb1795e124e206e41a9936703364e140b9959b2516176c739538598364a146105367878e58bc938837506a61f9caa785cd2bc206e49c2936718354e160cd81b9270958beb18962f24e21754af081b906a60f642ff88fb11fa23fc8f791cb11ce4e844d289a727b650b43b88c1f07561ccc3f3934f0f721d9c3b29199023558c6b1785d52bc20d4cad893f4ac5f49c41a9962d832e563a9d2c29b056914ee0dc83bf27b62134427927b239622449d2853aac43179c36c87bc9b0315f42ed8507019e17f449888fd0b5223348e584a71b0214ea938c3ef24e14d460cc9350a4e30fa4938488ba74205f444555bd91fa4c8a9c1c1992b1d4d460b985d524ef4e0c9b9527186ea4d4493896232b7a306c2ea92770eba588293bc9a7134a306caf08353269e1d9c3b291990f7217fc3999276ab7b57f4ade562b89be1472b14c03d01dd589e278962588ee136ab11c3d902354d46afe837526a256f60b9904ea6a357841a993512b7a30749f68c1ea6a357841a992711836307c5d285d5123e07ec5f585ff160623f447f927b119a239c3b88733260a1ee42f386bd1816141c0679351094d49c6af0835324e15886ad8915cac3f1ccc9b455ffabf257fca66561d85360e7ab0dc19b299a078c5e880fd2362586637f8bd8ac2f17143f05615839a0be2aa7d34f0f121d943dd954f0f79584e39782f8a8970684a25561182ea160cb07c1b9235158360be85db0e8a367a9e7d3cf113225449a0560ba682307a6cfc5811b3d56f62ed817d2b7958263c487baaa17542c3b95607879a1f7aacec58f2b3934c62f78d30a64f4c9c5f056058d0a37a29e1c5db03324f0ab00c6c92c01580e06785df03b558063bf87a6a977163ca5d55f9833657e2affc853112557f61ba818aabf71cfc9f955f987724652afbc8e912914a4e949853aabeb1e4c3f255f390b6206a445c88b23254d9639f9364abe31cfc39e8dfaabdf056c0d155ed8cb208e2af0c5872bc146a60cb91a927cd57ae0269210abd302048c055e79a661dcaaf2c9532681578e2cd85feabc316042c78c1aabbf19b43358578abbb161c2c7858b1805576e46684a68ef7192c3bd55d98412086aaebd15d21fe0c2483c55d5a56a17f2ae8c6552ba1574e33d828aaba30abc11c55cf83324652ae6d31323055726ae48d20ab970efc6ff55c9877e39daae3c74516a957163bc873f2545506639f877928321f1aae1d2e30bf957063b895bfa4ea17f2adecd9f2b7a1d145ef55bd8e7a367aacfc58f2b3d4a2e7398c210e8a4a2aaddc0ad052556e62ce859b234d56de1e191b4ab6b0a6c1584895912a25626d1c5811b4523560cc93689117235444555b387764652ad8c7450e7e3072ad7d1912b5b34cc9a05365a6ca4d7a98bd31712a522164428878ab5750649a055a98e7a16043b855a7830203343ff55a5837a17840ed55a38a221802ad0c587126150062ea940092870ecc0cd894307c1567e2e9873f2a9b55342ff559da61e5192acdc357270d563e0b9894eab0b0efc9da557982e65612ab4c779077a50fc94687c6a56b4ad447d555b908e22728e6c1bd26cd410e8e693a0832305d4821418b832200340c555518a0e033c4985541833254f60ba894eaa4706644a7551d8bb6563c8c5551983761ffa696c789078e554498246cd8f120fa4696934f0f761ef436686511a5d52aea1f9485a52e21326c0c7331b0140960ba85db25ae50f24a0c7331281046ea558bc102364092376c1730dd94096a918db50baa17fc47f88e7179206641b2919128da253c399867b0d0e05cc20d8d872a7a54aa376c357129d1ba62f892a911ca1f1437886ed0dd105ee02380ec823705eca9194ab17825464a428bcb231623ec47e88ff2552472c47393a1177a54f4ab4811b07e20f341e28bcf0f634d045df411b86c6106c8c588ff11ce23f48e593a1177a54f4480891d118a23ec95481fb15ea26144c085f90fce0fb45e79341177e1e3c0e583a3074a0bb408d873323ce1ec43b6867b0d0a0a241478bc32a3a025404d856f23c2009208dd3a1177a072c3c783a305da0bbc1d28363083614444c28981204a19ec3b682a505461a3c5e1811b28a22f142f387bf0d7a467438b866f0cd21bc416a811d178d046e33d8985130205a429a833b0896089c13b8283084e10a40128bc70342046c0395025a7422ef40e5878f07460bbc1d28363083614444c289812a822f0c342876d204a51445e285e70f7e1af438b919d0dce1bc45e38243023a0b52812c1690a6a0cec2288227045201d4211828d21b20aec0939024aa834e845de81cb0f1e0e8c176836308365504191818901360a3aaa0d3a1177a072c3c783a305da0e941b1841b130a260419d82272a8215d421b81f9017f02fc012554186c6106c9d08bbd067608a411381cb0f1e0e8c17683a5130a2604aad81cb0f1e17e414695412a3a48442b785e724261efaaa0c28d2a8211baab4cbc1231623fc4738bbd2a7a23ec954888d26721dcc5e1867b0d0e106c88987e707da2f3c9a08bbf0f1e072c1d182ed2ad2026c113828eaad3072c3c783a305be0e944c289812ad2064c0fc951d017e0a3404a8024aad326144c0834d04760a34aadc0952af152165e094b7033250f4a428365106649646c4888d255224dca36867b0d0a1a1c6d3841b06ea444c1ba8199149e)))) (q (q (ReplayFast.packedGroup 6 0x6bc0d9816900ea58d470096371c0607ec67891e91b960ee489d51e994f229d48d8879525121bdc37f85671a5e47a432b864b0cb2152c14585b7057a0e928f4d2f30a9e37b4208864d0ca61b246f2851b23d158de1ba81fb18ea5014678563586ea57a45ee819914f229d4003835318ea58dc70196350dce1bc46fa81fb022633c416a83bf2ac64d9ab1bc5e5269e1e242b387e125e21bdc3a88d2eac6b07ec67891a5877e46949ed56338ef234ce3b88d330f8957f63c694fcabd30dd41e483cb078633c4ae8ce032b6754446e555a78f12172aac2c51f2ab21472ab7c575034213942458024aacb13a427385750b8e07e2aacc59124c95526356848caa87164423854c98bca5822a5ec56725e152c602280490a954c261d294b1073d4626324828a9e0734bc3f14d8182120434012482b812e02440124177808e5742003c17706ea001c1a98d811bf61bcc700937d18e920a6a5e93488f3f4bf4374c7df08fb34d43f041558a1a57a2003c1550de605dc1ba83531b0246240034155800e54b46c040079b021624379817706ea37f42e985ff1b020dd40bb81990de637f45388a6d0b1217b41a988fb11fa23fc44688e7261e4ce48c8946d1bc61cd439d867d036606bc93c8deb02aa169c23a85a111ca109c02c86e91bfe001c6f985132991001e02c802b033229c4536847d08fe23b4488800710c655220aac37502ee36042c48a6d14e21bcc6fe819911f623f41a988ff11ce4ce48c887350e7651b433e930f252e378c0d981af24f237ac015927b036a22342e985ed0492550c30a88ef11da203441588631e06239402c8829011213ec0aa93090b561e7caa4c1572a911e7e0c087ff0196076a0aac79f0e06232426d815501f61ffa781c37502ee1bcc6fe85a30ab61e9c381870f0e22135c6f985131e05552647a834caa870dd40bb86f31bfa4a5c2e9877d0d7e1e9a93cc02b252e23342e985ed0d92141445e84a1080e22bc93c8614917b168423b847911ca23bc02c88bca837129c25584792a86101a9fac5890bfd4b1e28085d30b1217b48c081af005610fc03c844711ca168429484a309421b0c47788012b4d46260cc953d18ed36061ba86f302ee0d4c5ee8bdb17be578439e95488f0717ec282851109f62f545eb92c715ed1bce0bb837506a61bcc5ee8bdb13122634af085ed0a4a2e043c18b99033606e48c588fb11fe47bc47288e7299a50b48c4842726721dc43b98bd107562f845ea87330cf61e3c9a787e70fc21ee42b387670eca1bdc0fe8633013a55923c1c37502ee1bcc5ee8b8117b657841f78375131a26241a98d8117c21e24b0387670eca462c47f88e70ee21ccc3c19199177936061ba83531b0207ec57b52c7a66a2f626c0c5cf0a22462c48f88fd11fe2f4446688e70f1e1dc439987bb0f72179c35e8bd7019e360429a84aaa47f066c0dc83bf2ade0792379c17706ea1bcc91f8c74a4eb15a42ba846ea47f0dd437981771bf657f40ba83ef209d1bce91f873306ea05dc3798c7324e3464493a9322a47f0fbc1ba81770de606642c48353247e31cc2ea932311fe239c98781b300ea49c46ff891f1b921e3c0e595b71b0d49c61a987730cf629bc5398789079a581c3c187e10ace15cc3548d2f2672194c2378de2a47f0dd40bb86f319de0dd43798177033231ccac28dff0f120fbc5378a730b120d4c99193b511fe0eac1dc88e7261e4d3c3f08dc90ee606cc69686f70cf601d43dc85b71a5e0e9432a89e5857a0a2a3c1c7e70f711d060cb953c8de70664aaa87410e6e1ccc0bb837506a60924a9e89e5247e0d4c0cc953d0b9e14942c485ed123e462ca0d88fb11fe47bc44692a911ca239c5d683f700b21dcc330843f138a31a4615878f03960f141d182df069a08fc431886711da22f43c186f30f8948fe1a981992a7a31e24f2d23f079a0f1c615956f13c948fe4e589c70fce4d3c3b387650f72466462a49e5a99a31a24f0c67b28a51d0e31d8fd5247e08fa0bbd27102ee0d4c9b5453b8cc255620bbc3e927ea578493885ed0a760d4c12489e513c22e340cc8177258e32eca758c830f1e072c1d182df2b660d343a1895312ae239c98792e30ee651940d785ff0c06198c01588f500ae165c22488671182204c45e84fd01111d0e0cc94eb19061e3c0e583a305be56cc1a6823b13c22794b1985ff11fe239c98787710ee6519439c87430cc623d443188ed0f061f1437386f305aa047465756338b361f1437382d5023a1bc465755b39126223444892e3125a254c2ff86030ee6166c38487c4a9d74d0444a95b2a58f4fd49a787650fce14ec1ba94eb19060bdc96354eba7ea4d3c2bb87890fce1f840bb81cb29d558c616181f882ef14ecafe927127ea2e340cc89e313ce2784af085ed06a6092461b95ff19061e3cb188cbb0fce34b42e685e726b617fc65382df11f623fc8278f470a0a223447381fd02ee23948c0834d0ee64ce4090805f10c223d2b18c199077e558c1a582df074606dc8c491a9109e0c2ca7c562fa682348a9fad5e124e20d4cb17873f0ba64fd2b17c53b1971547e3a38926a8af173ca2b5385aa3610129b3c23b069d31660e38c58a5171dc494a87aaa4e314ec5c7853b2a3e32da29dc35324e206e4af0962f26ce4a2c0cd853b02e606bc8d48835077e472c9d08e748a77066c6118c1b0bb605f429d53678336) (q (ReplayFast.packedGroup 6 0x16241ba8353087e23c43b9443f837612a42c48375087e23c649b92e32646180c2888b10887f12a42c483530ee21ccc1ba83e907de590c0cc81bb000e532447888ff261e10fcb2348f18b124c8c2ff85d318ed1696107820d051510fe21f85a5162223ec8c245a586a6066444896510b124c3ca3287710c6e1ccc299843f1622272463b918501021cd433e88fd18da49e49778c6e887f175499188fd252e23c4b208b54837712a42c48181000e0dd41a981bb07d20fbc0fd8c2b033217549389323129e1ccc47d88fd11fe05a4a64888d252e239c9878cf30ee6519403a85a5087e33a4478c77f0f4e198638890cc887f19ec1ba818113fa27fc00383530f2a0e8c8d883a5087e1f7c16f86b50a9e34bc1a6865b28a516962db843f2c6d11fe0258550887f164434d44318096013c2a541c18e6649c20ddc4a90b120604003837506a609240e0843f0862519498788ff264606ea21fc199129e06ea218c1210a6601640ddc1fb1855016601581990b1217b41a985d524e24c8c0b588fb11fa23fc44692a911ce59443b986370b4a23041fb866100b210fc044880d101e10c43f988f1037611fc46494a50f021d222d2c5a30f8a1c2c1f78f10838306041ba81fb19e90606254800706ea0d4c12481e10b0e066c2d285d303020704adc85ff11f623fc8f788e7261e1dccb2381b30cf600ac63c81b902d6078c0fe96050242015403a8a7f150210ec2c89425011237e4b2b880c8383060425483752b722f820c0c375030212a42d285d307de161c00383530bfe4efc47d88ff17aa47bc47394cd0ee62f4433d83c7038206e45c041c1a99a2f443ca87df0ae646c42c8898d13121f0cb0d8af70dee0274697841108dd060625485a50ba6066c1f785870bda001c299837506a617fc47d88ff23de223498794cd2ca2591c0d981c107562eb4b1b85b50fc20fbc0038533095217b42c3819b06a616942e985ff11fe4c3c0d988fb23de2234b28964703820eac1ba94cd175a0604b1b4bad8ace16443ef879510034efc6e14181800e14cc25485ed0b0e066c1a985a50ba617fc47f930f036623ec8f7888d2ca2591c0e083ab02d2239c3b9867b0ee21cd439d873307de0f642da87df0ace1d943b3854f07f60604106865b2591060603a802b299a066c124828b04760d340ab82eb110e21fc400885710ee060410e81b920d2078c09382dc8b4b0dd42d284a917be0fbc00383532b72381453d8a7d0336161c9df8de70b22594cb2a85ff11f623fc8f788e7261e58dca6691912c8e16d46e6873302d20f1c8d8854f0fbe104469a45a58952161c003837506a617942d2956d2b72582447d88ff23de239c5d6960528d95826ab68375095256e49918c78ab73066c2c383bf2b7250caab6c0070bca066c1f784a90b0e0dd41a98be1077e50e4adc85fea87323ec47f92a911ce4d043b8956d17a150ceac085fe8b4b0fbc2548587000e58242e896490bfe50e447f41c180564f9c0f485a5037207040df8055118206041fb9432ac9312a42e880070bca0fbc2c3837513122634696957517a1582600385e507de12a41ba83532c1226244c68bd71a5a2f442c394cd277e213c5ea88e7165a4bbab04c7c307de12a42c3800706ea5824a1c884f11fe17fc301859d264613eca1683ab2c9150e62f29438ac131794a66884f2873239ca1c9608acaf03fc3f956558ba617446f74bad8336161c2c896532c6e254c47f8bad0bfe17446f8563791ce4c3cb1b53bf8b0e142c9df9338aca7164497792650e6605a446a5651840e082c1a655dbabb623f2b27c67f258d59362d084d6ac97174c2fe4a5f842608441cf8a5e9073163c3428081036620e4228561bac362f82b24cc7918d231c437f91b0a97f033c2ef94beac8f163c0d756378b1e58dc8c8564591ce4ceab1bd26d035d57a6328875aa3d31b6c15b51ada5ca58dc97846cd853656dc1cf879705f112a68f495e906ea2f7453c8a75000e0d4c8d68e010bca59146e5878f07de1b3498287bd1c061ccc35e81990b1e14aca3b9369232202040b4892d125e37948f792a9119a16445d6854b24ca33c42008ded0bf2072c63a85cb019e177c23a84a8ac8b001c1ba91ad1c0217948f495e917ba29e453a83530d9a380c0cc858f2682254c473930f0ee206bca5d873302d2511c6f246cd87de4d3c3c486cd0eca1d9cb1fd1990f7946b68f495e906ea0fbc8d68dcb2c7e380cb219641a19a44ecb2090feac870bdc397872d0fbd59061a28383213a42b413c9640ac7f0eec89d51ada3d257a41ba91ad024207f40e5963f0f2e0be41cf829b1b11590615d8fc1024e4082b1fd5b71b1158f63ca87df0eca0be41d1963b839607f28d6c3ef23d257a41ba8007003600340e6963b19e2468c08e8df52c7a380c3ca91ad236158f6866963d12a65292b1ec12117ba06642c7835311ce4c3c3b881b329761ccc0968de525de03bc7ff563ba3d20484a9a5639a5e24b940af9637809a061ab1ac5b50b6e0e928f4c3ef23d14a2614d82b2a3d30dd40038a7514f22d4c0fd8cf123d220cc41a880b23de233449c92891c02179463a94cd27b6372c6968e02a51357a41ba8bdd0b1e001c1a996370ee251b470187330cf61a146f28591013a4bbca128ded1bea1b242ee847709e6128420092e508de16d42b987dea3d30dd45a995e917ba06642c7800706a6) (ReplayFast.packedGroup 6 0x84c1cf90910fce0d041f889c100b147ae007801d01d943e68f582b2a123083c10990909bf3084c87c447d8fce37e423e93f90ea63c429fcc7e7269e1d943b38df90f724664b1153518ae6159c9a853c18ca6195c3dc535188de11a40a7851c9ab71a1c6ad4f9d8d0e311a69ec6851a792eb65d6826304ae09bc7c74bad975a09a41288f9c975b2eb47c853278cb20cac3af4df98f121f9c2f292671bf11b4e2f386d30f7949e6343841aa2630cec4ffc15f05f911f69a787e70f1211f200ac009002a06220c0c7e70f12060493389ff2c45425e2c385052b81005e3b382470dee005a842c01f002203d27e7c6851585005e00b80191a5d34d60208a7f8caa08d24ffd34f0eca1d9c3f3878913fe1ef40c08a3d14be42741a2913a94bf083c1238019233128f61ba83f093ff060416f934f0fce1e243f0908513fe08b469a818113fe1f9c51e832b07e128f60c089ff04424d3c3b38019048e08b42f385e50456484416f935b0b9a1f9c3dc82ab24620fc41948a5f147a29fc84b83831f9d425e84b90bf208a44c412b90ab8a6a28b253fd139070642aa52fca1f27ee2a5a4ffc5e503020b7c3f387890fc24d3c93c86a90f6a1b544ff8a5f14fd49e60c0934f0fce1e243f087b90ea649e437b89fea4f306043f387b90ea61ccc16f90850bce17942e6934f0ace1e243f0921107e20acc15b8353000e1ad405c8d2f01de1bfc0a4814d27f249e4976d2c90a16141455e52c9958613e456a5279abba3ee4ae08a33135e020c56152659526533450650858bca083410890850f6a0aca842c20d0042003c53fc189067129061c190ac947b44cc1c190a68f6f20944834181a10a1f9c3c487e12a9e1ef435487b704224d3c3f381808f6f4d3c3f387890fc21ef4354954f030229fc9a787e70f121f843de86a90ace553c3db89ff003a08345208a3d23d71b648f54a4185be0e7c3f387890f7a290436c87e72a9e4d3c2b387890fc21ef435487b713fe0b7c1cf8a41041a007453f91eb81de0ac2520c2e1148129fe16f839f269e1f9c3c487e10f7a1aa42b3954f0f6e297c2b685f723d61b640fd8181041e00740e88a7f059947ae3f387890fc21ef4354954f269e0fc41a98181138228f28c3c77b0d2542162f287e71e213f3e1a290849e230fc4702c00706f537e69a785670fce1e243f0954f0f7a1edc9e04df180b20dea6f0d4d703c506062b387890bca06043dbc5e50ea247ac97241818f6e007c0c04ddfa4f6513a540d5bf0ee51ede2f287891a5e1d4454087b69a5b0d645964bad84ba4152596c5870d0e4e642ff41818ace27fc52f8d2f003206024e0ca4f130229044e08aff8b0e4d42540c567235a4b943298a5e94ff13842e54a5f8042008c69749ff801e004469741dfabe63f520eac1d50b3a077a3c1c66b0ed11536288850515fd12a6234828508d506060c3802507f6152a02cc3ef09520dd402c858703022e64003854d17be174c4ff8be1079a1e0c2da85b70bc6581c3f08bd703f615dc37385ff15ee07e447d850701f206d4b1296188f0706041ba8059173212a42a68bdf000e0d4c2e985870f0623f447f88cd11ce1dc499d873317aa164497792e517ae100428286c9094212ac23a847717b24bd457b80cf170127fe1ba8059095215345ef858703022e641a9877913fe23ec47f92a911ce4d043e287c70ee62f4437383ab294a4cec384870b0e062f645ea90e321d2144c08e91b90c3127fe02c83750a9a2f7c25489fd8ba627262c385fe8a9b12a41ba80590b0e06045cc800706a617942a683c5079a2f445f093272b5650e434287330f062f542e892ef17ad15361ba80590952001c2f2858703022e644c6898906a627245f08d2d269e2f442b38b81037a17543c188fd11fe49ec4738b2d0a9927262c394390f0617545c047838f0617f24e2c4db0b3217f24b5c5d10bf923c62e885050bf910fe05a80ee837702e4077405983320fa42548589000e14cc1ba835300b206ec09086cd087e27244e288f118da23ec47e88ff0b22594c44688e7261e58dc6379191035e06cc2f2935b18ee0b7c39a834d28da18dc33192788d9b162428680810c064c44a3241bb86ea06ec588405983320fbc1f484a90b12001c299837506a609249389323129e06ec21f873311fe05a40fe83810396239c9878a5f28da06cc33d80750d9a25ac02c8b570f2a46c4b1e949d074a1ad48d185671a5e0b242a7865b05151b362548511095216241a98199264623fc98781b3297649c4473946d11f6241c41292a9036a06ec0fe894f02d210fc1f783e9000e0dd44fe89ff1bbe033c1ba8ddf03fa0fbc1f48a7f0d9a03e408e96251bc11b360e591a30d9a03cc7f681271f9d29fe3738a7f237203cc7ff4a7f81f21c2c09b49ff83961ccc2f192f3260a159c2b48de703f252746f4811d294a37824fec8ff11ce1624a36867b23221ccc0cc930f036601d40d7816911f622342c896370a9e4d6cb1a841308220b7c1a6823b05160a6c11c443f833206ec254800706ea0d4c21f8c69169623c42ea9271129e23f447f873302d249ec466930f2976370c2c892650a9e461c6e2443f837612a42c4800706ea0d4c21f88f111f623f447f92a924f6239c98793410ee231e45ab87330baa06f4a5d8de925de4bb46f848f18b124c8c2ff8603162217442868c6f2ca631b221fc1bb0952))) (q (ReplayFast.packedGroup 6 0x17dc380865f047e3bac2f5c4b92c550e1e1c38f42843300dc7808b3703d20bfc10c82b305623d0c2f58e7b1e7117ae74785f50bf20e1c74e8e9b016a17aa74ec5f50972052c28e4e9b8e2a3be475b886d1dd50e1e35485f50bee19cc3804219806e2cdc17f8387055a3aa473d8ea70c76086442b920d1d333a6415e8e9e9d33198c11f805b05863a721c3c037070e3c0274bc5f50bee1ad415e87010586197c33485630e223aec7498eee8ac73bb47498eb8870f17d42fb8f3f1e861c4435a87010cd23ce201bcb371e023a8c01b82ad070e158c3838e991d2d158e2b187071d2d158e0a585629d3317d4383870b0ac6147c2328f62870f0ab41c385638e1a1c1c7ac438785fe00b410b885d10260ab41c3843b0ac63a64090814101121c1c02a8eba9d3317d428e456381d217e40fe43878bea3b14074851e806f0bfc59b8f011d463a640f482b3006e215c42e920d10d622dc4098e9b1e62191c01d83870ac63bd42218f3509723b1277ac5f50bf210142478ec51dea048409381331d6e02d408f805300d635c47754ef581121c340028ef91d9b1a8c14b4ec58bea146a2b1c0750bea15c42b1846b1d2312e40a6851c870f3cc401d86470d7a0e1c3868ec5097203a42fa85f91df23a44351924d052e3adc05396549d8b17d42fc870d0a363be474886a3249a0a5c75b80a70bd704f4b2a43879e6210ec20384050a4a175c2f58ef50d46493414a8297000a02cc0588d710e1a129c46588a1070e3cb475982c51dd13a6e01b870b1d3500de17f8217006e086274dc653009212fc2108ec50d4617e442b886b1d353b1677d845b0e1a3be274dc297014e03bc09082dd1d070f640ff40378c8a18ec3238635004e00b401b8f31097e108474191cf1ed2243c74d4e839d06118c7664e99840a21ec43b885b10d6086c10b8219000600b401b86350c0e18ec32286411d320ab414b8ef71d8a3bf425f85472bd53a6674c8f629ea717dc3f44ecf80b635c275ac5f70bf2331c1df8d529d333a5c7678f731ea6151c8804e9380b608fa73dc6690bea17dc35487009ae3199411f4ccf8d465922625c6d10c652cde0f48ed890ab016c331823e83d307a41548ea283d307a47514841837217540eb449b8bea2cdc27d8b3a83d33c041108c4b03d2126c42095b910a921062fa85f71ae22cfc0a680e9027e21046b448558bea17e46678b23029a03a409f8ccd108313c475b449b83d2312c1578221045a08ac2f585f70bf216bc2b18d7b19a62cec0a680e9027e35946278ebb1cf63adc24b8491093606e475a9211077e50b4426927b1192075c3bc816926aa35e20f4cc4b044221040f481c31d260ef40f3885512b24d02749c5f71af6070c1dc85870bee35ec2fa939f1ae135b62be957083d308842fa85bd0b7617dc2d785631ada35ec6b88d5309fa0e9c1d28323064a0eac978819b03d235da6b6c2af044216f42dd85af1ada353c1d383250f7e066ca4c8d789adb0abc11083bf0bea35b46a584fd1d2635442e98779256a1802749c5f51a9613f42dd85af0f7e1d546a685870b9e4e7c2d595d49adb17d42de85bb0b5e158c1d38323064a1efc9788d6d1ade35d427e819b03d315f4ab892b903d135b63bc92b70ab25172420c2af044216f42dd85f70bf216bc2b18cd719a6210466383a7074a0c8c19283ab0f7e4bc4b2c48418bf2088466985f5199e13f44204c4b9dea08842de85bb0bf23a4c0a48e9902565974adb965b1896210661385f919a606f42ea88410c01312e2fa85f701fa35c46b693d5189559762fc8200acb717d42fc8cc701fa352ab2cccd119aa15f495b4e99855e17e4b2c82009d273bd4b2b82af044208b4b2c81271d2e1c1c3888e9910ca3a4ab2cc3d9015a22143508f3eacaf17e40ff565580c2047ab24c0ad110b221416e56418066085ab1ed243052d586e0cd83bf2ac60d42b0cc3ed234558261869076ac0b098c1348fa4abbb0ccc2a3833081ab00d420291f301a956fe0168fd4aadb00cc7ea554fa3f21084021828ea99311748fc4885910a0a5aa27c0ab052d4e7e07e84fd273e079a26cc42909ee1362a1ccacb159200929fcc72905f14d3e31191a0887f00f409e843e9ca71414729518789e613e472a4e5389f6142c72951058d521b6a881c1450a414406231864d0086108a05ec15d017a0092855c5850c0540e65f992ef17e9255627d86f10f8a25544ab88d925c6135c2ab85fc9383175495785fe921f010c326846308411ed689090b50e22447a379c6af0caa0aac36f447d8d0e1a146ae40f58552011c07a41818d0a276a00ec7e703021ee400e847d0f121ef42f287330b9a1bcc1f88353207a2702379c7e703021e243de85e5000e0fc20c0c90f0bce007423e86290c3a1b7c48785e5003a11f401187b50b6e06049a787670eca1f9c1f883530de648c481c91b705f940f65968a2d137e55044be5039804600440c485cd207240f44f75039804600440c4903d135e2b7451981750d0e40e281ec3fb165a441488190ab207943e617e8338938326bc4f793c315b9243e00e847d269e1e243f387bb0c5218743b389c1121e0fc24e0c1810fce43fa00ec01d138137e62f285e724210076108820d001e007487c8211041a083c158813f059927064e08181269e1d9c3f3918708361a1c6fc509188761a424e0c21303021f9c88081810422) (q (ReplayFast.packedGroup 6 0x57d688295f50db55a869549448ad37172c358969aad3f17dc3ca91e107495a76040844cad371bfc2464d99a5e216446cc56998cf654aab4bc20d06615a561ac936aad27016414656918b1e06cc3b980752d1f19ec146568d8f7e15262c88548ad1708a419d56898ba24fd2b43d17f27f2186c31386df0f7d4a5694a876ea703065c9c05685876a0eb4681491b92361dcab41d2c50fc94c760e183af26395a063d394ed8b3653b2b3fc73f2cfb1b243d148ed8f8e16ac9f346c78d8e1b04476567b87620f7cb2e56798b1e0dc43b94ead8b1e3ab2b3bd2950f4159d6b3a873f0e7a375ab3acddb0e8a3922b39c3fd0a5a15e2b38c0df01ca0092b37c43729b14a7e3f8929e96df142428284f316dd59b64a8889907193e7629285d71191023e4f189e7004902363428f9c80030234000808ea37b0cec198872905f9045e08b91bcacd70a8c14d80f0a8d7044c28b946aacd31e143788a18accf1d9417c56658d921a1428184770852236ab31c1130dfe13a2b30c5f1255223942d187c6a3af1754a1947b5a3ae1ed2b00c5dd2c014a660e19298aaf30664abc54778b1e4ec2a34c58f28ed4ce62c294688eeb163c3ba525b8b0a4ce28e2c58f24b513862d984e08e8f1d1c8e2520186ea4802777c20f1ddd461e27d9186acbf192c432560584ce5812b04c2612b7d51b61889608a8cb163ca3648278b1e5192401c5291005056629481588e47149c391448187f212021fbc3f7104d086e334923081eb02e407a4205840a086a47cc03511f14e762c8939cacbb1e141d887c6acb71e3c933565985de4beab2ac2df07220a4415a4a178bc2285aaf9c58111c157ae0be951ca46714ac91955c389ee10a426b55ad8b96138606084e09e873d0c19d48e1a50a16ac4705581839617e43c785e70b95136623b84d8a8bb0f2c00e53d387f60ff4312861d0b224f4a8abd10f060a455a52cd45d14b1555eaab8a730e7a29f2ab8c6250c3a1a4aaabc7450e7e2b7a949c74725255266ae18948a8bb1b2452353ef92a24a5c3d053d388d211ac04e8692a23f1cf48bb509fa23e4374129909ea73f17243de52578d0a267a84bc5d1212d23de5d6925711ee41741308fa2872f0e5c2e553558f1e1ef295ac5d109e211dcaed8d6ca4af2eb47d69063049e422a81ac17920694806110828e9eef0dc4b234f7384420cca085c10b0916139249dc29b045a0ac23d5c58312751e8e3d1859b0f55366e2c38d9a9ed30ee49da4f63ab0218027afc59b0b564c6a7acc58f2b5a51b278acf151eee1c347af4f538b1e0664a368365125a22341a64f4f867619447a1c3310e521d6279fc3c312291096024865308493ce604895569e6b2aec55a95b9140904ee03a813a9e630b1c1464f2d842608441d34ed99db23d3278fc6bb0c6523d610388f49e1f495c1754a7f808e29fa785c64f008e08d2783d2432c813c0639082ea9dfb20444374efb83864f9a77cc64f0506010411a4eb784fa3ada77ac0891dd3204c42e4ed987b2158a74bc81f02093a3e1d98c288b7b16f42dd91b4806f00dc78045af853e0a747778e96806f16bc01b8ed9045a3a3c1378ef504aa3ba277ac03704923bac79c4e979d2e091a76cced904c23a3a753c29d004938be64183bb197516be7a685af0f3a3d4a2d7d6571dea0fbcb2b8ef51d4e16ec2de95b70b5e1eec71783e91e9d3b1633982469d4f3bd401b824906563c047538ed91d6e3b1277acef5006d3bde23280a29c5f17dc2fc8ef71c5e0efc6804ef78bee17e41dd83b91a513bd61248f011e3e09b413582531e723a3c75b8ee89de300cc0548e99043d3bbe312824500493bb633782469dd719bc3494ec584c63ce275fc29f05653af63f787ba966f06f49a94219966e08646874ebb90ae21ac9264eb9a486087a75bc66f1d6b01941234eb38d420a5a756c19727dd3aa618e83a29d4f3b64780824b1dd139feadc8c269cf7048c02a8084806f39fc01b80c92cae39ec15882210b7616f4adb8ea71e5939feb2b83ed1e991ea635286a72bee1ea273dce7b2cae0f6401b8f2d057e0ae416083ed1e2a3ddc75f8ef11d9e48049104e7b9cf617dc2fc8ea91cfe0ee4754d6570b7616f4adb8e7b1d693a9e2fb85f91d6a0ee473fc3bb19ad39ee1d5829d2cae08841ba8e7f1cf63b62743c48f0a3539fe2fa85f905760a1c0a196549cf70bfc01b964110b221e4b2b83750442032415b83d91cf60af473f828f1d0e48847878f0b0bf207f40a787091e0d3a8e09081fc9d0f3ab475c870b1d7939fe17f964110b221e442e8813103a00cc13e8e871d5a39fc74fc12d05b93a1e2fc8e8703f93a763d787589d0f02a406485f50242054416e80d71d0e123c02a80891d3710ec28d4e7b851239ec16a49ff842609044ff862d00493a66af980d29d2f00643194e91903a034a59bc3bf077633da24dc5e10efe4f4a1c3c0571ae108661dc8e1083d302b414b4037966e07a417f8f01006e0864016821710ae48341c3849b056e3aa473d8e991d4d126e0f48b371e0200dc10c82ff005a085c42b920d10b221e41c382ad0935158e2fb87ee893717dc24d82dd07b23a5c3f78f768937049c75982c31e850e1e03a820505660ac41c38f431cf60a2c24d86a91cf617d42fb87010cbe158c47a87151d223baa24dce9d027e126c74d4e9d824204cc74dc5f90bea02d408f80530d52) (ReplayFast.packedGroup 6 0x120c58057e9aab24bbc0b4961e89c712e425884e2afcf001ca9557e5a5de3012a63c0fd298d5adeb5b834cafc75194bf0c0072d315f7e1b98b2cafbb01d490054c7a98e157426e57dba8ca0d94b4c5281a5021db2289c4830a2653d2becc36d27654cce31991d12665271642891ef11b223ec4e257978baa5e5c2fe55038baa540c4204e3189f638c2bebc1b92859410e821918aafab577c3495489a452522401257d38de2323abe8c733212d4f1e0cb93c6af9f1b6407496f2a78f0db49e357cd8baa4fdabe5c00f0042061abe4c3bf2c2120ee2c783730d0e20ec9a457c7ac724beabe2c7ef2cb55f0e0b49214af8324e499d57bf82d25b4abdec4931f39523ea2188fe8d1f179c28c809d25de102c3a5846d0d1a523c34757bb8e66511abdcd2f10aa216448fc57b788321542bd3c65324214a7694e97a707c1063e025818e8807100c56657b581d252cabd9d20d047d5a1e0af9686af63142c3015771925a5dc449b53e18d0a4f82bd7c16925b15d0e2809742a9ff53fc4545501a7b21dcc2cd9500aed3179c07486d92ed15eb60b48930af57088c91457a985360b32bb8d2a925c65dc2bd3c8a524f64e9abd2d2af0c055e8e12a8386af431c2c3e4579fab722e4ab31c4332cc55e761098211073d5a2647f9688a88f1794a2353718eaa4dc2b7cc5e52df1477e8ef933aaf37032442055338efe54cabccd7592f2f23f493d9400af2b0b4c035c06b048d5e4e329865125c95e4639f94f2af1f01140c4578d853a4ddabc5d4072f134b549d957878b1e0d94a85578588ea2282bc1c22125110cb6aac832d25dd5e069b187a6a5231454948577face20ac2bbec7330a9d50862829420a6370ee498d577bab26569272cc50b09f63962bbcd777126d427e93c909f08355dde97189fcaeeb1cf49f952938bb24a4a98dc5d32635593ea3287350e76593abb9c06100494eae2c593aa843b00b410e5771abc61f1abb7c3d12e995db63ab84170aa15dae3a78730a817502c3d157698906145426457678c76087abb2c3d12c395d8e1758609043d5a065bf822116f9538e8fb884ea49352c4077405188264924a58843100a1211636485e1019e14240ed8845109223444a5968089df13bca71576191f65d748d353598bb24d62695c35f1a555d7e24282a50d755d762ce85fea9fb1d742e285b529fa105c32884c2aeb71ddc69c57598ba617fababc5d32b83161cae057558ab21dc2927c54b249e4bc2969c5dd25a55d4e9b181daa9f31564a7c57518aee4a7aa54c0cf2952580aba7d2d71eed5d3614d9634ae97161c1af89429ab71a146ad573d84420ce2809d73d0b953ec67f68fb10246404aba3d7472be23802ba4c8e72ac15d1e17f95f10e8a39caba2c7530e9a18caba1c58b0bae100c29b876b08955d063fc881aa9df19eca7753c985660ac435e93c8ae7f1a1c3b7480990121dc2b9ec7952d3e0e94b9dc6b909195ce627a91beae6f0a441c75485a90a5332b9ac68528c94e8e1f293a31eed5cce110837cae6308b415943f7847e0fdc43447bd8f1a1ef2b97c7332df95cb63428dd0ae5720644075729914e0f92b93c55b11915c9620084a0a52705e4949572386be1dc2b90c6490d215c7e23b8f9ca3ef0dc4473930f112251948c88f7724c60d2c1a7872102ae47da430c8f500ae21823bac7330ee947de17591f711e92206431888105d55c763a9874d25895c6e2c788a3114e2234473930f0696464418581aeae33145c8d9571785220ac23dec7bd0f761d2c8cc571588ee06d4450855b262918be30f862f0eb5542630b9508ae2741b48778307207d5c4630e862d0eb55c3e9308246a24b189431687692ce5447630e86250d213fce8928ff3093e4472b86d2a90f91534e02794d291d72304475570b8652012c11b5563aac60efc1a548eda3de4aa4476570980fe3ab2b83c4650d315c1604e828cae07088419d5131a2620ccaaf3c7c70d0e579ab80c43724655bde1068211056112ae147868f2ded1296252859909555bfe1dc83bf1c595bf68c8950529995bee11082b0ad731f9cb5c56f98eaa3662b7bc28f050e19bc8d056f580fe1a1c8e256f384420ada69ec6871a79367622d8d9cade3057c18f82f8add3057c1d153598b024d62890c6492dd248c285cd0b9225a1c3489056ef86b20d945f056ed8caa08dab75c6af0db55ba631086daadcf5b7caf456e580c2027a9f7c77927dd5b16157861886d75b145ee836b176d5b8e85c91250e1644b2b60c049242144beb6f96c0a17b42f4897870b22554fbe9f79448ad4f1ca4b5356e18ca2194c2a856df8c36189c36d56dd8b02162c72e56db886e11c2b6cc73f2d555b5e278896aadab0d64a0c56d383365a241b293112c8d08e632a8238ada3066c9b456cf85364c22b66c0b901e10a8615083a4ad971af415a56c98cb208dab63c35307e15b161b683731a815b0e92c93b2aaa7554c4a256c18ca21d62ab0c84f2ac15afe1b288e7112246441a596bd8e665aee16f8334ad731e243de56b784765a42b5ac29b059d5ace1e391b0ad630dd4a9556a1a3824b02a60d6a1127d51be9008221298202821dec3bd28dd5abe1e3949cad5b0eac00e55cd83325732b55c5870bfe23fc4739496ad530d9446a54c588de5314236410b8866042a9dcc50108064ee42fe56a78cb21d6ab52c4e709d610cc29056a38ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x62c648692e4b15f0a3c146822704825222a04c68728115f8e9579322af434aa4bd057178b124c8c47f930f2af158f628e92ef0a3d53e63508b29015658f2a2ac21304220ea2869c7070f45226e3bf873f06d20b8444d859d26ba4d9449f855928a9226e1c68d3729f2226a868c73f0e8a3482867d0cf21a61c0c8685709a3e6036ab4dc7d305a9571eae38b02843b191410e566d8bee1f3cb4d55c78e7a571aa06c68706e65c22a01d1d90d314636a01918d228a1c0c8a35403a29245443879154a6b31cf4a1f940326b1444600682fca0db444481f506ba0da0c14187906aa0db41b418490eea22350348884b71878e00725b0c02524520a825a8c35524e52ce62f386d9235d2ca6320956c96370f0c51e4b0396e22ca458183650332253c58d4b2996060d942c78b2916c22c6c0b98b5116e249c499185d5165a1ccc47f8b3911ce5f8aa0dc6c928354a369469600a3830324b8b4b73a38225aa5acc78507760b84b369340968b1754aba43a18efe0e82594cb712e962ca41af8b71315e161c2ff890711562dcc1f083ad16b22d14c55c1cb315562be5b885d516355dde2c392b696eb23ec95492a696e72dccbbb8b75300f1de497fc35f25fd5dde5b9977716e22c0c2c4980711f647bc5a283d10f2a2c6c14d83a52336072c5945777aeee2d6219bd43f02d20b7c3998336b15b1de4c4f58ab879e46da94ec36702e60ed494e58a99272629e45598a4aeef2dc4bbb98a586be4cf2c51c5d30b1253fcc425777aeee22a2c50d4cd0efe47bc1f1544d83325132c4fc35d25fd27164e2983311f55e961b385892f49557eaaf87e4b13b0dc4983527782e60d9c93b589b8b1255e2c4cc0e301d60092c4bc4f112d6539447d5223a4462412787c6070c223c3c10f56e1adc2154497884bf0b2252ca78fc52d0a5e16fc2e08f1e83d31a840f45895892e110c20258938d32192ca1483210e521a4caef85910ebd5d8e437885b11065d8ab60c64d2d8162463278eeab11f48ac123806f0af162361e1961ca0ef0aac77c5037a06e40bc83b830b20d540dec46903706124132c46c313060e43f2335c66b0d2520be01c882eb1171c94396833882ff055c0bf586b805e61ac044486990d221d411f8005052d62262e481f8b10f0f5437f811d2ac962161ae933ca5b70d7496d534d8b1a4d32c41c3cd003920be0bf882f0811620683c904f060e43fac3fcfc1088e450ac3ec43508dd0c9e193917eb0f71c2c3889178b0f305740e858778de2136ac3ac5cf0ba217546535873a71e3352c38c19b1b4161be66a86c9199961b60dc92bcb0d73ba410258698bbe17847364a818b0e2a02c33c5d5108249ec47e8600b0cb1774aed4de18372161c2ea8de0b0c71cfcbab57978b0e5e5ac30c5871b41576e23b84f10d92576c30047b78f6e04dab18c3d3039652748d885772c6108ceb7682b50465617e8e19406a9bb161c34294dd0bf56176020985b8c9e08dac2cd85921ca1c2487158598e1a1c2c8b558578e520bda0f5c1c303360ee40f54ddf8bba033c6ef95a4b0ab015401481230111404e1e981cb0f2a17dc80955adab5a557ac29c5590aba113ac28c58d0aba069422740518b220142c27d0fd20ee0c04888584db0964aacb2e584b8b0e180a26dc1b52552136ac24c58f06e21dc2b64c32b2d91611e131956cb08b417c837825720ad24860b9893c9233174428386008aaf246449081b525c6180430185990aae135aa72c5ef0ba25392c21c15d030d37c66f8837889b7522c26d584191f64aa4b2e88ff03320ed48fb583f888e101211cc2ab047160f6455933cb0770b6c9c995a2b073065c37652b9a99a4ae44fe583787564af2a6dc5d50bfd531e0b493ef834e11329e8c5d30b0e5124aea93ef12a61c3ca6d49c583861e149e8860290a306d48f794c689bb21444e288d90aae1372bf8c5d30c0138167028378ad0b0eccb4244e18b8e1382b6ec57d2fe122f62c396dc8b3f167c45e45af841e16bab1bc3652c6d1ea635087a89073143c41c54978b1e525a4ffc15f13fd594e1b29652aadf067cab7559b8332566aa5cd4b90fc5121624286baad43174cb5097588ec30c943948760a96b109ca5a84eab06b174c45a5833a5520ef2c18c19b234d1bf637e84eaa6274c4c301582f87a253dac16c6e72ff560ae3bc835525fd60a615a96ed0561609e121828cb04b0ffc1fd84cab0471de43d35337a66e06cac10c5310a5e0be2c0fc6ff2ff5250e2c4835d1285607615180c6b02f20cc98791ef11fe605a718c50b1c615a2e1ba968ab03714449345819a5c6214cc0bd3f50b3a4f9a7afc589032e0efca198f5f0b3a469aa73d4e712ad601ebac9806b02b1624bac577186ca0d645e957618b0e5dc2476cf5f032e161c4769760acc7145cb31410b8a2e042a9ffc67b27fd5f662c397d8b02708841984d699b6208846b458118ba64d7ac07c35f07660f92c06c371277d602e27d8df2b013121c063557d8a5a55f298ec19706e24c72c03d18b0c0614445b958058a22180a09dc0c902755c36b8688fab007216cab658018d0a1c5abffc4cb098e120c28f57fd8a5e1d7ab4bc2132d2d5fee08997f98a2a139e24184e6afef1b643df57f5a32253cc5e957f38e8a53ca45ad1c10f4d20be41788b4afe3173c29b57ef8a6214bc17e57ed86d24d1a9b6c59108d117d62fa936cafd7) (q (ReplayFast.packedGroup 6 0x56924b8c36512e20edc55a84fb25262a024b8d36d12e20edc1fd83fd0cf61a14552809d156a11bc27d8591156206641b2882913ad4db64ce89d7156a161c1db84ff0baa17f447f930f11ce04841fd83fd24e252eca1e94650e662a94558867b2c7a4db2076c4c509861b6407652938baa275a878d59d11fd41ae2be93b892e713dc4b94e1f87960fc256cd4cd13752b5e835984e95ab539c9a04ad3a9ae5452554c77f0bc25694a0387a7006202ac546c0d723f63aca524c35526010ec61d88a4894d713c4a7288fb2fe129263c286f10f95289e17083ad21e128262c78e1f3149277e3c78abe9347160c94943b79346289c5548ad50b12292456c83b7286e2b5a1dbca4915b2268c5138aa915aa16244ef9323076e23ec47f8a0925524c3c5358a8d0f1e2afc2f28ad3287705d496d4a6b944e59745544a4995aa268c52489df033229aa524d43b2d562a343ca8a49157d5aae4d18ad50b12289c5548ad72eb2241c4559884a877289c0ff4a6b9346289c554837107f654f4376894f15a629ac0b485e5287554cead4873d2a6624ba524d76f149150de1da92b6957f17e40e5957c944f289c56b8abf14d650dc2f28ad513be410c569543793462afc56a8a6b07f6004401189df030e175467296ab286e2b4a55fcabf15a6268c0cc836515aa54f44ef4abf934606641b28a2715ae0fec2f287550aa2277c0b49920944f268c1b2992711fe4c3c4738ad50b0e648c56999250e661cfc53589a33252164455f93df28ca289c33d9916b2530fec4d1854f02d20664b23592793be242c56a592595aa161c3b8592393be2b542c394db318f631c47f58d58b0e6352c90c94f15a96176141985cb23f17042dd8578a7c716149f1539f8b6e4e7a9c3c58f06da4e1abc4d78903a964762f292e4b237053407959198ca218ca10ec30f043953c6991817329e11d8632c8760aea309fcb6455478d42513a215c4290856551aa31c57f28c55c6e97197f0ab9f06641b2964726222722ae6c7850f8e523695589c8a8b3081c3328910a0b33e5412a9058a7234b8c99152df86c62a026dfc6f128b122561dd8895268136ee2e8934112ae4b8c27886009b6f1a149ec4db1914e0d7cb8d4daf800e106a6d4c42909f21bc4a464d9581021a14287933b126a24dc8ee92591b6133960b985db1b3d319612690b6979b05cca004a5785220e4229dc53b19c9225644a95ce8a7731945e6853b03f62f041ae8dbb2646241c455933d1b2a295c6df8b4987a6072cba8932094af2f341ae92de94ab0664a329391104d14ee5e68dbb0b1217b45a4819914ae29541b286cd1b5264646db96530b2236bc2e891830a0e573447d88fd15024604ae08169119a01ec03b87330a9e100463280cf035a05ac25185a108f614ec4725919979a36ec1b281992a7a3192c53d8a7120d644e35e94acb20f641c48c51c3819e24648e181d49b170d7c3b94ce5979a163c6728dbb3226362c63281ff0baa4c8c47f88e706ca49c4a3287330cf64fdc20d991780b254aac8ad3f70835644e5e681970dda3192c88c9072e4f22ac96756698de259a43e255f7abee5802b34d6692e4e2542c87c37126f957b602c841aa65316349944431886257b2c86c68519b9642e1ae93c2b21306e43d55907a386580ac82c4650a410c9e3948326a5434a84169523d968e02047d95197911a465a57fc35715fd48963c592252479528e01f94a2b2071d14445c359111564061ae819931ff4f9496ad2d5269160fe017983eace7006401181a32ce563f684a8263210d63ee0f188fb0ab217f2c7cc519099146a60e191a8b1ef16249d8c199276163d642994ccb1e7007c01181d12af944463aa85e5242a1544bdc951722220ce2c78c3e900394afe1d692bea70f06e40cb9386a3e3016c8f881031046219a6cec4b51b3949160249244b1df1934a5958ed901a0212c75c1a70056022ac74c38105f948de01c92369e03055c78058e78086545ac29d20d11e91f060ab872106161f02b8dc72323ed58de48588ff261e163c96d534d87c2387e453930f25b536c6c29934c8e470664b8d42e58e720b943914d1b995a0f641af8e6f1216346c483983d1c3d346e6088e3f195a0dc4bf18e3f195a0ecc68d81cb0756304499188ff261e06641ae93491cd64c842b496372e9a36c2c72c90d0a9d638e0cc9636b1c3191c203951baa360812425c07b109512462488495026d59ee1b8967a88ff013c23f58dfa89615e2a45d48b2b8563762f386d926a9636e0ba8538876f0edc9da58d98baa4b62b86d70d2645635e3fb88210205635639e945691a7234c3d356d986e25f8ab0bc5e12db13dde1b897551eed52e6b0b94b8b1a7061402858518e961e3c8bf83a2ae73004c077444d8bb605d40eb41ad8bbe033cb9c41ab889a05a40d581ad0ed66142c68c1bd2c05633e9bb92f0a6c717942e541dda6c60772c66c39f074a07349fc58cb8dfe1f82c64c6bb2e89631e47395a8b18b1af415946b38d661232b94d30f2e51630e207809908d55b1e0dc93e727660eacb6357d58c9e5f52c60c32325c160fe31c983eb17f072c3ca83d3074962f6906886b23e21834482502ba056409c2238f889f0300bc7c058bb8c921b6ac5cc3d5023a1f942e285c909d615d40fc58b786e642c2c5ad82122fe1cbc2e558b385622f02456c8ad0bfd367e3a2836d1b3d) (ReplayFast.packedGroup 6 0x283433d8733140e068c9779350834725ec01183fd0032068c9199735140d4b262c385d5291e17f20f3c1b903cd20de1ae883725b549960ba96c69f2309b41338f9089df161427751c385f20e8a8b2c5b5223f16dcadb4fd182ea273a7bbc6f129151a2634493bc95b30f443ca85f707fe14b4ba685ca959f03a436c93a4880715a420149cba60623f2481d529073d214628e8fd089bb17540dc84fd01fa137442898fa8eeb1e5455f83d32e9906960b491c281db03b41c083b7034a161c3ba84fb120627cc2e985fd11fa23fc94b88e73022270c4e5862d271e26fc1ba822122621ccc523d19112f1240e27d890311f6612a481d1ef2552412c4fb988315b11dd61db838101da06942c381bd0baa13ec2fe88fb11fa47bc954927b20961dd45239373148e17541fd8a2503b2240c0b485e5208e15443aa8a82948f51744db4a258baa4e2a481cae7310649923bac1a50baa0edc076858709f617f447e929724f6189430e877512061dfcc08943f0e7a1e9c5258a73134e1af4ad280c92de61a4c88f868706e6454c1f7910c920717540de89b327162b7a3bac3b7034a03b42ea858709f617f447e9297148e1dd4b008a2513411dd630e8629148e1b6c2ea858709f617f447f88e711fa49ec0de83fb13664dcc53e81d903b605a4064853b12065bcc2c88a390eea153a523c5d50b0e13ec2fe88fd24f606f456789b3148e0762481c58709f617f447f88c5223a2b14342890327c65f7451c4a478baa161c27d85fd11fe23145238ac50d0a4f8c0d393be959f178c2ea85870bfa23f494b81bd0efe2b3c7bb87a7130a258435e80e93049447e51c97751459411e2fb9046a0971e14a4a4acfa6462b3c47e4f3b8b0e2d12566c16914d31ccc4e244cd8e7a2b720d2c9ef0c5203b41c083b70022008c31289af099a29a43808aeb0f0a1bc4a4a8953034a3d740c48add02ea412a0d2c8c511ce163c1db85ef223a3f3c9648ac31eca4ef43b98429034a2302266c3b701da2b344d789ef07f60ffc574877f166e2b742f18f3b099a252442395a5280e03240b49585098913364f785e10efe1e9426687332c793cee57483fb07fe18a430e8f3b0986131407486dc9e77178428c8fcf029a0fec1ff84cb0d7a1e9ca218944959f17841fd83ff24f64a5c0ed99130f4d2b364d789ef037a18a41c0861d159a11dc27985df157a2bac5348ae90db61b2479d9436957b17bc3c2966894d327bc2fb9883003a1e2450883ab31e60d942f2961115b9291e0b481752ab22b7a512c5d511fa49ec9b9929707f62b3c534877f27e65dd4ad294070e661e9c56580c902d2153c35e8591157a240c51296f3148d411ec4193b89eef17542c385fd11fa4a5c93d83fb07fe1dfc6ef95a513421e9c06485e329a93d762c884038bca0fec00880230806152a76cc6850d0e288a72cc9a70e7a26ca560cae70e7a2bb2535c2812e1525c616d83e481db25c41db80ed26da13ec2c3835f075a25e40cc86032f4a23ec47f89cb111a239c987834f28ca4e3c413823b0cf626fc03a89c314cf088414540ed92e203b41fd8a6715ba16444d78a09314a05a445395830a9d299e4f79901135d29761b8910e9443564c9f249c58bc2501c45ec84912964b02201d4d725c903b64b88a6b01da179488e83fb117a3f3c96489af13de451428d851f138a15443aa8403208d27164d783710022008c0c393e9114e0f9c52982d72f9e28ca45ec3b70b0e13ec30188fd24f622f40b489c531b225e24e2c371277e63644ed48bd91fe17941fd85510e661d5445e83712c8a23fc98788e71eee100c4ed48bd8bca0fec2a88755133e26341b49644880705cc53340ed81da4bb428d8971117a44742018ac306be0eb44e089da88070fec3429165080628844e288f094430044011801f003250e46b689c591fe239c1af925a89df23c4a6884ee8807100c56e40eda23a0edc314862514ba2b0434280ed0e021fbc88f8ae681db25c453585e714ba2b7472c89c50bf22b04342838107f600441ff8023003e00643e1878901da55f404781b71216175447e890124f624740ed8a212959271656e8381141a0ebc4e28ae70bee4ee252ec971076e297456184fb314e35b252ec97114d622f41db8f5d13de173c27b85fd11f6240448e8ed901da4aa4b2e83b709ee179c1c083fb07fe1a1451084cb01d2270a510c629003e1af436c8717054e1b9c5108a5c81db179c1fd801107fe007c28f80ec9db325c453583b713de13dc45e85fd11f64aa4b2e85e707020ffc2968023003e27dc0e88ed92b4d3d767ae8970a23f1bc48ba4f5da6da22f49648fcf0bb60edc21498a5114a229c93d88e7118a4b6422585352e4529ae316861d12e21fc45358759223a3d747e78ae9223e2b727aec7f1223a3d7456294e78d0a454a7aec3b712e21fc453584fb117a174cc5385fc94d744741fd94e714d6178c7ae95151f9e454aa8ac5e112164fcc47e873324f65ebc2a84f5daa2a26ca535c1bd223a0edc28d92ed1eba45ac7e78685158a2af43bf8a6aa9cf539c4bc551586e22ba49df8ac494cf0dc453c93bf14cd539e1b889ef277e276aa72c1992f0d535e3aa8186a86f1dfc2f784772bed4ee63c498f2a6db629c48544cd8bc21dfc1fd83ff287e1e9c39e86bd099a2b72510c3d5021e0b4a4b8cab512e22884be689d692e325c44ce52938192))) (q (ReplayFast.packedGroup 6 0x18a430e8a430d0663cc2f18a8b0db6625c36495db2e2a149c2948f510f42034437786eb25cd1a0e1fd86290c3a16d4b9a8a8927a6164428c814d0a9647a20d1c0ed00f22a1c9a289ce832b03b454b80ed032a2a1c03c92f9139d065607689cf00f206540b480ed076e2a5c27d9796832b03b403c81e1076e2a5c27d81950346556454989cf132a07f40ba851920a5068e0768a970b0e273ca6d88ff261e239c47d83b70bde2a2488e86851ed629544ca41958b0e273ca6d88ff261e23ec95481b523de068ca2e819515463ddc54441a3951618a430e8a9d0db61b248ac4195932a273c7ae9265152501e6076819500f22a5a0cac07903460654c558a52832b01e44f789af15d20654a0f8adc832b01e40d18195078a072c5038a52832b26bc5748ab5315a2d2457540a191ae254c6d44079834601e407681950142265454486cd03f625b20d2c19911c902860ca81fb10a226fc008801901420f140e586250c3a1a0c0d28a3d07e2091c34b896531565874361831d11ed21461db819503f625cc4df8851115a1a0a4b9c4fd12e522b61f780110046062439983350b260f142c385f90c0623ec95488ad0eee1e543c7912515820e740f9931f0f8922b60e583d92b6e046a341c9bf115a1a0a428c3c5039618b40118851137e555c341955514e6279cb0b8ade937f2afc0fd83c50396065450389be8a974b94197854a940f18a4312801905362b6450387e90e0228f412396b4940f0fec008862d00465c4417c8187075216d42a849bf930a2914366896693430c8c192855092cb004400c80a10c4a187434b823511ee288c4be86cd12c92586b8881870aa11b0e516897d2a5a28e20cac1fb032913661fd83fd08d2051423741a58c5a008c4b041958d8606541e281cb0c5a008c0d284d912c3555c428c78f2385136655f859111c106960d286c30e66161c1db83fb10a21644977854f25ca05a42e689610bfa23fc98784d892c313f4278897490a30edc27d8195034a1b0c0088023003e0064428808f0b0e258c30188ff261e0fec1ff852d0b9e1cf44f9836524d25134ac089bf0a6a001c28e911a90a3069499188ff261e2144a1e8b0290a34c8c47f930f11ce1754a1e926928ca209c516867b00ea480452541a58d8606541db801107fe14b4011801f12c213f40d289a70e7a35b44d988fd2b0223344d080ef031225e40d680cf0a6a21420d2c73307f61644977854f12f206944d046c3832a0f141fd86c30b22281c4c2974d25ca5874ba683270a95281e2c8858707f62854503854a942b05a4b544a078b9a5532470c3fb0022008c0c397110a9d1b0e36188adaaaa1dd693889e68d870654341c3ff0a5a1a0cac089b30c3a25e42ea89a70022008c0c483d90b0e0edc0fd918b11c2258447f898d09fa239c9d795c112fa0d4c7a1822102351a0e4bc89a70b0e0edc008801f13425b5c47e88ff11ce07ec0778961019e4ad435e8979134e472c9d0898d07b2161c9d7897d2de6046a33fc17528ad06560768995032a2a4c7e880ed1526462c47f930f132a13662c3944c832b26542c383fb0b22273c99188ff11ce4c3c50040798346161c07683b707f60ff43ba8a87132a0dc403c819500ea13642ff88ff0cfe2a4c2c8846f0cf64fa233fc77501da26542c384d90bfe23fc987943d139d13662ea89ce832b273c1b8858707f6175448588ad11fe05a40ba88e7261e2a4c93185912efa5d5203cca89150e265450a84f7215623fc47385872e46273c2ea84f7132a42ac47e91cb0b0e281c22398db152623fc98783fb0e6601e403ec55102d2513203cc5d509ee42ac47e91cb0b0e111cc6d8a9300f201f4341867f11fe4c3c4739297119a23ec0da837112be0fcc2f285e3153a2a2cbf6873525a611dc26c84a3258e1b0c05481952845285627b948f2155281e27b90f121551dd63ba8a07142a2aec4ce8abf1572072c2c383fb13ae4c8cbbb88ff0756239c98793210ad2280250ac775140e072c50a89f71216241c45589b706e20f841d58ac50ad24c82562c9f7121626dc47f930f11ce161c1fd8a00942b281c55f8775142a164456288fb13fa242c4f94ac5a55217e48928193254e27cc4d9890b0dda610250aca07157e285456298ad133d2afe2f289de942b0edc27b90ab11f610a42c381cb079e4c840c983b52cc1281e50a8a07157e1ddc4ef92ff156255ec55c4a15940e2afc3bb89df0eea2bb45608d389427072c1e79320940f1dd42c383b7140e284c5738ad12dae23fc98789f7287a26da509ca07076e161c0088023003e00645098a1513ba023cb6b917d91fe239cbf9984112f1285696e8a138b0e2a9c4eb8ab12dae23fc987943d1339281e50383ff0a5a56043ba83b70de22aec5738aed13ee643c4db4a0787fe14b4ac087750b9a18a431287010c5a18743ac87ed22fa2b04a46947f0f920ed455c47758eea2d22500d191248e51324e1c57726411dd63ca8abf07fe14b4ac085e50eea2774565890b11fe4c3ca1e89a08eeb1e5455f85e50b0e0edcb6b88ff261e1dd44c28a4b287a270a414c2f93101068e50880ed14020edc27d897b034620a450389bb25d223ec0da92a903fe36a45b88a149053068c1db8a1109f625ec4dd8f5d06ca06644148a0c834725ec1db8a1109f6161c1fd8a130ba617f447d88ff2552239ca528a150bee50c4a3291912e6a) (q (ReplayFast.packedGroup 6 0x3a327a1cef3041a0a0c7a18c651ed63e0424c97071e653e060559217115e21ac7668f409ed73d0c32183f51ed612641418ef3015608247c086a31d9a21bc7648f330646119478c92cb0e42197c3704f9f858a031a7c0c20d18ca3d027b5cf43050600d477980ab041a319432183f50c9e08247648f4106461a8c78c82970e4221bc45986e1080a197c7b2c43b0d293d0e7798f431e3a3b241918f191d6e3d4619f8ee69e873cf429a80ab11f222bc4358eb29e030224774c81328693b660a196e49cf70a04c2d418f8a5614c40c74e59887620c20c6c0410a5614c4194818c9cab010cbd34de1891e58a26efc27b24a931963348c649b5314d424f8daa98cb14bc29686492a952bb602a812701112b7e0a7852095b300f42968531016a5dca569c52b0a620622568cec9034e3a32563cd1b1c7d2b1656285090a0a2d9a562cb630a223952561c8e727bd2b06836946d205e0c3c826408b805a085c774808a87331a8c1c391fd052d0e5e1cc8396957f00a409780889577057c0c44a9db06a180a549c1cb2a7d2a2e3bc93d08a0f141c6ef4a898b0e5402428c03b10a12a1e0148e7a8cff15f433f4a838b1e513253fcb71208d29e62e8958a94c300ecc704a598b06636a523c63f312929162e8906a928f191c4a34a438556486210ec265043928ce1858f00945b1aa49754a2380ea3e0250fc643246d28562ea986889c316fc2704a0780825d424e7c2af14fd0316062973a8b3f0fe42cf49bf83325afa4cfd7232fe925ce2f2968c92db17bcb8a472386b21c8a4b2c19b2ac5257e0e7969e92bb1614bd8495b8b124eca4a3c03b08112486a5594cc91c3175456948d18bbe23442d485a72f02580a468c5df019e129ca5488d10b56251c3d348d7807a53ea456c2812d912146323938504091fd60248425097e550ca8b47cd8c823f523bad03321d9096612c8775235609b41358fa28eeb09647cf908704de425212cc2590eea095412b8fb48eeb09647d2825d216d0966129825b04b23eb2377c7750dde6114129825b20c51dd63ba98fd04be099c8454775a0ae4154136905c8ddf092c1288c648dd71534582850918191b0e5c48be7279e304234bc6412b7d1a0e9e78b088a4f132428f840f099513667ea86051d25133630d941287e71bfcc5c43b7ac022aa20d1d655056a0adc97d829f045a34bcb41410187aa1bfc08e94b931721f34aaf40ed8ae65112050c0a902024a3a03cc2e10772070c0cd83571242166c69b401780f2005c0ca407d8dce46e200bc07900fa0284008862d0046187400b875903120edc0768e59099a0fcc003833b0442068a266c4cd15d10fce2ea890b11fe4c3ca1e93f7145903b61f980ed135e5f344be43f3876e004401181890c5a18743ac8007067608844c280edb21203b21dbd5e12aae0edc1f98add15be29cc2ea94f087e719fc9e38a78876f26bc4d390431319068e00b962281db1dd456e401780f207840fe807d01da0044312861d0032068c1e38527076e5abcb598a3d002e1a4c1f8835307e61a0c05290e521463f0c12a8a33277e288a1f9c3fb27a614649a843b78a4e18a403e80a10c4a18741db867b0d2255c49e984ed0a32053436d96f314a64b244c243b781da068c1e385f700f207841fd83fd0c4a00641db859109b211bc04e82472d3659ca1dbc3b700f201f42938683024217bc1f989af15861a5c2c781970852542c1f78f2287e713ec48588ff118a23ec2ea85870bde0fcc540819b06ca0d8cc30899f12b6040407f84290896113c472802f010a14a43fa469786ca26ba341c2ff1f9e3b6492b85870baa17fc02c927106ca1ccca95452781da068c1e3879501420fec00880230c3a5c440c388e10aa2159c2c885b70bc65abcafa911d0a364bb4adb8a5922da45a41f7876b0f69068e31480a107f6004401186250c3a1fa438081a32e22061c47085510b22178c88e851b25da1b6c8b5916f0e0645c20d1c5270c52189438080a10fd2068c0764527878603b20d1c0110c4a187400c8a3d0d26091cb5a82d5046a050c47b841a80fb27bc4bc83b700fa028403c89dd0346276c2c389f32dae23fc98788e711fa4a5c36487a307f61cf44f385911401068e0cb858713e65b5c47f930f11ce23f446688fb12ba0fcc99c959f06ca593c8c8407d814227cc4f789fd11fe4c3c4bc858707f6068c399873d13ce178c03e41a3814227cc4f789fd11fe239c52340a1814201e40cac1e103fd028603c81952b7201e40ca80a101da2dc44fb85d5136e065c1e186ed07e22a0c1a983752cb640f20cac0a10c5218940768b710e022bac1db86f122b502861f683ef0c5218940768b710e0201e41db80a115d61bc44d783bf06ca445a050c6290c4a03b45b8870100f20edc05095b9136d02862c38b71032e06547ae80a129b623fc47395b92e6a2b1a050d11d0bde06044fb89db0de210a40508f65118106560ca95b913ed06562c394db11fe4c3cadc943d15cd03b6076819500f22a8cadc8a96832b03b41db8079032a068c54b89cf03720fbc27d85870fce2a742e985fd11fa472c2fb81e107f618a4312861d132a07f40cb938726ae37845308a93020203fc293877731e6178c54586db2bb6290c06496f3143e1a4c1b986871fe5149e27d8587153a174c2fe88fd2396273c9ab8a9311fe239c94b88fb0bee257c2f783fb07e6) (ReplayFast.packedGroup 6 0x3d0479b831d06561a7c33286091e323d1479787210c7a14d41fa88ef116e23e2309cd351d19055e0ab8ee68c173b843838ede82af055c305866f1dae098c79b460b82ae092412380650c163b5a1c4c52f0a620a6c1c490f88c23319c1df8c288c1709847464389842214bc296829f32320ada0abc24907123ad4746860b00a63bcc1c485231d9209ac137803101923cf47a28f1d1e6e0c7415d86091e323ac4797820b02ae02a402a83f50a6a1fcc45788f88c170cac746826b1e3918262df852b0b62534c418845b0991148e108852f0a5a1abc32a8632871319bc1c4826f1e6d0e2674686170492014c77982110a5a14c402080651d4e08d20e9c0531de60b0c0e9421f84ae21520e9c1d30712087c2918ed68b5b016c103920d0fe6183c74945238dce0bfc125821710ae217442c920d103e207443c8eb10152049402d8e93246a035c9108103020a199c8cd847709e6526c26b421f80a6087c779439984963b5a0e9c0531de60b040e942998112396479741d383a60c740298ef3057a0a621c5c2572e82215214ccf191e560d1477341d383a63c7210fc2bd1dcd074e0298ef3057a014c77982c11dce0d0479540538192087c1a981d305220bfc029833b05623b5c546885710d63d24aa38f3d0d5219443d786dc80a7014c192821f06a60a641488f4507163cbc43a876b1e6d0e2e29594d3106212cc22d833d9e7a1c4479b421f80a6087c78e831d1dad087e02981d307163b240198215042602ac14880c905fe170429585b11e3a0c8419e8c650f7e14ec29183991036216c372821f0c8a3dc2291c2db05b236bcc59439981ae1b2479e433d864200cc05582ff0a5e14c419e9767043e19147b3438b842a47021c4c03300623b0214cc2991e661c4c79e42999e66014c10981d318ca1c5479b405380a63c620e9c0531e320e2414c8325063a02ac148852b1dce3d047a28f1d04a6074c1cc8f371d1a1a748808f2e87133b5c14c82ff00a60e2c1c482ff015614bc2989641067b0cf442b438b81563c6c7718ed31d9a092c783433d90d663a414942999d92014c05582ff00623c6414c831d06423d0476b8f451d9a191475c429980a63c6417f8299067a02ac7a08f1d1dae3b349218a8c867b0c947a24299841e0a44297852d0a56074c1048f370cde09dc327869d1e3e18cc79794d30da22432104c7330675074e3b58f1c80a73b2430480330156082417f815703a63b34437887310b6085c10f824904c6092c30587ff00a63b9c7768f3683a71844304829910e23d041c1838b0702074c19e8f2105963aba19ec03302ae085414880c91dce0ac479583e90679074e0e9838984963b9a0e9c03307120e2c05582ff0a465904436885710ba216473e886b103a21e414b923524421a9c0e9983d0b591846304821505be0d4c19846099dae0a641c186110c263d4430446118c123d440558ecd10e61b9c14c83830c2208b411586430cde3a02321c20d01560a4410480c90b8616fc297852d0a5614c43198f1f0da25e9c7648f2b1e5e00c40ab83f50ffe014c7cf80248c23184420d826d04d63cdc77c8e8c8c2308841af852b0235182605586090c2221c43518ecd10de21cc78e881d01560a4410480c90a560cac1398ec91e8a00c40ab86431e5e534c486848f056a035c25981311e65190e39083f50c861ffc370865f126521c614c83830c273cac1638f408c23182414c83831db60b1c7708ed50e161c1c76e8ddf1dbd182676b829907060e2c1c08f1d1d923cac0ab83e91dce00c405582910c121b9c766886f0ff25e8c746804104fe3b6416846099e56083414880c90a5e14b47a0833d045a0ad43548c650c663cdc32f82570c121f5c7a4460981560f5c16581e11d6204948f8433d9e823cac055820917823d243eb83d705960784758812500b60f8408188a310424aa43fb87cb14b50a66055833d05323b5c78e832b1d9236a47a2429981560bfc019829902ae3b2214ccf0f2ec60a6219ec0ab0522082406482ff0b8616fc29685310c123a1442b8a8d1d1600c40ab887105d6184c308833f067a0a6443787f700a63b9c10786730592091c06382c7004a089c76d4e8b8c120cfc19e8ec3058e3b2a742c86b052518263048f409b5328cc438c7fd10e20a4a304c0ab1d9a21bc435887706be3a043048ec8951b00cc12f82168c13220c42d80ab04120bfc018815705d60cfc19e86090c26087c3fb80531b5209245464da9a44236a47558ed1058a3b6a740c70b1e6d36a654682771dcd2a367768ee690eb3bfc34ecf430802032432785bf0a5616c474284cb0d3a21d474a849f151a08d46d5804b0a6a3a02546c0c9056921d606482b5019216c420085bf099614ac11a841b009609ac7638da91e4d1a767428ef31e8600d40558e8d025a1a74793849f15191a767a182211d1a14ac34e8535034e2f2234ecef30c9e09dc74682490c8600d41fa820d0a5e14b443a86690c661a74773812d0156015ca27888510de2044744c35d01093a167798f430c860fd4055820d0a5631947b5824904ee088474588750a6a2f241ae811a90eb09dc1248ef301563d043518ecd10ea3b947408e85064651643908e889dcb02ac1cc8ee69d173a2c79483991dc93dae78e8f43041a31947798f6b1d1a04b401a80ab1e823b341cc886f1dce20443378933259610ec0444f6b84d6)))) (q (q (ReplayFast.packedGroup 6 0x2f440dc932311fa472c9ab8dc911fe4c3c462929724f6161c2f087770b6a076429687a50b22370c9df850b034e06aa42ac299034a21542f087950eee1cfc3d2894511ce525c5f641a585321e540d28c69190a22762c3873f2ef253ca43ac8b50bf91dae2e993f6834b069414c8b812bf62e3a31ac357232506960d2876b18e906963b582990f221e54642873f034a0bdc17090fc834b1e443c4875b0c6a0a643b5879510ea32141b6858f0e7e27a44f685c90eee040465885ef05ee0664170889d04925e449b2892d125e16742cb888d112e0b940d2929707220d3421687a30d4224ce4888868913b0dec87748758ed60a643ca8c3925363212436c17919211dae14c85230f2a1dac63d95fb18d51dae14c886d0f2a31a43b585d30b6a06641b28871185607ec4fe8b1111fe0554c71859118d921c60e1931a90db0a6442ac73f2eb51f462b491ac8ed70a643c887890f2a062c3ae82f71c0a1dac39f836d0e4243cc1708c828ed70a643bb8c7306ca1cf48ed472186da05e43a2904085331c843c487950532321c1708b9106ae1e4417b8523192a16d465e87d110aa57fc61d81fb0ed6144458f48558b221fae9df8ca08fa32e441ab818b1c0a40d465c476b8b1e56343018cb909fb638c47f4395abfe30ea14cc4fd05320e5439083570f121e542ea81732646253c47e819724f64dcc68044fd85321c841ca87890f2a01e47154299872a1c8429184fd0f121e54707879105ee0d5c14c44fd8e420e54b8b84fd02421f4227ec7890e425c5c3ca8e2b0ed639cc0de817316ee2a0ca3e88351cc249ecb2996031cd90e5639085230f122ff461085d5072a23f43c489c918410e563c4879517de0e545d49903183a0d6461085870baa06f42e4927b03f604045838c172c0613f40ec8c0f0bfa05a4aac88ff2c8a30121cac7890f2a2fbc3bb83b9072a4aca3e8c7890e8d01e603c8d248f830db4b23476b8b0647323a3c1fb16ed1c863c48c770e8e33cc3b5878916aa2f7c70085d50f2216d40cc87c106ca1c840aa930f1bce23fc8c1942b1bde13f42898df68e4352ec541943d0e42379a3e0c78916aa17245ef8e010baa1e546e681bd14f629f43c885c50eee16d43738101258a37dc27e92e911f623f429d896d24f637bc36b81d903b628940b480c91bfa5614264476b8f12148c6ed874703f633ca3a3c7890f2a373463b8f3b1c011c866fe81690b22493a351c58906ba0eb44e045238f121a8c2918e010f12148c3518c770f2a4db46e646e187aa1b761d6913a8d470d7c3ca85230b6a1ddc2e486a30dba1b845c08bdd037a270499e92b10af622942968bda8dc31e5429185b50eee172435186dd07b2628c0cc926f18ea33c4c7f81bd07aa4c846fd933d0ad214b445246dd98d22f44b6c8dca8d470f641d583b3075a31a46748bd11b9617841ae819926424c8ca9e8569033e23f46e4894123590c0e181904e8c87501caad83a08a470f64291836906f2190a34ec73f26ba251447394968c131d7439f90ca83bb17840de81dd287d148e1d587950f220bdc95f86a30d3a0ecc3ca879105ee0eac3c483d90b6a148c36e91a3235a493c1bc835521de082c0b485470c120fd488446dd8a460eac0f983d90b924c82291c3b30f2a148c3bb937519fd1a8e29187950eee1a8c3a395f319091a8e3ca87770d451a762e4879507b2148c1d9869c8d474dd4712469f8592427234ec56907564c845cd959f19fd14b62f087770b6a49ec94b81d924da1e92291c52d0f2a1e2429183b3075a3402291c5230a5a1a748cf87890f2a1ddc94c8e2a8d3b1e248cf8d2485330de414c4643a20e1f44889463d8caa4622296c3d50f2a1e4417b92bf07b2172499085230f121e545f7817315362a643c882f703c2067c0f9852d0c130d5480a90ef207e0b8c0c38027008a00fc7f78fb30152048c02a98d68a5b0f641bc45238f2a1e243c88c8705ee0eb417090f50a460f5461d45238f121e5464382e1075a1ddc0e1838d072b63d444e438980561f0214cc2e121dd074e0c5951282af055c38387131eb5055e7b7870d1ead014e7a4829900a63bcc3048157072a14bc29583390ca23a720abc0531de6055c14c8f490c12074c2b685c10fca148c1c486170a5e14c431e833905fa090c296463d8a5e14ac74e452d8536106a291c52303a615ac2b68679071318240298ef30d5e0844296852f0c6619447a483892d161fba1c4c0531de603240ab82990712106a291c6091e92055c14c81d300a63bcc291829b03a6014c77982990c123d2431e87af2fde0ce21cac52f0a620e5231ec6490b8214bc298856d0c7a0cec19c86430fca0e561ca82fc8c870fbc3f5463d8a5e14ac3ac45238c921abc2e0852f0a5614c42b6841b0dba1ebc19d8339000e0bf429187ee8c2704b406e460b85760a22291c3950fc90a66291815700a63bcc20d82ab0531148e291829985320cf2291c2290532074c0298ef30a5e14ac2b5856d0a4619e4139860b0eb21ebc7a4460b85323cdc78e876b1e890a6614c860983a63cf41ccc7071e810a667a480531de61bcc2478a430a4619bc83b815703a614ac3d78ee71d1a3b247a08f45025a00a4bd1805710c6219c4588813242e0a620abc0531de609240ab82550c120e64155861287330e640ab460982ae092c0e9860b02ae095c129820703a603247648f1d1e7a) (q (ReplayFast.packedGroup 6 0xa64b0147ab86aa289a3cfcc4d1a9a4db46b9479383162aec19947918ada56b23add3772ab119462f094408c970f4c549461f8c7e00d4202460b86ca0d7c5d946098c7609a47ea452d8a0a2e3a293c25d084d148e2f384c8884f00a44304383802e1e7c38042998b5216ac46984a683e710fc7e041dd837a21120d2c299034a21540ee8305053221540ee81f30b9204046d441f383ba21540d2829903e636a4182c5e10b1e0db49b2422f8af6493caf041f3802e109c0f982990eee069442a85e10d7a1e9c4a4884725c61e243c895e903ba0e0c44583cb037a1e4c3ca85b505ee08bc18283ef15ae1954521847f0c660b3c12196ec860b062ca8695e1122e5d6460d422f8f2a1e4417b87892bd207741c1888b079616d428f87e30caa194c2b3903725ca062a0f9c4271116005c0ee83830796069414c88550a461e443c487950b6a0bdc0f9851f0fc6159c2bb822f249e14b408d422f837a17842da816903160764424894b25821ccc972865b2bad07ce3ca879105ee109c44581fb03ba0e0c1e581a5053221540de85230f261e242e285b507de07cc1178733287e252442389172bf62f2a117cad7285e046cb1e92e5098616445b2910b22960c1487b41f385ee005c2e285b5045e15a40d081f305a60b5414e944b0a4e088c90582a91dda132c28e918c8a4f2b5c15b94b10eb908be17b85c90eee07e41178527044a2b5c159864b0c15149e00b81bd0bc218cc3ad824315ae0b3c111829129c2187c0b3422f85ee005c2e285b5045e1d6c73e8ad7046e011c025847f0a4e543458186c90c120b646b1422f8b9207e408c81bd0bc21ddc30b8247059e0a44117861f82d2076441f889705c20e42117c16729c208bc2c9c3592e2514b63ca879105ee222c1e583830a3e07743c485c90b6a493c0b3875d29c208bc81b44279116109c3e782c310aa0f2c3c8879505ee2902213c5c911160f2c8d181f90ad21e443e7888b034a0a6442a81bd0bc21e242da8427249e46b40b487331179109e1e58f10881b06f43d5943f1bf64e444a441dd90aa0a640ee8b730532069442a888b03ba109c1c181750819147e3c88793258a3c0a206c58f14e606f42f087910f2617242e287770b6a3a349918a9911fa383c93d929703b61e9c06486bd0992132c27685930a5a04040fd8b030a3e103422d84531a5e18cc962991f0cf2090c0c995451a7d14b65328e8c884f109caca8e8c884f4d645ed41dd8c3e14b40d2829910aa1e443c485b503ba109cb008949128a211c473940702d2493c2c897351bc9109e2968dec83bb0a640d288550f221e242e285b5084e5564977840b02d21ccc3ad865103b9109e14c861f0a5a16d43c489610706222c1e58855034a1e443ca84270ad2379434289871316154420c85c905ee059ca3294e1125a55ac742498b8532163c4458855034a05a41b2978b19e207eca3e8b52930f1ccc1b28a9a884f0a640d288550f221e242e285b5249e05a421387330eb619442a381dda95a0772213c7910b6a1e24927861f0b1e14b44b083830f2617042fb91ad25ca056c20b8d2f0c6615e4aef8427087237d46f88de50bde06641b286851e46542a30fcbdd0a5b069414c8855037a1e2430f858715322f5c4c38bd525de1644a7e852d0a322bda4c3c29910aa06942c38a9917ae262c4c385ed037a17842e485c50eee16d42fd86850a1623ec47e88ff24f64a5c46292c10f4e1cec39a86bd0d7e4a4c2658401089615742ad842911422f642158101015e61845cc461f8b6a1e244b083831116069414c88550eee178499188fd252e1e9c35e81bd24f6076c064940702d24b0447f930f118a296c2c885690b122a643c887950b920bdc0b3861f14cb21c4742461f87961e242e485c50b6a04040fd94e10a4e2d3c729969d1cad0e0e42a81a505321e443c485b52f960e0c4c48b3714de493c2c88a7514ca0d949df438385322154afd89ab0532215444597cb034a0f2c108861f04261e443c481730eb61cfc1c1459388b2164a746cbdd166e37ea745c169169a142c9f793be9d0b06f42f087770b6a33c42c78b37153234e44fe8cef19da1ccc47e88ff25de49ec462930f19d60764740c50b298e4efa73ed15721f539660de85e12ea650fa707cdeb26a62f5a520d13b148243fa6efc20f04220b3a6e8d407108734d44214daf86ca444a6d4d29b2bf62e9a4b0c02300220fec4b04d35a61e2a0a1c1d05120620e0c81d4c65801252825b9cbdd2eea2f6a54dd295287d14b6288852c953314145b996008a5b1784300852d11f92a36ad18b0294fb0bdc87f4a7b8afa4a1252dc52d2b7929560be817317f125b600594789117222c4a0c7890fe1222e3c481a50532215429187771116296c2bd859112da29ec5e98dd9128237442f688fb11fe3d1c473930f14a929ee0b9937517f525b62918299034a21540de85e112d9296e3bb87890a460a640d28855111606f42f087910b6a493c0b4896d83b249ec47e8941034a0a642f08855037a0764421930f0a461cfc9f98a8317f5222eb3a888b27e63762445c88b26ea391a45ec8bd03b125064fe8dd890ab0a6429187950eee21546e093751c1921563ca88550532372c2c381a50b6a2f4499188fd11fe472c47388c5261e4d5c6e4894119d225b42c88dc303f6142ca388b4a92db16d4c7149418f2a21540d282991b96) (ReplayFast.packedGroup 6 0x72c1e793210ad215bc2ba81a1033e17d4a448e411eee38cc101840f01325052735cb8d17d62fe42ea95e10bfe23fc47397230e662ce45e44c01a3ae46942c286e70de230042898c129cd303ec7348e6b1922320c4a18ed1186d3b5e99a8cae9da362ac6304acb876a16241f08acb313d39ae07d8e69264623fc987989b1cd63722760c1b7264139ae99188ff261e23ec8f7989b1bae466c67798ab1b0d39a65c68beb17f22f6c5a88861974a155ec558bc881f72b2407d855719062fac991858911fe239c987886119fa07ec58198f71a9a001c6f5d27106ca358ea3287332d31218699188fb23de4f6c9da96ad1c51155e56485570ee30f64c55811a8aaf03ecaf08b710f1e1dc46538ae315ce32ec69181990baa4ed41b293f7075635dc00385568ee357846b184db1c75155e99188ff261e239c4a787710ee606cc0b487330cf601d419a82ed315d136e99188ff11ce17547af8239a4e20d949fb94650e665f8466840fb81f6320c5f597171b9103ee2f3878f16e2399c6f581cb078a0e8c16f98210bea578470281fb160608e407d8c73195e1444c02836503321bc447d88ff0aae2184a04888d11ce4c3c99b8c4d069a519403a823b2d1d03ee99188ff261e239c47d888d033255e45388a6d301637cc54186f109b605c407d87fa84733814af0878f0bce072c1d198210bea0e942fc818b171a2f6c60985d506b21444c0286f1277e570454088fb18021ccc33d84db0f7e2b0407c92130472010493a947a9ccf329c65d97171bfd37aeaf08d631bd638eeadc8c369c3716246f5d32311f623fc8f7930f27b636aeabc8cee9ac756e45d24d159c4e320c5f596171b9113765c68ba509ba304a653cc1f16e22faa605c7330d7a595419a4ac99d8239ac7338ca71592238c70d43df87be0f94565c59b29fd2b267688e3b1d8239ac7338dab159237ac76d8e6931563b7468a4ac985363b047358e6715962b241e1988d05da3b5c6b1837504425e0c15886bd1dbe34540e598ab074a302c65398751cd21ddc99188fb11fa4aa494b87c50f421b9c39991b906760114a6f4edf9d8239ac7338edd9ebe302a76cc23b05993b5e7608e6b1cce161cadc8d1503f6302c58187691dab4c44c7b4ec19dae34546058ec11c763b6470d8b711cd23b547338ed71a2a3b0471d8ed91c362dc473485d31dba4fdc6b14edd9db2386c76b8d151d8238ec5b88e691cce174c60593f511fa49ec1ba8ca7037207640ed8169019236ac1108f4f2de53b6e44e8e669db33b647348e671dae4ae468a4ed99dae3454760945d1c753b5e76c8ed692e3601495689709db3329c76c8e1b310639a43bf8e670ba6302c99188fd24f64a5cad287a701921af473395fb1bd6174c9fb8d632de636aa768ced1194d3b6676c8c0a9daf3b5c6534ed9994e399c76b98831cd2585c6f5864b05be06641b28e670b121da447d88ff111a239c987938f069a358c11d83752d213b5e7688e3a8f231e543c84ed5994e4e1c6f54791839617e41e9949f0f2246c2769c17303320eb48ca957f0f8127061aa83ad13824cf42ac919711453b467338ed31da239a2769c90b120e22ac9b68e1b1d8234540e5835f07c20eac8db8daa9da3399c7688ecb1cd53b4673389fd06be241c455933d1c361e747608d1507b22d22765c3b52eed3b1e16d93929d8749bca714ec1a68a329a1efd2a506ba0f7a344c4f906e6477c3444eb9a4f209947d68fb504be3e6250cca190b4251ca344c58d01061a22757d51b128d3aae1088213244d3a9e158841a94ab084c106903690db29544368b848ed361d42ff47258e4a1da2181c30321fd3a763c783a68a4f111c2934e958cde01aa742c105104621f273ec2811e15395e176921e9c1f5bfc67f83bb1a4d36a6adc8b7a8f1730ccadc8cac831318cc010c5e50f161d2c3dd400f801e00840c496969a6706e40cb92d508992dce2f7971e96cb14ac9b14a938b1e583a53ac84303a910c62f2942f08626472539c17d02e6307a537c8ed1701299601f818694b70db40b9858f2f11290e02c828e94830f1c34988650ece53da517c64f0d251bee37d8767305d289e0b496bc8f6f14443db918493f35e04a03498b8d0a357a4c3c39f2c260e924b0c5e72fed252ec08851129310c3e39f85112ead0c06883907106020c3c186913924964112180d10720e20c0487a49458f1e5222132c94504ca09ac8314945a16e098483748bda51a4d023ffc35927d91ff63fe8cd30347331c61381a3172911662e996010a0a53a20d1d8a319922bfc66285d32eea27f448f93f319a223ec47e88ff19ae1ccc44b927b252e239cad294650192174c3bf87a708360f2c35e81bd0efe27ec4fc879d034616d42e28a5b100e61bc265845909911ff645e8d4f188606e44fe88fb11fe4c3c47388fd24f622340cd98610ba6286c50e940103b600c40548bb10ff749c41b2946502d6209c02a87fb0ffe1ff4433893d946623d41a648bda572313c2f083b9117a24f45db492191320e8245eca31145e17841dc81c30efe066c49087350e7622f44968833107e24fc3d394cd109a213c44c889107420e3c17386a1176e0d94413946502e256941a780ab00ae234e3319422917b47bc77d8bb69117120c9ee48618b0e57042cd8d3290ab0ed4aea48498bc25d3a422d30f137e1f3e0b48a828533178428480cf0d92))) (q (ReplayFast.packedGroup 6 0x51945418d570e661a0433e87b70fe239243bf87350f4e1afc3888bc10c2a088442b86e520d11ede2f387892fee2f02206c2390106068c9eb86a31c9508e60d18dff0105068e0418cef151a51740d18b03081a300499188ff261e239c47e929724f61754c7b927128ca2a0c4138a29145635d439d87350cfa05ac3bf95a504721e9a206d32311fe4c3c47388fd252e49ec57f81bd0baa29c45368dfd081a5194541882703b61dfc3d3873b0e6a19f4381871102d6048c3db41a3810633bc99188fb23de2a34a2e812103f6068c690877f144d3486a668d20834717541c080071ed234849fb81a2944f53345134cef951a517460e877f0baa33bc58185110c022f2447e88ff24f64a5c47395a50f4e032435e95e12f224fdc7198bda99df57840fd8e28951b2a3499188ff261e239c2c481091c2607ec58193d71b725194c7b88270cf65f746bb4a27a64623f494b927b11f6225c57f81bd0baa33bc69083b7280e1e945138390951b307c9ea8ba50baa4d044ab92e303f62a32719d6f3176938a62ea9575174938862f386d92d7137fe9b68bf8821304246ff8aff183d384e2ea85ff11f647bc95494cd2c5d04269eb93cf17b503860708487039e0424c0e4e0b8dce5ad26f9c4eb002d37ae690889d19dd378e1b190b099fb18cc36b973095cf5c6c4a44ae387563b040ec4aad9c92585c6eb489f8da2168614f82b48a274c8c2ea851302e623fc98797d88a27348486894f0878305cc07fc36d207d03ee8f382b281072b2407d83c1113e162407f80831c4e320c70585d303324c8c1ae98ad11f623fc48392731c52239c98788ab19fa06cc1f3807530763644581810f303e03a40a88e210a32384c289870b28c9144e21481b50bda570c2d088e481072b242c481ff010632e4648975911f64aa49538b491975020e0ff81cb0332162499188ff261e144c1e793211bc637ac1ae81b301062d242ea983b1b722ab458140e781c2039a041c1cb079e4c840cf81a10aea15a45a4807515c62b9c6bb98f701062c0c72f810f299d37ae5a48e4a9bc715d499188fb25524a9c3bc87c50dce52549bf8e409ad70a34754828a8a2707fc7248781169239da175cd212336392207fc89f05fe0f6407f8e271906066499188fb11fe2234473930f1ad633f41e48de31a9a001c289927106ca2a0c39a969102d608ec17591068a274c8c47f930f1ad633f46f18d4d000e0f2447d92a903321de43e286e7292a38846c897fb023a144c1108b032346384c8de81692651378ec7b88c69ad74c8c47f930f11ce23f493d88fb111a06642e98a91151e16240dc8da1150605c43fd80a903b532be074893b18964e9207fc89f0b1203fc65c85d3195e5d626b1c4eb1ab715d4a3d4d3f86ca358c8c84caf91fe239c2c4836523225194399867b27ee304ebf38c4c81ff227c07f88819102300499188ff261e072c0fd8b0331ee35dc3ca95b7083522064408c01800e278e99188ff11ce16246f54881a64623fc98781fb160663dc1e288fb255235d43bc87c50dce525420d88811ad5212e1b296908f6f4c8c480891d0a221edc38c823981961afc42541c1896a0ada07fc89f264623fc47385d50b1208e44f183c3264623f493d85d5033216246d080f9159603fc0fe981f002e50040b481c10df63aac1e196592d164b1495040ff833216246d080f9264623fc98788e711f622342ea836527ee591ca328d5b2ca228ac0b887fb237603fc6b54acb8fd24fdc51e8d76955b0a6c07496fa93c7162426d489f983a2fac44f81ff13c62d2460f49e7853662fa4f1cecb17f1227e60e889f13bf072c4ef97f111f64aa44f18c1f0f2a56dc5e449e3878a1de43e294950dce2f244408c1293bf1444463c1fb1605227e5c685d5134e30744d28ba50336300460f83c70f2a5784bac8da127ee23f447f80f9176a49ec47380070df607f444f81cf039a20acc57867b0eda1cccb2c8bc92f0646e436b92c4913f001c4d389a507460e9417682ef05460a944158633315e08a4a008169118d17d61f790cc878303ec1e08c73113a32e21e0c5f501f62b2499188ff261e23ec95491ef313637246fe83c11bae466c9538cef169237fa1e0d32311fe4c3cc4d8dc90332239c47d888d0baa0f644ef8e0524e20d94b9a93f728ca209c54187351bc634fc33d807502d6278c146823b069e0bae1a683c105d6220c44f49e3a64623fc9878a8302e2626c5368a710332239c47d888d0b12368407c87fb237603fc6f949dfa64623fc987989b11f64aa42c48f5f0ef24adca4a947f19de0eac6f986e71b0e220608e91b88beb03ec207cbdb113a307207dcac90bce03ec7348e6b0b12103c4f389e31922320c1ae878119762204b9187332cb217d2440d3bf193a24dc971984b300a13ec5819663195d0f7e1da835d0b120f7a207ce6b2646179c2078e0b1b221b644408e290f1207043df488185fe61023c0c35d1595103e17f85e70f1e103c4408aad13be072c79687811a1362ac6dc4aada64623ec8f7919b0f1e348c5058a0d19c21bec36c8b3905365c74242974491030bfc20785e7155a2ac472581ff0f03192c17792710e6617d68d786fb2339103e0cc9323120e22ac47f930f11f64aa444685891ebe103c1ae92db076a4a94b8681b3069e05ac1a583e5070f1e0412a8881070d103e3c792a9036a179c5568ab11a12) (q (ReplayFast.packedGroup 6 0x209c11d825d189a001cb484557881e026c26d8b71197638ec65b44db881e32e45c68cb701fe2b242c488f111fe239cbc8836528ca46449c78c730cf61ccc609440f881e026c26d855709b6306c07f8ac90a0a103c04d8381194e177c7b18ba489b7026c207877109b513d6b52851c89bb4c3c9d844db89ba026c2078b710702136c70d8e6689b72dc42c484db1291137668f81970372026c2078b711cea03fc5649487077e24b446591a5234e1b9c3788e7109ba2c0c067850929da1c0ca3244dd8786044c169829b1b69103e27a84dd081e306a26ec4f509ba39ccb8b8dfc89bb137407f8ac903f6144c58144f58136137427a888113be3072440c4f50136220426e45138d92142446844f581fe026c2f484dd09ea306c0fd851316051b4e7f783ef1ffd144e3f496f5163635ca27ac1cb03f62c0c7398ac90f2a040480995b71ce2147430c86c909ea3d5a26ec0ff1592177c04d86d30a2626944d38c1d174a066ca028c1f078e57846d0889d01f22f6c5e4988d05360bb416993f70dce1bfc5da84dd000e21d458145138da6162499188fd11fe49ec9878513118e36ac9da81b92b92245cae5494987864c8c47d888d0b12348c6dc81971b42623414d836501f20b7c76c834c918f1b4c2c484db01360f0c07f8ac90da6144c2ef8aca8ec305a44a745138da64c8c47f930f11ce23f446688fb111a03fc56485df01360e0428987611bd637f40cc8a7114da5b4cc3081710ff6033423d85052b2d1d8604d80ff0da62b242ef876127ee3004668476183320f1cbce932311f622342c48da101f2588cc46829b05be0bbc16982cd0dfe08ec00b92c5127608b406482b32a0644bc0b4833b06a60d32369c09b01fe347c7398c1b03724c2c73a95e1078e065c56486c90da6001c6b98687271e50344968935160647bc48e876103c61c5c07c807d1b691b4e7398ac90d92306c0dc930b1cea5784acd8dfb06ca1e5436995b72c760d943ca8add15b656dcc46829b039a0b7c3b088751ae61a1c7568f5304aa246a43ac2211e725dfa3b0c50309e63974b318e708da739cca078ac8821316cc2e287ba8137026c0848c8317d64c8c47f930f0da6626c6e446d38212026c6418beb264623fc47380ff15921744af0927128ca1ccc33d83652fbe5f9c6a6410981361b4c3b08109197231cc43a88c7197521d6c4195ff186d042643a945d021121d660e8aff1bf91d8604d86d32bc203fc5648875197223c447d91ef25521d849a08cba8ec3620c3b0487581361b4caf080ff159221d460e88f111f64aa4a2e960a90eb026c36980ff10ea2b242e897df27ae30046bb487581fe2b2499188ff261e239c2e895e110ea620c00e83ab276a4fdc422800719a121d629d9465271e209c33d97dd1ae9026e3698e251ce632dc60d809b031637ec0b988750fce413a04dcdb528ba026c73a46d38da6578407f8ac90bba252454c8beb03320d9428293f723022a046a680750cf648046c849498f3a2a6468a46d38da63892423d4852c011b4e65b80ff037a2b24b00893f1292211cb018b032ad607ec68f458d8b8a171cadb43c18b1a10a43788a1881ff27e41e080ff0da528ae38490c481ff03fc24780831c4a1fa43aed8ab1b691b4e07f848f010638941e083c50396306c515875d0bce1e3c98286d32b0e0e8a515c1fb16060f1451e96f51ae50f06247808313f239d451583ef091e020c73a8cb7183629cc0c583c11bf529ce24780831a3e306c534c3bf108a5582515c48f0106347c07f8e252bc20f0c1f88353000e35cc3438a29ae921dca4fcc48f010603fc712879513f2072cadb8db493f3123c04180ff1c4a2dc47398c1b196e2b7456d8d1f03fa4e1c6fd8db501d21becc46893b113e56223dbc33527360ad23b0d4cd186d03fe07f848f010636d207fc0ff1c42123c0418c1b196e578473981bd03321dfc2f08761000e35cc9c7892d125e24dc44b929724b21e9c35e9477160603a415a829103f60e3c1dc8d1e8ec303fc24780831c3e388465b8e730eba1dfc60d836507da441c1dc8d1f03f62c0c3db8d73044227e43b080eb02d229a43c949f98bc21dfc11096f30ec21af40b489f88ebb32dc60d818b0eba5d1c6fd8173209903fe24780831cea03fc24780830137306caf083651eb24d04ad583bb0cf61a1434389530e6639746b98007044248044df809b0f25289e14896ca92e31af4b79476186761d8419847b785b262da3b0c2df0bc206f43998761287e24fc4a48897108e0e448e081da81ff062c3db8e0512e232ec60f8a7301fd25c69e788c7912a2e3243acc1b112a39d23dbc48f010637ea2d1c5d30efe21d2041cac90106068c2d147878b0e25c2372d5273009168e5c686e5186e168c4a18c908b472e343728c370b4621c4a2e8cb88dcb1e1c64883ad06ba4abc2c4918512ba180c3728b028f0f168cc418cb9118e57ec63983650ba60664288926915024604626867b00ea480463046e589f63b5c64e45a3971a162465d83811c5e4d04c4e895719224b8c8c28b032682254c44888e703320d947ac9735271e0d3c33d8c9d189a08ec04e80070519121614f8484833b168c3c39423033a10bc47246158baa568a1dbd27b252e0eda206c5b50b8a131211cc51115a9068e04181a30472103499188ff261e239c47e929715fe175456486a315562abc6eb93f724e2) (ReplayFast.packedGroup 6 0x369605d92489b23587414d82ed18020b4a6c3c1cf090e4cca254c40b095135de4a992a48d3b1c448a9465186e21cfc34e81730b561944424892f2ea935d61ea851e9813512c6044b51876a0f3c557961d0eee0b7c5a84d7385be3dca6b5c5e50eaa25140c292f09ab74bf43f246e987fa0ffc6f9451f8a3e1ba269bc7552e052a768cc937088070f4c0e5879528aa284c5a484031426067c0d085691692179454e91ad27f2192a54ec5e5039604042958755153a404a691c3ad220d34867b9896104261e32539c29b14e51d262ea87489a3f0ff42724d15873e58541d24bdb974e2f6c6934d0982d2583a677d65919c3277cc174cd18a12524a65dc3cf023a356c2724cb986ba563c1c34c0983960f3c6044ca7ac0639ba626d2fb13bd3026a2a94e08827104c2a743df97da4f3c5ee4387a64623fc98788fb255222342c483b506ba06641ef9637069e4a94b86834b036605ac1c34a9da5e603849bb4a158a565e4c90247498a0a180447e927b119a4a5c62643b7942a0edc60643e38e922a721dbcbe7181e30240de83ad0efe13ec1f18601112e23f41db838e989b59f439986c9189a1e9a639c4e5002d2a7628286c9153a313696993a70802481a625c4110a9d2b36aac8acd25dd27064e086a3ac6e05cc35149c197e227045f04c37841e084416646a38d46373a60fc4ed02a130762b4947a9837005c6c04c138b6e172475e4acb95960cca600c10d1b0259c411595b497b762b46924bb5823a468a2e1c5c303f12e961b3938296a34c5c95248ef879e587410988ee95cb012c15b4ae196a64f3c5ad408b80aa022a56ec1932a792b6e36c8c1095974eb41984583844256d2075c3b50b060d74b9440e381c603ac55ed44b29c12abe0e583cf23692ab68cd8d029557083c10682868b07160ca1d48ef8536072c08783cf1426468c16683a505a60684477867323a12aa64268337a4f6226419b4a918dae312a547c74d2cb12a36b8e98c894e75e54b5a4a719a5e2502536d13b07b6444a525c65308d9287e00b802491bf176c9a488df14b127e64fc92f692831f8c4a087e494334cac3678d2e941b0f5416a4a0b8fc61f842bb98889413527c4fcc3d30aee51ea1d4c3d303960ea24efc6ff002e4b1219bd297066d25263fe8d78924b05f4a8f492185b620da477d6711275231e08897f890c30444948479f95520e423aec35d26991d26399967c866f0e8419b94068d3b178434e44159146229c44688e7261e0d3c1a5919128ca498c17486370e910bae0dc835d03322d448c783b31d85020e4a482eb0136020c60d890b1bfe23ec5f591ef23362182041c09b040625241ae81990106177caf082eb0f3e0e043ae93230a0a49c49fb86ed23022a049df974b11fe1cccc2091f700ea19ec98783ab118e34243c781cb28aa026cc55810f2642361c5258da52346557c0d092752cb24b1420a9488918f36ac5068a0b19c2334469197830df659648cc475d85d62524af080830f3e1d74463479f86ba06642ef88ef26461414351927127ee1bb44a79181150223ec399879f1b9205a403a867b111a24846c848ef86ba06642ef8e25314a0eb450492771146229c0b48dfb111a239c1a59191271e0b7c6da87332e7a35ca041d5e105d6026c564808311de231c49287ef31ba36d2492c09b07a6080c60d8adb15ba026c4928e5d134f14640e5932101c215a42ba98c3289524960cc973527e224dc6b992592af237ecbe78db491df25240418c1b06e25784175879d1c4a066447747498e92614c492494981362fe41b281991c8e020c2ea93230a0a49c49fb958f129e460454088fb0e66355c6eb816900ea19ec4468948934b08ec6b54949978224861108339122f0b7ca29834c91a720cc41a92a924f64e9ca4a47918b6e4c822f4c4f32c490bae1758c1d122e4d145d2809b183657843f880830a0a4db424786c917d617a454e87910ef2307a3bec1990bc20dc40de877f267a0eb45048d3711462294453817102d60ba4446889724f64a5c473930f069e0e3cad2943f0f4e5194413805701561cec35088d285d7245c3be82ea91df0eb4c5287231197228c453888d11ce4c3c1a7834b271e5c8ca32882700ae0ba433e86810e925ecc49242eb83320dc404d87f11ce6020c991958f0d46123c47d98411c4e17a48f78e770f220baa3bec917119617841b8858f1242020c9918505212e4efc54086c911fa1cec39a867d153a49ec46692970ef21df49d392d315c22b944774921b15a39d2465c09b11962d2446348cb81361fc42f0891706e2163c46383d50332232c041932324e21414351894f277e2a0436488fd0e761cd45478a910cfa2a7446692970efa4b4c477c8ef116e287a465c5e106e238943bf933d075a2294453929711ce232a48bc09b17f22aac72483650b1e17840cc8e470fe2020c556932324e214149df86c911f623f439d873527ee2a048c088cd1aae19f45e0859f04421284530907891a317bc1b2868509f24cec214892d29ca06d4b2648cb8f4e519438890d4918f026c0ff448989121aea440c26f27511dc6b8187af2f0503ee07d91ae8ed30884b7981bb83760aca2abc92112a1136e1e598ca80130024b9c440f8dfe5aca07fc4771579026e207809b09b61e3c5c68cb70b1203fc2ab81cb078a0e8c16f819906ca1da447d88ff111a239c987834d28ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228c453888d11ce4c3c1a796511b16209c11d825d0cf601d42088a6700ba28c43be8d78882301747008a770ef90bae02e816f8e661d5433f808280ef01dc208878900ba163c1b883d903320bac0b7890b2c6e49c4376953d11fe05a4399808311ce4c3c50085e51b16209c1d598e30cf601d42b385910fca1724400937112c25b846cc97b906fa0a2c15e96fa8b9362ac8d7979d0d361b54677416f80ba0bac0cc807708221e242c783711c7633fc1ea816f0b92020c2ed8175321650f446f883b0e6620d44058d4f12c249ec4668939044238746c597351c2a19ec02e82eb19fe0f542c78837124207540ec871516b6124c0db93c9021e02744f2955e8b93104403b805d05d638ec67f83d502de2a5c54a87890a561d542f2937112c21b543678e1d1a5e177c1f987e51c461b9c4ef84f308ee234497d8e150b22485448498e331824ddc467829d279105be02e82eb19fe06642c783711b9605ccabc8ce526d2248440580830e662d6c49c85e5021e5cd48d1816f1c29104603b805d07b20664208890b0dda23fc50083ab03fe168602e8371033254f404192710e66242c47f83d90fe216843ef85670aee1e44c7145a187b216d42e481712641104602e82eb03320f643b08e2b152a2a5c67f8651321e0f546e580830b421fc428f87a502024c8471185690aee1f7c3f185b50dce4b9446884111c291e9602e990f010616dc0db85c910921f7c0b494bc8b430174c8780830bc2163c1b887330e9e1d5cb91928b13be24bc35e927b252e1e942d5877703b61f9406485a11a5d1d861ec8e2482e301741b8856903261d84978416b921623f493d85d500ba0dc41ec958f233e05cc0c98ae280ef01dc02e837107b206640b5890b24e21bb4a9e8cb911f623fc399808323de28042f283ab31c6282c2b48aad18264c820b5c05d07b205ac716929d076a03ac6e58a010106254c95287770fde499a0b5c05d05d60f64c558d27253a03ac67897c5010501de1ec87ed00ba163c1b8819911de242cb1b92710dda32e447d88ff120e05a40b5817123de2234473930f11565944b3c88270cf601d453889c1155a2a8c5508a9f07ce22046a98221051608ec120834d05be28cc62c888710fe204c03b885716ba085c08796711fba5cd4c2a900c94e301740cc88ef0dda242c47f8a0107560dc4a9e808307b25d34c718569142607fa477c05d05d62f6c4778e2b315a38b2477ca7100ba06641ec837116a22bac47782028f2708843c94077921623f493d85d500ba04b403b951903b529c602e8a711c024a7473c4a7180ba1944c568e0292471bec3c7829b2332248a505cc13236d269e6c082412f51260e3d78ebf2e89235e54786fb0bce46748d7971d11ae5d124c0d6011a2d248e54691ae8f5714d404143499ee60a2416f823b06911cde11d82888d8336245ac8d928a733e9c0919010890b1fb4889417b890a5d1209ec13d016a05ec14343e3aa2e0ada045d36d1b2d01761ec81ff00ba022c96e8bca82df16448d6405d81162f2c48588ff11ce23f48e588cd11f606d42ea858712fe260c4c28981179e384c1ec835f26da5c8c3b98bbf0c6e19ec0e583d327ee4cec33e841b1786043c0808a130806269c04e89f9178e49d40418bc50dce13ec20087372c4e4c5423b91bf094214e402e803101521b040b7942281171eac1ec81ff01160d7c1f1930731562fb23d5c90b120e22ac491808a87c7601c610408b87b2022c0ff43b7aba61c5a045ce1b01160f8c71383d5021e30dc8d1890b11fe239c47e88cd0baa161c1db83d906be4fdc9b693bf0ee626545d88be50cf60274b318be909f61eac11097cf05162f9c12084772ce24f2415b829f057a1b5453847ab9c36022c9b6835f277e2f941f185d527ee2ec404e890b11fe239c2c387730cf65c8c39989951c4e0f540878c372346241c45583b707b20de417a83e7051e0a3497d87110e160894121919913be44b21f1ce1b011617541af936d30762be2045ce271c360f645f6835f075a62949a288a7174e239c99d8c0307aa080c08791a307c60bfc88390bf20320df416b8221013a41c40458fb687c72fb41ec837917ba0bd43d543b79c3638cc1db8e2f174d0ede70d83d90fe2389c720934b0756384c090810f14161bfc1af8e41121623fc47388fd252e233493d858726da5c8c9df8bef0e661cf45f2808325de16441f183b69c8330845f6835f0bc2629445288a72a6649ec94b88e701064b64b00933b02d23034aac8c029c4f389c70dce1b1c770f64c5581fe9c370f6470d8e25969207fa70dc3d903fe62ac7198e131c4a386a719c3d9032938be9b68b9a9c5306142f197b69c4f2fc49b68c229c4b0f645d589b711dd386e5f08c25113a308a709c3d904052b262ed85df1591107e8b3841f20011e4e3c9970281d70dc4c4e8581076a03aca1e8a011016254c49c87c90e161dca6ffc2df2c3920261af88089bfb5e0c1108f4e953b1e3454e4dfb876a248c6d8c1991b61235e3cc975e87531e541d44609805a182230fc49f0c3d04f609e88d6864b0c94b534a598bb62962523c02f148d37ae31d98469923026c6484d9d80923672270c5b909c1372655598ae940306648fb41ab8b1606aa255c58f140110ae55584aa87f30fe42154db98eaa61426dad79d291136ae1ba946e9b3f48943dc417982f2367a44dc3ad1135) (ReplayFast.packedGroup 6 0x408409281271ffe3f0401e82792cd60b323bed7d3192d1b8637083ad076a3222370cc7b0776325a34dc69b190a1df40fd8c93171e1b84c4e8cbe8efb1a6c58e81f30efa324c16d90cc8efb2c741e4811d204243341f88127024a0b647e08fff189e00f413c80ef01720b323b0d1871cb6140c73245c98a062db20f9c51d229a2dbc2e4412b826204ac09981f28e931a1461846b7840a41e2351c19b14911a6e34d8c85187234ac649469b98721a6c6429511197d1a6ea2e8c39197a32a44238c848bd314848a645c996da147473284ff229916f62ee982283e740840f98ffe8a83150429d4557a3f63b322a0c6c91b5912165d083bd17cd0e1e35b879a864f4d041dd8556842b061cc2196e884170efc20140eb81d6082c10a8dbd064e362210ac0eb042a1214ad980eb070e0b8e1718214890b03ac1058327042b085470144118772104218dd6712b690856075820b070e05cc0cb81b906da0fd49e38a5b0f822a4c73c809b019220d42f2927b111207642ef8e6f0db20adc10a831b0e6646bcb7f438781d6082c01383871bb20c9e0b98326870f009c72742e387860a6c1cf82df234a0b8cb0d420b841603ac1c38dbd1b120efc1ac84038822100a1c3c20b01d60e1c24296ff08211216ae896ff06b2100a208c3e90ec10a86914802523a20a82201d11307da441a1c3c20b01d62f74611835912ca0b7cc46432783720c9ca43883f274d0d16185831106950c9e1df9830845f14ac6d241718de217a2075c171082208bc0758cf11c0636246f883653156372c1dd83c9220d03ae0b88411045e0c9c6718d271422283c0b993cf19fe0e1c7a680eb1e92413c01085e518ca57bc8bf9355260a43fc8cc87330a82433493091912bbe42744969153068a5e821c3cd2707de339404d93cf19fe0d5c0b9903f0d462a0c2c8880b2f823442193c171082208bc2018173070e0d5c3c783c503960e8c19383ef01d6413c010917e864f40fc0c5917f064e057c313818712e600fc0fd923d1b4d100e0b983570806062c702903e88070d5c201911306f616f40b9904f25c2444c1f4848488070d5c20185bd07de05cc0fd8ae10d36586408e8173279e2a0c4698e228b7b17940b983c5039617241f7904f1b724c12201c36d02e662ac71681bd0b7a2a0c20188352ca649ec65344858ec20db488990ff03320d149b4909d0e6609ccaeb422f804e37640138bc10822342c013822e81ff13cc07f4411882212146788df10e911d861f7913a8e930f243a3c7e907e11b060648a268d47444c1f6829b2c6a0e7c19396388d3740fc858818714ca01147d9812d1fdd17260b983c506ae072cb67903e88070484731808108060fbc7d994a3207d12160b88411090a3494a408d26890b12143a38485290216f60fd8b78890b05cc1fa836d1b2a12147308ce50b43594c04d44859cda033c53a43c189f20f0220ac15b235910460b880271c9a3764a408e4e8807413ca518fc087eb0d5c0b9873f11a90e1e1c38dbc85d7008453e422f9c9e62ac1754171845e2e9c5e598ab02e10f7e0e69240845f08bc5e543879b2606f4360422f845e05c2175d3cf1c1908be14d820b07860e7c16f822f19e23494693873f0ffe0d649fd8559127e2234954834d28fe0b8e11d8e0a845f0a6c1e1839f2c6a16f42c681cb155e62d46118c2117ba1e5c11787fe8417009c5fd41d38116026a0b8c3df184503ae0e9809a81170d64b0640778d922fd202ec3b32601009e9a283d903fe009c0458171121623fc98780eb00ee01741b8936d2c6e50f40b48083242a59146c74171811603ac3ce82ff00ba0dc40cc817132020eb420a98a482e301dc6c9408b81d601741b881712fc60eac2d080eb02e20bfc03b805d011662741c3417180ee01746c98a4d14a21df429d40eb80ba0dc41ec8a130326082c075953d05d6020c2f2817081d70f3c105878f03960e8c17783a528aa0f6402e8a13033e06842bb856f032615a41b880eb2c62100c0808ce10106005c3a9934911be36d446b880b080208c480989390f66197433d946481d71e3ca2a82ff00ee01745298dbd1ad603ac041420b87b2284c2bb81930ad24a7c105807700ba0dc4a9e80830a76242c47f805d0f02638c2f187491a35082e1ec8a130aee4a7c03b805d0a7662b46de416b8d0a3852013c077004e082c0b582e319b105ae1fa816b00ee4db46bf43f580ba0dc41ec840314262b74041420b804e082c02e83712fc60ed4351420b804e01741c0820b05c60e1c67a42e380ba2e94013420b921623fc473805d06e20f64509819306f254f4c2480830e6605c42f28484804f01741b884110b92009c6788dcb07aa0f641bc8d22804f01740b985c907b210441b883791d0640fc10183d525c20484087865121de4054532818704163ecc0138045009a01547f7910901520fd4081882105c61fda2e4c41100ba1724701989d1b95172602e8ed300ba4a747164411882201dc6c4807719c601740b983d91426064c3e0883523964e8404184038806080a208c38100ba10446fd8e02882301740b9841106e20f6467280830bca172494e8d268b93284c2b48193033e587c8d6441180ba0dc41ec8379090901de03b936d0b921042328c19f038e4c82208c41100ed17263ce807700ba163c1b88ed303326404c5283ad1195104602e858f06e23b4c0cc98a5075a)) (q (ReplayFast.packedGroup 6 0x41e4130802d1e923d34556850122860fec2f495bf042e191417f915d239e413cc40830d04261ca488998930d1a4664b7345e990ba204c469450182422a82278c43b0242433483c8261005a13c47ff89c12286116c8a98deb1416217440d8a4889e3433483c8261005a05048108aed101e2164278860922a513c6866907904c236741029142893b12748a6809909e2142c04c41f383e613c62828c98893b11ec7e090cd20f200b409784f11ffe14048a9849d1bd51406097847b09e23ffc7e090cd20f209840168649093a55b410282170c8a450c17f915d2a2e4b0c9a7800d105113c60908fc10d36050481084f1153e454a278c0550d36450c866907904c22a4c28d82ad099e08148568857015a3a5a23dcfc1219a41e404c847b1ffe04b458c84f1087627048a185010a0a4532280c43b08b62082278c09916322c5c28085e888f743347e0812f013213c421d847b229a04ac2828b1888f741e4866847b1043454c53a860889e343347e08521229a04ac0f98b16893f116c8fc412fa2b2433453b812f093e053c7e0449f89da04bc09084f11ffe4564866849f104210ec4f2914308b6454c1378849828e296c810482189e23ffc8ac88df1041127e7ff802922b2433483c82611652127642e881d0246051c810412fa19a13c47ff9159025e4534095849d163104be0978fc1219a13c47ff9159093e0adca649143144e148224fc12f1f8213c47ff915918ba2124290412f89e23ffc8ac90cd025a04bc58c8b0f229a127c43f914308b61a72278ca8f219a45647e08a4701ea011c85684f1029a29da278c09901de029c05a9021024e01540f48b1910e6208c08284cf09e214748a64a479f8243348ac9079005a098434b885d116e204c523814d219a29c421d88d395da234a523cfc122b2433483c82610d2e217440988b7005a03cc15980b901de01248a18a47229a1c1c8ad962b0a42408421d8aec81e31c348ad80f10492086a078c8d50876243c8a1850510a100f683c90cd007a1af406484ed029664148a9826315c25b3407890ad014e2b748ad94c30a4218649e0843b14c12b860a5990522a6098c27686bd01920ab48568add22b658ac2909021087611740568a61a2865764530885110ae173c6b6886b11fa0a5c46686a7094d2b76c8288ce955b19248a694c315471c348ad4aa184c261ac02a88d2953f41e47e08055219a09848a1987f30d52a4e83c90cd0c92367436f94c322861abc8ad8647215a3aecb044a7584c200b442e881315da1c2c810962b22b511ee83c90cd1b3a450c3238521087613b4130802d0d7a0324adf8a6110a2215c42e85cf1ada4834435881311fa2bb44669021094e58ac23d915b1d9a5e8c53a90ac951f45648668a77219a456454784650d392a3e0a58520951b00f40a58ef691ab144446a4a7da2b21986330915294ef1c4c8a64a7585764272538d0cd22b24534523914331de299638a915291af00a440e881311ae034a52dc02902465cac5764a499026034c352c00501110e1685683851491124e385915a870b18e40558a310926174401a8f471e9648d440d88170ff222cc435821f080e0a5c76695bb213a35b4352915b11f60b1c4508385227529468668fff229a28ce24c8131006a28cc06e86070c72205c8a9886b20ee2936a2790ac944f10ec424863f13ca28cc5188125229a02ac8108a27215920de8ad88372159292e6f5885d103a48d4524c70b2042456c0a2962a946700d409884992a760372518c0352e121012513c4650586454c507c70322b5282e13788110e160224576915b0d3f015c34f9020940310ec7e0812d13ca456401a914d0932037440d8817116621ac2028607289e1bcc85649e5806a127c30f91f301b927067ff90cd025a00d483c8261040a61ac42e80051d21221e85680ab1d991e4683c82051bd61e4206ac0ab006a04c444380d5102e454c43588ef12433b348ad49099ffe00d486690791212217440e92352042221c881914c910f04c444380dc921308146f582490496454c84e8649266123be334828327f9077e7ff8029219a04b483c82610c8e077c06e48dfa29a00a4096849f01ba205c40f870722b6146c26784df20420154054810491af001455f48d58a0a235206ac441093218e406a48d58a162d8a3c8c24b22a63adc84e469b8ca652ca0f9c4490886454cc7791428133433404c81f30f2205348a687130e2a1c3434d915922a6456c04e821a8d373f043c8843b219a02640f9869b07021c4c38a870d22b2454c8ad864929860ab415790ad20f2098401688cb11a704fc8104791813232a40f98c9f0a0605348a6409983e61a6c4698791013a02648668c4f05ae318c649829b2b6a60a41e1988d063a0fc2469cfff0f22318c0f98ca9110e453409088d30d35221e24e849922b2639c8a147919ffe07cc34d8c631f8200a40908886881f1b6cc5d8a4a83e72c74866869b03e60b6c16c8c93189e103c1e18cbf22760fc41df8791023a30e2469c29b0192221c15880352992450a467c70b22a5232e5768efd2b75221e1c0829b215a02ac14991fb01a521fe0649159056e127c4104849893a127c8a6845d2285211e5868b7d0102311a097c49d025d20fe8ad883785864082091c0a90246034a097c12f163120868fc91428fc74084c5e909c8f4b199c02f823e8f37053c8a64791a19a) (q (ReplayFast.packedGroup 6 0x17434e40f1858642b2059c2a90582041a02ec04700ba456486680b314ee035623288ee816743348ac80b18e0e456a02ed159219a29dc8ac90cd20f201747ff80b1213a02cc34e40b18066433412587cd10ae2174435881d2a8e02c2059ceb7008d02c691a8707106d01768ac90cd008e00f424784b522861a7401dd079007645648668f471e9619ec02e909d04961f344288eaf10ae15fc906870722b602cc85682b308361e9414280b1222502ce27680751e8e3d2c3d2844f118623941a380af858244ea02ec06504fa2a32023c047015e3f04866803d091e01748a6813301663ffc01480dd1036205c3fc881110d60354078915304de112455f8a5b0d3d03c601e80af008e43347e0805d01663ffc014848f229a04cc06e881b0ff2205c43580d501e242b4a27860d0296427402b8255047d052e33486a90caa08341648277259a04be8dd812b858e0e0a078c047007a02bc8668fc100ba02cc7ff8029091e453409980dd10361fe440b886b01aa207c15582c32042054415e80550152427412a8b4714b613dc08240d59ffe3f04866915b2f464274443915b219a3f048a6813305560aec810815109ce134c5a140b39f8201748a68133007a123c25f82af139e450c22180b308da316a059c02f049209dc84e805701122034407920d11621014302823e80bb00f424784b30972450c7ff802f025a037440d8817103a1fe4459881110d621f4c1f91530166427402b82552f46456c02e90ad289e183411f40b38cde09dc91840479f8243348ac80471ffe00a401e848f025a037440b881b1022207443e886b2a8e42b4383915b00bb207c09680290586408402a80a9057a427412a85ad010a0b740818199037e0d7402e4047a2b2433453b9159015e3f04866803d01661a7486691590e0e456c25a9143005e011c3278f0b1cfa557412482772226427402b80d5215a1a84078810705964084b2498bd101a3a22083d0cd14da0fc45e040f18242049ca7d902081ab02e435a82a705822c6c5368bc08167433434e80af055242b4350803d01d243347e0870722b612d48a1802f096e193c05980d50492219206ac0af1f82433458682770502088484e91131622015c06a82cb20425924c5e836731d903568668a6d07e22c52059c669015e193c7e0820d219a3d247a681272042137c0fe81f703de1ac41c140b18d4218fc42b885d10be21ac45b88051d6623cc20486cb068602c405985d90efe23aa057cfc1219a00f42479079005a098405780d51ffe077c096914301ba12cc40d8817229a216c3fc886b2b7e1814303870d22b6293416182bd20423a4c84e40d5a19a41e4130848f097212fc8a6914308862142057cfc1219a41e4130802d007a123c8ac87cd10ba207405786131ffd02be866915914ee00f424790cd22b241e43208fc1005a09843e6870722b6216443c885d116e215c40f886b1e8e3d2c27684b5228610144a38445087a14cc06a80f12042049c02a81e9215a0af484e82c105ba44ec1a383b30abe040c08388d9015e135a078d079219a3f04130841b005a1f3442b886b05860b2485682870d42001c14a8bc105961b7206ac03d219a456483c802d04c21f34383915b10b221e415980e905864084093829b05820b7436e8b12807b433406a9153007a026638a914c807b03548a9803d025e1954866845f025610ec0c4803d2992450c09780f11ffe03548a984ed219a0264155838482572b7c0c440f1855e052c07940d5807a43340c4812f20ee3be448790ad055e450c7ff80f1229a294421d80d481e304bc01e81891df20abc7ff890f228600d4c828465024207ca01ed0cd031200f48a680f11ffe04ac8a1890f14c904ae83c80330256062424c80dd086b206c42d879081e3433401e914d14ca062401e914d20f243340978099029203c201ed079219a06240978099007a3ffc019843508ca292c8a9443581320624097803d31ce24248a142f9805a3a643044189a19a12748a68a65093a4534866812f08f63f0417c81891ffe12748a684f1219a04b4014812f0caa08341558435140242b440b9143015621ac1fd94d31d9a456c334910500424662278d1f9228612642218c98893b3f0486681891ffe04b401482f9093a10ec278915304de2124280451ba39e413a280cfc1219a0be40c48fff005204b424e84f122a609bc21d812f0caa117c0968029025e0aac21a8a5b215a205c81080ab10d658ac49044f1887613b47ff812f0d7a026433d845b0de6450c85680ab01a6206c40b88b310d6513c7668607080e35b4480891d0e2d12767e090cd03123ffc0968029025e0be432a91f903e6454cc3f8a0b103610d422fd4c3092510d615580d3015642b20f9cfff025e1bcc28d90ad0156034c40b886b1d9a456c96684df049209dc3f1418985f2433409782af02ee42140f9845f229a11ec23687f529a610d40c486ab24ce5b120c4c655041a0624371447ba4a62a8a22fc2f9025e0abcc8d41f385f204bc15780f31f8202640a681f322990be68668fc1025e3d247a6907904c211ec090849d087613c48a685011ffe270446b914310ba0fec3298deb2ada59048a9864505fe117c8ae91cf209e620418682130e52444ca14875f2bbe150c31982f930ae073490145019f8211ec24e843b20f24334280915304c200b42f486088a0313c4866812f0876) (ReplayFast.packedGroup 6 0xec31e81270d52098433487010d22133c21d82dd10f621dc408881f15da000c02344c18876116c576802f2285109e81084270cf642748668fc1024e00ec31e824900ae00f401384c10cd21a4421d845b228600bc78044c1a0424274866812700ae3d1c7a5803b22b60b4416a97a31e7e219c7ff8813104602a4543810509aa5392213d09d219a3f0409382490076454c14581311ffe12bc21386f3096661fa257c03d004e12bc85640b1a33202c222fc183242904ae339820f0dfe04aa1a3c14d029505de0bb89ea86831bfc1658382867f1bfc00b8211068d0a561b28bfa84c30f2c1f886ff002e5174324851f043628f402c862f2f962952127c6a9041a19541c142078f1a1cc48cc41a99ca61d820c4c041046d05de0138ab282970ff41ff8c72827b07dc77f413182ee55dc4e740d584a6095c88640b1a3d646740794087849e04c4844405d8daa286201dd159219a017401d82bd0161017601e802722b200ec85686a100ba433438987110e0e45348a9915b01aa09dc1ce82c91f8210ec22d902100aa450c05681e908be049c31f802f10de21cc13588b31022208c30f8407010e34cc081405d807a009c8ac803b20f2433415987110e0e2f048a9915b0172106c130805c817309ec16383f0816721ec42d96088147062486290b104e23e9a033c14b20c23e9c13490c48077019c8ac909d219a028c01d869d22b243347ff80b32042456486682c3016102ce103803d004e3d1c7a5824900b60494054922110f621dc42d87f91022207c5948e930f4a040c83c860f0372066c14182811f82444c0148a87067e1fcc0d481a7100622ea01dd0cd22b21a7405c90cd22b20924383871322b64534161902100760a04059403ba19a36748a1803d004e41e4102885910f20b740a681271f82378401d40a3a19a00f4013915900ce092485686a101463ffc05594f9110a41e40968fc105061a72051d0cd22b21a7409e82b3219a028c8ac806704920a0c1408fc107e20a5438390210596456a09ed0cd22b21a7486680a3213a456403387070e26456c8a68d9d22860d0481080b50282137ca48813d2b0a001a1a0d0ad04920a54c5e8fc110ae0a0c35b40a3a2b2028c3304295a19a00f40139159215a1a8422f40a3807a009c0338249219a0a547ff8bc1056e0a0c7e0812d014621ec16e40a3807a009c866909d22b20a547ff806704922f0415b82831f821c1c8ad866900ae0a0405191e2852b433401e8027213a456403382490e0e1c4c8ad914d0cd236748a1863f09a60a0c1408fc123c6444c02b802f0876139c8108141058658ac856848f0d42101445788b7117221ac4898815052a1b2cc7583410981139e01781271dd22bb2269cd9d2286433401e802700ce092483c820510b221e416e82758242080a0f9c1f304e9130619f8642896f02e4258c1492c5112bec5e921a893b102c8f6447b86ca2f72033d159219a1a74033909c88bf049cb244067a2b243340338fc12e0e29da033c69908764564866803d00ce106c22f83430161117e866915920f20acc016869710ae217490688132f462bb441f40678496095412990791f82444c3278a072e16413c8ae869908c6119c8a1854f0f55018e0318066849f04c41279060889f482c3aa94d2886b16d449444218b6a52ba204c4af24710e76327920e870b2b4478e412f8c5a0ffc4ef812e86cf143c56243478582147a127c24f1f4d09d629c8fe283bf09d413981de8687193c43242a78bf2637a11ad44b03f1077e79883f0823f0e7439782fc81bb1ff462840d981b2000c06e406d823e077c03641f780a63a820f9c1f31efe04947c341f3824e04b47e541df80d2047a0dfcf451e5e14d4764418983123eec135910c831309bc1368fb28297052c7ca826f20e5052e13182611f7504c682c826104963e82097c3fd1be504a621d8420820f10ec22198ef227d028e21d88b31022187c55f914308b6453202eceb71f81011e02a8129020900f686680a3229a299401e814b0146453402e8047219a3be414182af259a3ffc21d84631466450a01ec0a3229a43345329079219a00f4023805d029604bc84e824b014645342478107215a06247ff80330262037440d881710b621ac7ea8607289d0626866812f213a092c334848f097e450c428843b2e4104be33486490d52083c13e92cd059204ba083c14b0146453402e8047219a00f424781071ffe00cc09880dd1036216c3fc82c320420af484e824b09b1041e10886690c921aa47a48f4d0962130448a82ad072e0b0c1c1810723760a14966414b8146036e8a68aa32199028e02e814b0caa011c01e84b91ffe12cc8a18035219a123c0c4915b0d5203548a98639037e42b405580db1462206c21d87f90146427410f9021028a5642051c041041a019413a867301460b1c28a8382837f011c0a5818922b603548a9805d0caa010401e84b91ffe12cc8a18035219a0aac1618235204209d491a838b2139062602e814b008e00f425c8fff0966450c01a90cd091e06248569077119d0626055855701b5052e02e803d09723ffc2599143008e433421a814b22b6017401e84b91ffe12cc8a18035219a123c91a80db204202ac078414b80ba00f425c90791ffe12cc8a18035008e4334247879110ae2174906881d246a036c8108005015642b415d909d049635c202ed0cd22b2)))) (q (q (ReplayFast.packedGroup 6 0x462c1c4469f987605d45d4469793de009c55a4695987a009c68746659ebe2e0a330c0271911191639e8bea8bfb15f42fe4643a99a349a31ecd0b004e30e2317ce51004e330230fc781172117f60ba832689032e245c3932517150c9ec2f975882ff2fd42fe8bf28157174c9a08951252e608c1dd81bd11321064350895725c649ec45e832727ae1dfc2f692b715aa076c0ec918b0aa613ec055803102fe232441684808c270dcc9c643af875e6282307c3b915525332306c50b09f618345f945fd8c2a17f457d84fb0c1b4cd45fb46078b124c8c47e927b1532068c302c1bd144917ae96b8a828bd317a4b9a8e368bd3143c3f88d748b6b554ca1f457fae96309a29bc5810e7a502c29b455f8e661cf4714809a8aaf0614209c591082514e6619981f1869147e45a89fc8a3b5cd4689450f8b22312a0d5c5e32ed90206287808111ce231498781ab28c1146e5418bd28a0357fc61744f1a1c6436c24c8fec89cf1dfc0de88a089bf1de43c28c8684c309845c844d591ce362a269c02705b9133e65980271c8913066868027187512bebc284c884335a1410c4493a68238fa20cc785071d0d060138c2c867f34140138c30861b2d7c0138b1685970d5c63542c986ae2e12163c35918ed09866608c3b2702321a03bc07717f9093e0b496c2847f2e1464b8c6b112a31ea10ec4191b0e009210bc895172106c62878685010206c499d41df8776579a0a0d505271d04ce399928a82631a1c7ac412bb05a1f1207bc401119a4a5c96940db8d9216f206bc4ff30ed02ce1df96d4815b0d8c30540998106324201ec02d04d2112477a86088077000c7e0803b219a00f4090812d024e04cc7ff80db204100f686680ad007a4274164915b119e02b404c803d1d2a427201ec003007a009c04c8fc1219a09545988d59015a02cc8a684fb02263552059c03d004e051c59840ad813243347e0803d004e00ec8108055015a035c8a9826f0e16456c35482bd0ce602cc32a89cf02563ffc38084cf09a9035e056809924aa00ea056cfc120420154866803d004e427412a80ad01ae454a056cfc1219a427412a80990076086c1304099a19a000c7e0803b015a0264090812d02663ffc06dd14d0972080408e851c8133036c04c914d01e3299486640db815a092406d827704f6444c15d9079219a000c7e0803d004e62cc07b802d0076081410b821d22860c348ae84bf0a35036e04c914d015a092486680031f8200f4013909d0e1a456c5e080f100ae00f4013803b05ba08fc43d88770c0a183442d886b2c12513c83c82af1ffd026605690cd01b60b248ad88cf015a036c15d80db04ee02b401d8003007a009cc5981410131036e12490cd1f82427402b80db22a6198c01e8027047d036e7e0909d00ae00ec31e80ad04924334001803d004e04c406d915a82631aa433484df05861c041658341049e25bc0a098b2815b02b48a990cd092604c47e09021057a19cc01d86a9219a049c02a8249016619540ef84cf02561c02098c0ad22a643347e09021024e0154124803d004e427406bc663047d02b68108249219a3f04056915b04c209dc098803b01661abc32480d709720ab436f40d7a0f200b4866812700aa00f40138fff0152488426a887b10f2133c408881909823a1c06b4261a19a40848ad8fc1024e015401e8027213a036e332823e815b3f048108249015a427413b82bd016741e48668127007a009c856964905ba181c05940ad8cd200ec3548649219a3f04810812700aa092406d814b04c208440568633145a494c6cf91a123760cfc3804261895e433206dd0cd0cd200ec3248fc104c21a42056c03d004e00ec15682ab047e0b747ff90790c0a600c43d404785562432001d0cd0006011c8a984e7015902e60cb85891b4102b606d90cd1f82011c8a980032042124c866812700aa09bc01e80270ce60af416390ad015a02e4866803d004e00ec4e7824f1ffe133c26940dba19a011c8a9800301b6139e164849281b743340239153092643347e09021024e011c06d800289ab02a4269ce852441077e866803d004e42b40568105103e486a06dd0cd22a609bc01e802703be02e683c80f70c11011e001803b0cde192491780031f82011c05c80da82631c348a640b98cde02e4810806b04f60b141f840b9808e456c01d86490cde433401e8027024e02e40988694817309ec1f882b9219a00f40138ccf2159011e01d80b924a9000e001909d1f82433426a804722b61994386914d219a095402b803d004e00ec11f8121025a3ffc04cc4b909a5011e84e800309aa3f04866804722a6198c04c825500ae00f4013803b047e048409685eb1ffd08fe90e823e808f433412a8057007a009c01d8047259a453421d81331dd200ec55f80891ffe00b44e7907889ab3f048668255007a009c810812709ce454c26a915b243a5e8a273d0cd1f82049c12a803d004e487410f44d5843600ea130c12704aa00f401381319dd21302001c003219a04c48a6870d22b6299401d86690d52098438084278226109a098c03b0006092484e8fc109aa454c1458131219a3ffc096803d004e487447a44d5a19a00ec023915b2f46483443b803d004e43340a382490076134c25c8e9f1ffd134e28e8427823a07f2023c6a909be19a41308700800700f40138249204243347e08427229a1c548a9870d22b6) (q (ReplayFast.packedGroup 6 0xaec14342098c2a23fc98788e711fa233428885d5104263dc5419465287a49c40b4898b01061cccb2985911b32359c25585b7019e100408091bf1add01ee29080cb0a225fc447e927b252e08242ad85210a225fc447e91cb24f6032c055807b06a6279c1fc82990bea4d5c04185a31a9251f4b298d468b47162428885d50d7e168a1fcc2d90be901ee2ad85210a225fc447f930f11ce23f48e588cd019602ac2ea83f913ce63dc50e8a1b26ae209ca3e927128ca020c03d8d470e761cd433e96531a92033ca0d471b8eae061419d455b8a421444bf888fd252e49ec06582090ab5046608c82bb26ee1d6c14391bd001a529a104c22106ea175410480c92de61af43d387a30dc64e9a104c5d503b607542d58169041234e2362d5a50efe1e9c06489708d8306f4ad2877f0f4e1b041c8455b8a421444bf888fd252e032c05585d50ab60d4c4f381170efe1e9c2fa86bf8e222a022adc0cb015617541fc89e7022d0fe629085112fe223f494b927b11f6225c06585d5037a5694a03943f0efe1e9c06481691815032e05580cb0fe60f345df98bf2c620fbc32582ef05da62fc0e5979d0baa009c4c2991502361bec3b082a30c6608a43ab833b030a2af2065c5210c2a23fc46288fd252e49ec47d80ab0a2204841e6801d0baa14ec0ee877f2b4a50fc3d380c901961af436286bf07f25f7c3e6841a87f317b44bf8bc50b0e5dd439a8bc9159a178c5e197ff0d0a1004225855b07f2139a290c71b0f9a02ac40281fb13ce175429080ab0e3607ec99188ff261e239c2c483cd003a17549fb943d2e6a2cf40418b331532594c59a48058e361fce40a87cd86ea278a398c19910951c6e05587f313ce1c6c0fd8af88e3702ac3f983cd003a20141ba822103f62c1c2c393f3064e1b8e39981690675045e9fb8bb08157045c05585d526461b8c47f930f03e61c6c39897df296e020c2f28081105a1f32398c71b022e07cc05593230dc6162439883750f211cc62ea932311fe4c3cbef98ab27ae51f434e471b8156045c37187310e351e4647f88e72fb51c6e0f980ab264623fc987871a8d3b351ca1e8a832f8635320f9c0ab264623fc98788e7022e07ec3c880ab022e07cc37181fb264623fc98785d50d3a20b61ba87cf2e05139e2f084e68a3f174c28f429586be0a523fdc5332b611ec60a5956e8f330d94a08469b86be5dc21b3c12106cd048e01481228bdf12fc34d419d8ff62a0a07ec5ef0339028607e80a08d3b62ac2c4879883e74c8c47f930f11ce07cc0fd879083e71b8c1e481f30e62072c3c781fb0ec21a72371c7330eaa1b8a398c375264623fc47385892fb51a7699188ff261e239c9e69735287a4644599809b08271ccc4b941f3a64623fc473858903e60dd469f41f38baa07ecbef93d7165d045e055811703e60f2441641f3879207cc055932311fe4c3c3f48a3d0e35045e0f9851101560f242ea81170fd228f43db87310b12168c01d914d219a5c1c34e411783e607ec0558589079217543f48a3d022e606c99f8d50822f0f241f88353264623fc98788e711f64aa43bc93d731ee548ca4a94830d9a4644413947f28ca05a46a5809b1a8e1ccc03a86e70e160474977841308663ec408b80ee8e3763dc20d41f383f60f242ea81f30e361fa451e41f381560f240f987b1105b0a6cb0e974d0fd20fc41a98321063e0c740cc953d05620accb70809a9053047400b94de900708ac19d804505611ec61e481fb0baa16243f48a3d0f334cfc290d3f7165d07ce0fd80ab264623ec95483c9004e07cc29d89670ef252543e28b430dce04746b19565234651ec2d985c50906046c0d08db531a614823b0c7992a6d07ce9eb8b4081570f242ea80ab1006144430a88fd120e49ec41287b1315607cc4da89b717e24fdc0de8bbb147a1d84b0c80f9105203240678adb2de520a61108375026a568403a816924020a1cb81866f130507cec55861511fa49ec47d92a90792175406b91a3186e20a41ba8221237a05a441681b70b5216ac0de81f912aa1f144ca85690ade15d42bb8be90dce045c153803f008a07ca416c5d503ae4dbc06496f30db2238c5f34829b15617549fb88e31761035e30a88fb01f2047406b88e317d11ec65e788030c2a23ec05583c9004e1dd461b87b103961e3ca3d83a50ad20684151898502361d542f298ce8f63200c30a88fb25521ec240ac5d53229200e05585d50fe662ac40181fb123e2be2401c1fb16111fce0fd8af48a9b13ec2a697eb10051dd607c811d0fe502ae1e485d50fd228f405588150c2a23fc473991505365874ba683f106a60c8418f831d05620accb70809b084a1dd416c95a9177120869fb8bb8902b0f243f48a3d100b07ec2ea93f715e502ae1e487e9147a07ec2ea82ff07e20d4c0558511100a2cb45dd480595aa2cb45d8480389da13ec65d8b008fe7035c5e340ab960e2c240558af88fc72a4415b47cd8d6e35823c8d735150650f40b4879116d11ede9fb8d528f5705a43c8d21501351d861108375070206f48de816926de568460880c90db20ada1d0c4fb0a0a3064bb48c10871f1de40de83a124d6608c1c782df0e661af414887b68e635f7c6be471ba7ee2cfa09dc71b0e3219ec35e828f02760ada371c67f01351b7e282984a8dbb167c25046cb8bca1ade2c898e28d57162499f417f91e205fa1c4d647104e) (ReplayFast.packedGroup 6 0x36e03b8b07184a033403d861511f64aa429d83c503960a6cadb89870eee468ca4a811d182d035e3bc807b00ee2bdc06683c50396185447d8bbd25520a6ca4a8987176a2f62068cae701b503360689883019a035c44e8bee81af06f4066807701a2620c07e990701ae17540968c0f06b21444ae093bf0e665f92096d5fb019903f6afd8b0681af026c0be87fb124d034609680d117e203341e4807715f2185447f88e700f617542c3807d01ae03f4a798bef234604d439985e50fa104d60db85a90b5607e44aa811d17d103f648588fd24f61754c8381d917ce05a407e955917c904b606880cd00ee01ec2ea81bd0d06641c36183590b0e242c47e88ff24f6239c96c877302d25564342813481fb537418893be81a30334821809a819b01dc03d8bd115ee033404d80d1034a0f34c418bdf27e627f42c3873311fa23fc48083270a0e49ec462891d02d22f5cad292f30bc62b342b3855117aa1f94200850d0dce4f84342812d08a1034603b807b15ee2f445f085d50471033603d8bd1019a15f45e885d5267e2f82066d8832eea2f7a03bc3b703f601ec34d938300f607ec34d83b700ee009c0458bf9019a0f4c068811128f628248d185690aea21843f88bf50bca0d82068c1fb004e2fdc06681cb076e022c5fc807b0d3601dc0d285f90baa0a6427d8bf330c657042c88bfd0e6617945b2963925de03141d440cd83f6009c1db808b17f2161c4ce899900f61a6c03b85d517c657ec5fe85e5019a04440bf829911fe2fcc4738591273a5c644cf86f50e665f1a066c1fb004e2f8c5fb81fb004e0edc0458bf92bf62ff42f282e1037a161c4cd899700f60de434d85d502fe0a6427d88fb11fa2fcc54095c1119a164431b867d0e661ce4c8e9639235a40e42008f1702a611dcc4b84a3019a034407e43b780f607ec0138bd30baa4c8c47e88ff119a239c987851b24e2209ca32943d02d21ccc03a867b1bae5cb41db8591284a37521dbd72d09f64bbc2c88dd325e2153c23b85e5080212843648dda80fb161c3ff407780ee16240fd807b264623fc98783b72af2043c99188ff261e23ec954807b004e06649eb8dc114260f3c2b4807d1bb61a6c9a48dd70bca638a03ec02728fe01f45e043b7804e55e46ee407783f601ec0138bd317fe4f3c5f18a130aea01dcc558bc080ef009c2ea8bfd0ef201dc30688612fe22fdc6df88fa86c35f448d642998a161a14540413597aa301c9e78be480f7124409a89e700f6080c09a81cb092201ec2fc83cf1426043c14d974d2f3a15bc0d097a905a63b14121858323aa03940a687b0826b124403d8027026a2f8c2c4932303320d9493888fb11fe548c399888d11ce4c3c0b49465104e19ec03a816f05be0d348f2823b14ce35120b7c3392e660cd209ac16f05321e2409a932311fe4c3c47388fb111a124403d94b701061d542f2896103322a0c1b29465104e05a433d80752df25ee419c891706f90a6603d8135296e020c99188ff261e239c0b78491004e0a6455b8ab9150649c40b487330bd10a6699188fd252e17543bf977b01921e9c35e96f306fa0a6209ac07b040605bc1b0878900f6009c2c3899d133206f424885d502fe23fc48088e7123a4e3c5d982212f9e2fd428283b717f21d542f2937107c60ac41ea829d0ca220ac09a43e381925eb4b7043b780f6009c24883610b0e17540bf88ff11ce4e3c5d997cf17ea14141108901123a23f4466899d133205bc0de85ed09262fcc04e83e30b4e4f2414e83d5021e194409a82b701ca59c4a25966e826b0a7c3c486bd0daa34bc3f281350dce0eda249d451148a496c0b4873306a60cea1f1cf9d16e611d497a8bf686c301ec101807b004e2ff43bf8587092217540bf8a9911fa23fc5fa929711ce03a43d3938f0d7a5bcc5d9416f80f6148499188ff261e0d8424887ef02de1ee436c94b7010600843e7911086c3124403d85d50bda009c3f6852126460d8447d88fd0efe5dec2fe92a9252e3d1c04187a709ce125423a84930bc60f8a290c07b0baa009c48f8bfe87c74c8c47e92970b1217543bf977b064e50fc06486070f4e00ec0b487330d7a080c2a892f1029e010c2c884c923f20f8a1b0c02706c1129607487e280ef2ff403b8bf50f4e1414573417f8bf605fa248c02700f62f021c7c5b726310d869eb8e5085331fc488983610c1509763ab833a8413220c3fc893c827324344d04119904e01d4a32867b0232097412c83ef211d04664408826819705a419840ab8efe1f1c4a8927b11324a5c1c7407b81560f3400e8521019601ec09c89e7023104e6288812105fe17541a980591042162497488fb11fa23fc48388cd11ce4c3c412819931ee06cc0d7934902aa28e451a8a3702d2020c6af946524e21644aac86810cfa1cccc7184ab1ace143c2d98401019e128c25291bf0b3e1c442488d6f0e3e03e437a96a4823302ac29080cb00f60f3400e820913c6088430a8901123a241c41288ff11ce23f48e58511079a00745f789b3136206f42c38119234646f40b495a12aa2032460796f32df6227c36b86bd1a5e04d414493ff141904d612182bd1ab504662c38bef037a26c44d982210242175401380f9022a04d406480cf2de65bec60782bb02320a1c04c8f4f007e2aec56541358b0e088409a893100ea05a490094ef067504de11080f9026e04e406480752df6))) (q (ReplayFast.packedGroup 6 0x89c8c588ff11ce06e400a80a30afa17540ba8bdf13122634a19819b257a4e3c39e8be11b42518c1d58baf0eda1e5407c8bd5013a2ef433d97a92b6e290c12097aa8623475c6124227802a026c8218077296e2e6200ac015035904be30e812e835b01dc0fe4015814606b404d8311231623fc473801506a60dd43a085d527ee56a45dd8b711041005605181ad002a003c04d8311231623fc47388fb23de06e42be85d5285a278c1d582270f2a2dc472b83b71366121439984132f1e160c29d44859366395c3b694dd0cf6121460243b796e2026c01398d502d237f408d4227802a28f4007809b231623fc47388fd239615f42ea89b70fd21e3c1138e570122025c4a243a3853621d200ac09b0622462c47f930f11f647bc0dc857d0baa009c0cd942d27ee50f46d083ab177625f407c957316e2046c0078d912f5258743e98ec505de338400a822d1e9e4a22188c09b00ee17541d1835306ea11445b883110baa01dc9be83b68747026c2be80770baa0e8c1e185ff11fe239c4f18bab12f61e545b88e5717521cf4a31876d173e19ec242c09d1b910e8e03b85d507460c445b88451a7ee335a1d1c0770baa1cf433f83b6835b06b41d1422787861e3c72b800f0136089c6e494ef08250e8e04d83a306a60dd4aa080770baa0ede9fb8b948747028c04d83b7062215f42ea85ff11fe4c3ca1e83c32ae6026c2be85d5001e17fc47f88e711fa472c3c782ff00ee25ec9fb8b95044e1dc420987332dba53743b68401173e19ec04e8a4324ea37248ff81cd02cd089e007878f002a114456583a3044e48a2228c02705da5e3c2c1811a88270f0c19a968b06760bbc17682271b6a360404882411b920b5416686692a710c4603b8310876f028c04d857d0baa0edc1a998c70bfd0ede3e1879d03771fa4ab9417f87562382051c09b02fe028c0dd8077076e00741d5986d19d256345cd43b7876e06e420990431b99104e53d959917a10ede03b8ce9124a3402051c1bb01360edc0dc80a3306e0072051c3b7013605fc8c588fd2396104c051935715f1028e04d918b11fe4c3c05185d506a60dd408b817512b5028e0dc80a2882752dc5f740a38136462c47e9297239649ec2ea927d03b62fbc32280c90f461af43648bbf2de62f9c5d88537029e146434c80a2876f026c0bf8077231623fc987943d173508e603b8ba915fe33ca0bfc239037651740bf43618a164532188c69f17520d94a91417f813601dcbba817e837706ec04d8311296e2fc2188c09b247e06ec04d80770622022c674431180ee17545cd97df0f9a331a0ddc1bb047354bc04d41bb837a026c03b81bb24fa2eaa0ddc1bd013601dc0dd927d15e106ee0de85d50f0a17b404d8525231623ec450847511fe231447388fd239649ec95480770c0a1e1482587c517461b9ca3597fb02262e7c24294b52e864cea0d6d23f013505fe5108ba882f71fc401d413591fe239c2c38772824f1d9c3b291990f1258844b087d302f5036e10993ba819b06ec15b40818d0e1cfc54d407b8e06438203bc07b00ee080a03dc07d2e2e033403d80db00fa4c8c47f930f11ce23f446680810396620c03b812704720664a32943d104e0d9433d809b00ea5fa42c894c51bde10040d681011bed049e09a807d264623f48e593570136033403d80db1be223fc987808100ee1444541882706ca05a409380db0102072c0804127ab0a42d4c5f81270586405a09ac07d264601ec06d8081317e27e447f930f019a63dc6f888e705360aec398841a819b01ec06d807d264623fc98788e711fa233447d988300ee17545aa9191104e571c03a91910e6a519431b867b033225a42c497350cfa2d34b298591169e531436485050b3e5c92040c07d2e2e01f403d80db310601dc0668df1296e026c0408135264623f493d817f1b9a63446f7417f86ca144c85885a31b8904d6991817f02d204d20bfd883079a52dc04d85e3264623f494b955902fe08e4a1f87330aa2105cbbd80c9034a04b43f2927b11f6225c2ea86c105be4becb7b89de84731b346f3417f8d9a370a09acd3511fd04b62b38765249d020699188fd252e14ec6bf943f2c021ccc6c292ef0bc64c8c47f80811b0503360668b5481b701f42c4932311fe4c3cabc80da81fb0fbc14740db80fa036c1e281cb01fa1e3c1d1807b296e026c99185e51be223ec44688ff05be066498788e706ca5194c71834d0b2208ec3988d3c81b701f42c4932311fe4c3cabc85d500f601dc03e858901b64c8c47f930f01fa04b40bf8134825b4c8c47f930f0d9a50f40968de882ff1754355807c82fb08ec3cc41358d9a50f46e1812d8d96026a07ec07d264623fc98785892af21fa41e4807b1be20fc206dcb4b267e2d5a066d32311fe4c3c46288fd252e16245a58327287e58042fe8b4f01362b342f18e8a80fb01ec03e81a5019a072cadb9883177a035e44e853a80fb03341e281cb00f601f43c783a301ae2f8404583590b0e242c04d88ff0bca239ca7987332c7216449df8c0681af03341e2807d039646dc06b807b0f1e0e8c30a88fb11fa472c3ba947b234615a49fc80db2742026c2f2963881b746dc5de40d7819a0f140e5807d0f1e0e9403b807b0bf2175457b808b06b2026c5b286b9236e1e3c2a682992b82104c57e407d81ae01f444e8c2480fb035c03e80da81af01ec5f080d717bd) (q (ReplayFast.packedGroup 6 0x89e3c7874b044d0c86b1a82232f72610c984410d853658d4086421d8142019400a8077063e0c840fe83c72f3a1e5414d95b702720e7c0e781cd2cce20aca7b86f7064a0c6c10e4325864a1ca4215421d878e1e54adb81cd05360e7cb3394f70dee5e740e78139105658d437d85f70aa258e468a85910c3647b48f1954f04820872190c07703fa028418f8065002a0f1cbce8795053656dc09c9635073e07349fc810d0637319410a804b063504362a8920b02190c7e0dd80a084bb1a64520861704b90a961e1829b311a5d34190831f063a4bc42a882b3056216442f7411faf3a0b54169824304820a8c152937905de0bb408f86330eae104a032c07703fa02841e18064864f5e745b0425d948248b4287406580ca0dd405080150baa08a4c8a4239af3a1e5409c8e571b6908c62c48197107a4fd2114d88d2e9a0c8418f831d021b154497895b52512194c2c897b480cb028400a83c31d5655cc3f48065021a06ae3a79658821b3aac09c86fb0786043415182a50c661d5c11485072d15043609c87951cae1bec295963512be20ac6e48051059e0a1c11489de80a3090413b9377004a0cec02891a080cb1fa409c83270f2a0434152806526b606aca7b976b13be1d5c19a833302d22434118854a8357159c697875704b904e600b8113025d01963f48327021a01941cd82ef054a0a8c3ca8e570df618cc3ab81ab0e360cec0128d8102d20b5409c85e3082e4b94118c57b2f3104e63f4852b2cda18642a2865d0d32024c09c41ab85de1bec15286330eae0a8c3ca8e57064628bc11c82310356143c2b285670ad200946c094f700e61bfc0a78e53213d01961cd82a505461bec3ca85f70a56175415e824700d660bc00c80650ace34bc3ab8239067604e4972924502a2106c93c84ed25bd04e62ea85e30a8a186492e865d02a219ec27692df083504363f487951cae1bec2959635073e257c177813908220b34167810d0226277c38d8a1e88231fa42fb852b2456091c035806500de0b4c3e989df311e48cc3ab857b0d320cec0b4950301923ae475343278df60c9c6c88a730dd204fc2c14327aeca0bbc14d976f0df61bfc37b89df002e33f449d8757045a3664064814d02924a240b49867081e394a12ed8b1066508e619198e4814301dc05183270b0e028468c88f111fe239cc39825d04721f345d443279e760976051825d1b9a01dc680983917dd09760518bef0b0e242c47f88e7271e1f346a840a3864e09743bf80a3014201dcafd851f0d9233b2193c25d0146028422c807713fa23fc47388fd252e49ec2c385d519be4e3c3628ccc84bb028c12e8077095d097605189fd11fe239c2c38077271e331c1ba89e31735028e95c80a30372028400a8493121623f428286c9252e59fc5e8836524e25b4c208880082571b2494b88cd29da497c07b40a3a5720c9c0dc80a1002a175448588fb11fa47bc46684950256028c4ca8991177e161c57c8117033650b41ba8da1075603e412e8be92cc61bfc5f282d305aa537414e87330a4109761108f390a0a11dcc3293c901920a7c14e96f326ee097436d4495921623fc4738be70b124e3c3e68d4888231ccc2c880f6864f125420884950142116424d85d5182216249f983270e6605a419d97df1ad1125629484948a6f0fbc0014521844209042904529a76a0eac2ea87e9147a50143db4521a6ee0cea28ec73301ef05a407b854e81a3141406844939b8a124c5f3450d97324f3c5d544af913a33a2050c0a301411256a028bf081430054257890b11fe239c0508bef2ca65cd470b40a18a1a06e4257890b11fe239c05085210a3a5cd424a45218256028228ed653002904aeb0b80770baa4fdc3fe805913c5028628684af02562be4050889d17a102864c78993121623fc46288fd24f623ec24780150a66175417f81170336618407c981f17d202845f295590a3202740b4979b02a1028627d98610b0e175434294dd085234c49f1873b089614a4417802f01422102286c077095e242c47f88e7002a2e6cb29973519f112be79d801500ee12bc5d4890b11fe239cb29851c895f161c00a85e300ee12bc48595fb159a14349f944af8b0e00542478077159a4fcc193873302d212bc16f833506ea1a64403851b87de454a257c1bd121623f493d929711f6225c3bf879e825701dc2ea87e9095e242c47d92a90256146c5f797df276a065c6a883ab0dda28f46e6451b8baa01dc257890b11f64aa409581b90fd2146c5ae8af90ef24aec9bd97df07562d2c51e8b2e8a3701dc48588ff0fd2161c00a85d50a3612149da8197075628f43fe8ac306e6253c0b495592866386228dc90b11f64aa428d96171b9e1de43e294950dce5fec6e3451b97e24dec5e8412b9a062c9c0958d00895f161c5a287e900ee175428d84af175208e469497df2b9a33541d58a3c8a3701dc2ea891f1655143619388ff173233ac462930f1d0112be3bf81bd0fd200542f185d50bda000c7a3890b0a3e23ec35e814f029212ba283cf3926ed139e1dc8402894701dc5cd971719d1125624a8dc282571de4a4a812b19f512565f28e170927272c99144918f1e56da242d1d717e10ede674933f19e9089e14d8d14814701dc751401580ee3a8c0d68227013657ac04d8227231623fc9878015014615f42ea83b716e250cca1e8be0876f026c113951d0136) (ReplayFast.packedGroup 6 0x1644a62830f9892100436486dc83e7002408b80a303320d4c0f9830f0b1e016400394eb063a0fbc1928cbd197e1cfcbc89365034a581c49785cd111204b40b48634864b0664a7582e12bf633041e6964321fd0c7615295ff06490c3e1878c8483e72c346208c4318a2313c3bf8589230a5a8454c89a311fe1ccc624809b261e4bbc4239466814707cc1ba8bb916fa028c5db41f383be02841a989a9135a30845ee8bed0bc21dfc0de873f26be0b8454d9365127e19f434085550ab2154c446889705ca0d341c887a91265077e5c88b8f170257ec5c141178ab60c741c7800906a6517429481170262077c28d850683bf147c0f98b5a822f09241a981df022e1e141ef83bb26821a1c9ec89510af657842c585e50eaa300c97292f1065a10040b486eb292630321efc07727aa0f7a08bcbed0baa045a0efcaf9160a1e140ef4529871e156ca2e83530b3e5bd4294459f9846146c584455b871e00241a9945d0ab61594098857d8f0a2e3c0efc58703bd159665f851b1641156e6428b1317061624c7b9311300915362c3950729e5152e03b80ea8a534e545bc451f96b62d74adc8b268a37161c34393993009143e2e78c790e8a1444ae044dd87764d040cc8f59217e254c257c257276d11f65f683f51b950fe69a0858f09ba254a1c7c4af08fa0e3c00483f909b72ddcb7a8c2087f30fe426d4507adea2fb226dc24916b62c142c78b370d0e4e3c04d892f252e58045b6832d0d32146a257c47d071e002425783f916ed12be1a983f901032d6c0408b5288fb0e3c24d442b8b0e174c4a58b80871f0024050876b07072c7cb7a8b90861f0c3c58942179982085c63b4335912a2bba193cc87113a31a218ec24906f50c3e643830f18d10bb65f696f516b50a9661c8cbd190a4a6c63a424b8226005c600421b9dde297a0e0c0e5030e5b82071c3292f710026004878f078646dc19a83ef071d01fe04d818b2a1d011625981c080130e0c10d8327184206640e581fb16ee01146bc807f15d20f1414d839f155e1e5cb7882df08fa5e741a9837b054a0c74176882701360ac4071883302ea00244469417069a3e341258f8a84370c9c23e838304360f1414d839f008a0d4c1bd82a5013610ac9be8c2288fb0e0c19383c5043632f465f829b073e01141bd842b85360d4c152831d01360acc2ec847c87070c9c03b821b008a0d4c0fd8383095e31445c88b1f00fe10ac152941d013512be1e2829b073e01141a985d306f60a9418e809b056611f635e84ae870707ec03b8b931982314c5908ed513f90c9e10d829b07060c9c1e1839f06a611f407582a5063a026c15982b10bb61af406484af1a4a34cc610447d86a639e46938c23270e065c7018a17054a39d2193cc3907860e7c16f8cbf197a0d4c193438387060054152842a87070f0c14d839f05be086c1a9838304360f0c14d839f06a6174c21582a5063a026c15986bd08fa12be3bc873d2cee56a223ed52d172510ae022837a870733044b28c3a864f066c1df9317265908a673f8c52807f10ac04d4013807e0852005c01f0026002c00d832684371e545578229078e5e743ca804506a60a6c37d95b7073e07341f787e1293a136c37b87652cce005c1c1831d19fa24ec0fe82b3029a052410d840f035212bc23e916a895f026c00a85cf011a2a02254cb8f09271a1c7a9442b892610aa24dcb8f2dea2c7224ac09b0b024f2c8c54493802a310444e8c50885735040458c4e882f173c59642298f2a2abc0fe804506f60f1c11444118a0a03da1efcba716f64e545ca4311972230842ea8820860f41c418390f4808b0c44c55831113ce0f14022805906a60f7c65f8b8f197a163c0cc873f2f2258cc49686e7111a0a6c48196b487bf0c441e281cb008a01641ba800700e60a6c55781fb2c6a4c243cb924f0b22227465086cd163d0c46188800716e201141ba835307be32fc1e18c390f1e1794ba48b8f23224cec3998c9f0b22089a1efc0070bca1e3c022837506a60f7c2088c330a0a174484b8a810e661d24982859107d6089a208c78f31ba2ce41f5833487bf001c2f28b71008a0d4cbcf8f5f277e328c2c8965331c65a243c54311808a0164188835301662dec61c8c3b187a1624bc8873f0ba61de4a0c9633125e0eac37392972d6a1e8414d827331890e6e0598325187102ce1cd858701663d7c44e8cc0873732fc5c795c5197902ce5c980b317210c961a98c3b0e7e174cc3194dd212e13b427d8c31186630d42c8843309510c461e38795008a01641ba800706a60a6c19a9635073e3454113872d0b2253dc37386ff06222e3c64f88d119610c4644e87ea80e722745c84045808a0dd403983c701d501ce022837501d61e5488f8795066a1e541ba8007044e159c1f796ae808b01641a9804500e60f1c188832480e74594039431180b20d4c1884073808a01641a98325008a01cc02c835306221e5419ac29b2b6e0f7c1cf4073808a01641a98073064b01dc9c1889d175101ce0dc979d008a175402c8375000e0d4c1888795044e15942b4857b29b623f493d832504e609fc11182150aa20fec14d83a5245201cc07c9870864b076c06495b48623161ca6d88fd11fe49ec4738bcd268e0c42113d639243e46b2022c3c3000e17943c78375044e46bc4b080450de60c82022c78f064a085402295b4864b17948d796e12b69))))) (q (q (q (ReplayFast.packedGroup 6 0x209c54191910d9a519404d884702d21ccc39d87350cfa5fa42c8830f0a9d0c76040831d03fa01dc5db431d81022df218bc0072ae50bb65a983f516ed020604081fd0792001c3a34081862e07f403b84db03fa0c5c03b80070102279c1768de3063a08ec16c8b051ba216d434381690e665aec7a9431d85b22c141b98687212609548e2408183fa0c5c03b8007034a0dac18e8aaf05b2020218ec36b216106ee00381ba86331444bf8431787061dac24d430580ee001c5ca821d17710bae42295e51cf102ae2f080aa84630f1c3ca800a82330464663417f96762d6c0988b7882ab2c9c44a8b2a825b1744ae0411997623d7c6a94117869a0e4418b87a30cce1a844348641122101f603e8bec8147277c3f2407d98424a6c5d34009854a045cafd8394800f04b403e8119000e01641ba800906a607ec051815531e205fc07540a380b20dd40038249014601e418c417f82fe2bfc17082eb0fce57fc286417f89460c145f381eb0b0e14140cd817f0039055603e81fb023201640048155064a32120aac119025a01640aa823102fb51740be423197122dec2c388f1272e57e20aac12d00120d4c5c18c7f185a05542e882310fce01d401d4079814201e41ef4319854a0c7408b412d823201f4074812d0db20adc13f8536860b58b425141eb97da2e6c2c3848482fb57fc44a8c3c82ab002418c8c84825b01f408c800700b20dd400483ef07d207ec096832d073504b607496f70bc614ac2fb81a50fbe1f84c7987670eca04b4252896d30f2089493f4079860a01e208cc11903d601f400481551a9e35ec5db938103f6334a0aac07d03f604640f5817d001205541de8d2702622e9a1dec07d001205541a996ff01ff17cc0de81410f0a0ef4c19938112ae24b49c7973f2756154caf0873318064bbc60685df01fe23a460a847528d50506611858f02823bea0aac3531c5a33fc5f686870b1e28a208cc07d03d605f408c81fb086a002448588fb23de4aa40aa94cd2682335a0aac90b11fe4c3c1a98bb102aa4efc34e4435886a05f2257ccf515fe2eaa21ac35327290c5618a8b7c82fb07ac004817d189e14a4642417d80fa04640f5800902fa310c6298b7d2682163c7ac95af12ae023439992e311e2312436c80e90a3210d44b0417d80fa07ac0fd8353063205f42c78419826230f40e183b902824f9a18cc009185a199464441eba8ba046603e8009023207ac0fd80a1129107ae18c811900fa07ac0fd8009014208f67158e791a4a4e0461041eb8632002408c807d03f602841bd835303d6066411e8d27077613747ac934107d6254c25790cc847b5bfc20141eb837a17844d489ad174e308cb7f819b2ad260cc1de873b0e6a24fc4a8895312ae608c44c889110a610641a781eb0d4208f4904890486f733fca028e2c865b0284075431980120464050807d063235e40fd87fc863301f40fd8009023202841a983191c56139c6924319801201f408c80a106f60c641a995330136139c5d3858f271e24bc94b96011a2e0cb4c0f8d110d12347218cc35319fe2fb40cd858f26fa4fc404d8e15065a1644b318e1d1c4613cc3648687271e246c4978935126e4a5c48e92590e2e4ecc28e90d2823304640fd807c82330c6400480dd0232147c5c88cbd19823d7c61d451f8a3e14a665f8131171d147e28f8871026230f228fc35302fb15f45c941198012037418c851f172232f461d858f299a0ee4427981711ce22440be81188a3f147c61c83cb0772070c5c7858f0efe4e3c49691ef111a225c0f5879901f208ecb9b82cc8a3f01f41a985d30a3e174c03e835310e21a1c54084fb0a0a14e228fc68705322a0429684fb09010c660048c87190a1dac6214315a702309a0f9d3c50eaa026a08bc89d190d01f608b805906ea01f40f98353062a4e0c18c41b182e617945ad858f2af220d40cc81b126d2385439985912ca64b9470e840119a10c5608b805900fa07cc0048315190a0c94c41851b912a32fa192d5ff18710c5603e81170b1e07cc00385e500b200241a98315064a13f6aff85e5112a1b3428d988309fa328a28dc6cd186213f68c2859109f90c9619a95ff1642620c5854315962660149df88ff0d6e31f20aacd3b3072331a08bc07d03e6045c0048353062a0dec19281551a9e51f46ae847d19a6620c6bd934112a64c3c541943d0f5511f69c083b91af658443f3878924ce026a0aac19900ee00542ea858902aa548c2ff816911f648548f78d47299a332a1c7c78924cd0c965978b3b00ee3da4591431580fa07cc08b8009161a310c6278589230a1b9447d8c272552620c9a08c5280fb07cc08b8009062a0c941ba8af3176e2ec403e85870dca2e52192c009022e07cc18a81ad063363c4075431595de2df41a9800700b22e3c5c185870a221b945bd988317260eecad587852baa36dc39985d1170e4bbc36141f3822e002405181f301420c541ba8b3b1a9e35e459b947d03ba026c6ae832d1ac90c5605080a306a60c94003805903ab06640b985330b1e0e3c3e0883524f622240ea80cf07be0b846e88319062a39b43998eaf25de20e473043df88fa38aa1c7cb7716b617849b24325814235046a783051af107ce004811701460d4c0f98375161a26f46288c4f0b1e27f42e98511033254b447d88fd2b822a048c0947d0136233439d87350cf6023433e8075065a) (q (ReplayFast.packedGroup 6 0x1c00d810d2f3a2b0411195b7039a269c914403f8026006c00387e9078e0694005979d007e01ccadb829b0df616dc0e68d15044e20ac30d859123c61a4412082a101f9062e0038bdf043a2e62039c39501360054a968b80807f001c00d81a5078e0434039803e821b085407282232b6901ce00d83c7034a002cbce80071582088cadb829b0df616dc0e6922906421544415824125de47b4146403f8136062c00a872100e5004e00d87e9078e0c640098cf117ba380463a8d4106c6163c9c7807f126e093c08640138036001c3f483c7034a00fc18d8327021a1bec6328013061e48c41238258864f001c6a1821d19890c6e63b876b188100fe01f868709290c6600d8007078e5e740d295b70536073468a84cd06320c6c0864319813600fc3a283630d0e44a2187c21501ca2b92185c36711aa17245b342f7b0ae4cbc17b42eb8bca1ef20f9c9f7002a2baa0d8c5c10b76577c3c6419198f201dc701417f8f1a58fa0aac09b0316064209bd32f2261006e1cd8007077a04dc0fe815502fe006c1fc850680370d940cc800700360eec9a08785112a254c0ee88e7261e22446a093670e61006e1b281990036001c6428d4f0362372c0f981d384420d940cc97031ee605a416f96471066202c4468939069a0c64a3241b1990a0d940d881d282ff01dc1b281992dea461447d88ff111a4aa4473930f268246445418c4307061cc4634823b06160d320aac01b000e07f409b83bd06ca06641cd82eb02aa32fcb7a80eb1af605fc0f9c73303e505fe1108e2d037a2bacb81913102d2186c31196471a4220d4a5f8e6e82ab0d942c7807719121594629918505ca31e428784fd013504de1de83650b1e0e6c1759535000e05541878137064e2d6c1a4817e826f01dc09b8b130b360eec19a81dd16210c3e1878b7882ab2cac593815507761e140ee8b24877b0e6c17595350036001c1de81fd07920fc41e283cd171e26bc4d58bed26824f3c4a8895317ba49ec47383df06c62edc11083e90e661d544c1824305125784a6543e984422fb40de89af2e0644c40b4861b0c464dbc6908c0c87bf4d044a98891077642cc16c8bb706921564af0834b0eaa35ca1a4c2212682254c4488785077656ac9ec87330cf60d221e6c58700ee60144a68b82878b308c03b8b92877b2bc4582807715dd0e6e00d963b09210c9e0758b1c863b163c30943198cf61cda187cb2b00ee2c82176c66724450baea2e801a858f5ee456041d584da3f0a0d6c3b9299a26fc427411787720bb4a664081a3222e6200dc1d5010206b408b8007003628f416381fd0756028471583cd05d6308200dc11703aa0c740508c211c5602040d68221000e1fa40fe830f16ee51f473083651c5606f4b298e6d0a12033c00d8169238e2a0a00dd1bd003600340e380ef020256147f8430f837a409404d41d5822e32f458f81ad0102001c5c8858f0d9a0b9465091832316168465541ad822e07540d6839b058f0c3c0fe41df800e516a0eac7e9035b06b41de811701020924003831903be32f4610835903a9077e0508327163e0b1c0ef82e10a22612c0cc88fb11fe2234473930f2d6d06b608b8c77035a38021dec11701360e540458cbd058e4daa1cdc39b0142085e10b8c86873703ac65e439598ee0054700435395ae4b8456043038606100a0ddc3bf185504ae04a96da822f06ec0408007022e0d4c110812b073605a49ac89c501361ccc898861b0c460ef40c28394877b157c56683bc87371dfc0de822106620cec16f8733287e396449f80c9112e295cb7d413b9ba21b8c2da412b8376045c1a980a10bc22d6c5f6947d03320d9470a937d0276026c39997e90b2246449b48e1d125e033c284812a866f028411080070fd228f41d5837b066e21344a893410c850cb6446952885db211442741bb822e0bb40dd832c86d75ddc67a41bb83760bb608b81ad06320f7c176836b05da0f7c1fa95f30e7e0d6404d8513153630343428acd18050dae5ee8e8d08f60664a3e85131bca5fa46f642ed85da2c1218cc1a5155e07f203fc09b00fe57c45ee847b278504de5898b210d562bba08bc08106a6001c08b8221026e2c745c7836528fa066464f813b0e6651a49b4807502d2480414383310cf608ec16f8f52827702041108007067605a46d1809b030a0e6a09bc00701020d4c0fe811706d6001c040831907061dfc480891d120e209447f88e711fa4a5c2e98221079214442c38137237a05a46cd809b030a04ec39991310736186c31183bd8d2236aa09dd2810eda1e84388813a87370204110800722624bbc1cad6df0ed104de11091a3026e0e4439994750ed90e4619d815f06650e0e47f88e71706161c69f436b95de163c4fe82e591fe560c3c8411781020d4c124836b13d227b46428c75171e1dfc1ac82e10e7e163c0cc952126ca24b449789370b2a16742cb888d112e0b944449297022e22fa1b5c36b064e10ac2c781992bf654b43668365013631b4bf48a9918dd0dae58995fb16210d4e18b831d853607f4c5f87e885435e74112822305410c3e00383c507e107763e3884512a5020604081dd18a206b46bc41dd863a0c3c0ee80070fd236ba0eec1fd0332020403b8b3b06ca51f450b8d5d01365fa46b281dd13ce353a187c31d0102313c58685112fe223fc98788e711fa233447d85d30b1206644de952d06ca) (ReplayFast.packedGroup 6 0x2408985e501fa032c3c78b710006006c00380790eaa4dc406d8b391b321b540c2818309220f0cb0e8013039e0bbc19197a92b6a3bbc0a6814b1539044e004809b0b9e03f40658b710006001c03c831707860a6cb0e974d01f636a4bef87af0452200c3c94079837601e207ec00901962dc40018007172631e461e80fd01361d5459c8cad2f7e5be207ec0072316173c5c985872fbe0b9411440038226000c3e180fd022e01dc17f84a315fe143208bc00302261f0c07e807727aa60e40f5410d8f1e0bfc00d8007159e12441e1810c800703f400a80090266006c089807700ba045c57f800307421e6a02ec00707e20eac01085e505fe17dc3c48e212d7229fc17b86d506065f2c4b6987902fe01745b286f90d6504ce089800901fa01dc17f87e7022e57fc257411780ee2fc4c1c8d028227001cab980090f1e03f400a82ff0036001c1f68acf0922043614d81cd319a1e3c2f282ff235e0b1c0e0821508fe56d201fcb71007d03f600d81fb01fa04340048da902fa3d7c616410d81fa04346d4836d277e3d7c618410d81fa1f0c17f80090036001c086809d15565a5404d8f5d0b221a3c6d4836d02261ccc84b878a822717943c787bb07da089a086c0090f1e161c07e87c305fe001c11483590d0e1dcc496893725524b8c086809b0bca1644bb08d2d0c060eac2cd84ed07e2089c3e287af0dce1c1485c410d81fa0d643e18417045103f600d81fb00125174004801b172603f4ac6819906ae026cbf485e50b2232b4c71968881fb30f4651819b0b0e0d6414c933b0b2e17444968cad1a625da465a40dd87760ee461e40cb83f6006a004c01b03f60022055c5892c9502862828c7e80a3472c93d844d2f7a296201fc03f1705004e0898c1a8013001c00987e907e20eac00480512ae6028411e80a1000e0cdc1bd8949015602ce0a08d2680e7278c693405180a2004c00480070fd232fc65e83f10ef22e3c1d581dc80a3004c00487e9062e001c0398260806f145c9e940138012004c01b80510166037411080070196349409d8cfe81970d942c7800701fa001c1b28221003604ec9be8a97152a026c0658075013a05ac8e240cb86ca088400d800724020a1c33d823b00fa3d4c39982df01965b4206ec03700a202cc4a483730b1e004c0cc93f101ba349467f8d11142e4e3c04d892f159a4a5c4c040dd806e0144059800912920dcc2c780130036001c06e80fd9c560ee468481ac81bb06649f883730b1e178450b809b09ce38549c785912ca6598c49789371c3a388c92c86c909e62a0c09980f6816700dc5d38051006e00240098007016608845f6860f184102ce028803712920d8c2738bec80a300dc00480130036001c1e3979d04621e5472b805101ba349450883650332285c04d80b3044220ac90082870cf608ec07e40b3878e334c34391c500ea02cc11d8dff1ea5037600d83c72f3a04e41e387951cae001c00d979d0746037207ed4651ea624dc16f92590f9e604a06ec1970b1e0f1c3ca8e5700365e7406e8d7906ca4e3c496961d18020cb4bd440dd8372001c00d83c72f3a077c2f0961d0df6364417787d313be32bc116893b25120324b51833b02d2210c0eb40b3800e0c7412c893704ba49643e74051878e00243ca8e570036001cbce89af0746006c4d78c21078e1e5472b979d2c3a1bec6008d912f520bbc75a86e70dfe1bdc4ef8caf182a08b449d8c0d2cca4a240a6840f180500de0048013000e17544858051016600dc2c393f705ca27ea01bc00713c602cc00d80a1121623fc1e387951cae0054295979d03be00dc06e85910df630046c897a90fa6623a06ec8e7100e5192059c0a1078e1e5472b801b000e5e740ef80150b0e00dc0dc80b901f20a6cb0e86fb2ede04e46c897a910ea0bbc12387d30dfe277c0378caf2e02394c116893b0eae0f8c94440518012004c003801b0142242c47f88e7078e1e5472b82312f3a175400a858700a225ec9fb8305044220ac90082870cf61db4399807c80a302841e387951cae08c400a801b000e01944d98311044220ac6e482870df65dbc028401380262e3c61c8009000e02cc08b8c84816727ac4f7801b000e0f1c3ca8e57053658746008875059a0b7c627823b0951004e004801318762e44003807f01660ee464340b393e627c400d8007078e1e5472b829b2c3a300443a82cd05be314411d849280ff161c422884f11fe5d74a1640138012001c009807280fb08842908391053a21d2039c9fd0ba601cc9fb80dc80e723ec8f7858705ca0e0c01fd4cd16f5004e4fe8901123a23fc473879500120f1c72b979d0036001c14d961d0df604e4600887505de3644bd48caf13be1b9c37b8eb5045a24ec944814d0d7a103c009808d28ca2e1a004c00700120fc41d58073007e01e41d580eb03164ed41b58cf280f330ac63a8a6f18f101ce004803f00e603ac003831e80e7001c1f883ab00e6330461d8cbd11da2e42039c00707e20eac39f80b3187a2a2c61c403f800e002470f40138a166002004c7e90012006c31881388013004c004803f1b9633c41dc847b080500fe0508c77185631a44388b808013004c00482a500f201f2004c0a10011004e3f481a5078e004c14d98cc80271fa41e381a5002600fc0398bdd1c0231d403f95b72c3a16dc0e69667044e1f942c886e70dfe37944688df480e7))) (q (ReplayFast.packedGroup 6 0xfda00ec03100b2017400e803f0a7636249c38bca80bb00740138bc128ba0074018803f01d5016600e803f00623624045805d00b2338a018c03f003a009c5e08077002a17540188cd906b2035c2f2806519ce4f3c66d878f0a9a1ccc3dd87bf053233742c8854925de10c497886270d5e5a1c68a83eb15ad0196013945d178100c600e8027178200fcadc803128ba3634c1c8bce8063007401f85d50b0e536c47f88e70a765e4451f8a3b0336618447d91ef299a4c3c47e927b111a06e40ec81db006202a40ce8bbc807f00740138bc1007e2f2c1b2806500e6338ca2e820b1b7901ce00e802700b2046a032c03f17960d9400e853b26fa01740328059803a009c5e081fb00b1019601f8bcb06ca007429d937d00ba163c0138bc119c606e4a028dbd0796019420d837503fa01cc8c894652e6a1ccc33d8da725de155cb8285410c32090488a82390772364a039c375079606645278a53125a24dc8f79259299a078c9d98d9301f205a43ca81ab023e104c3ab89de80cb0d9429d937d00ba50146de81990b1e4fc4a06938f0d0e369c5a3892f126a24dcb2985912cc64a5c48e92591b5a15046d993b309e603dc38b871d0e66434a01fc01d00ee242c47e88ff11ce00fc29d8065172e0d948c8952328ca1ccc0b480271782005403b990d2ab2164466f86c9082100fe48588ff11ce009c5e0801500ee179401f8b9728ca638c2c8990c807f009c5e08015007e1d5448588ff11ce161c8eb8bcf06ca519433d96b124f101960138bc100ca14ea00ec07d003a2f047478073003a2f0403e83ad18ae2dfc1d5810f06ba318c2c48199076a319c0e587952abe01fc30188ff261e06cc03a81af11ce23f446688fb036a22340808c5f28f615d42b486e711a2362cb918c5b0cf6082493a84711036100428c8c5d0ba2589409191be803b01cca928b7f00fa0eac0f08611003a14ec2c7836518c602042e9889d2eb22cb462a82e5083502060f0807d0c222dfc1b283ab003a14ec63185d3113a2cb4af6407d80fa01cc0fd8c6316fe30a42c481993032605c49b88931506209c9c7946523221e6403a841b0cf60d1411d969280fb318c03e8bc12e9630a403fc07309f614142858c5f18ba4cd462d407d96fe1624301890711564b3c5e040798b3a166c1c6407383fa384c08d805980f2318c03e8b0f04060bfc2c3807316fe31748c18a7908360164172407d80f2318c2c38b0f18aa01f462e891911fe239c9878b7f1506227436694f302d214ecbdd8c5a80fb01e45878c6300e72dfc366807280f301e403b802717822f2c5a383652ca636b407980cf0da501ee1518c0880f301dc6d38bcb28fa2d1a039d65318b5017604d8bc1004e318200dce3d004e32a2009c0271949003e5318027138d002ec2c90eb22ea1c548b8400980121c3c38490e6801301ec86f40078b1216145c340038016017403980090006006c003945d0196003c12497cf044201fc56495e1013601e400983652f920d2467f40138be214947078ba703d630340dc983303361e149a088dd12a2254c4ab8acb11323e7444888c110a60b7c23c81e706a20bb41c9400f8026003c1b2807d1a9e11f4669407d8b1e04c49c7974919fd004e7078e2d016635ea007ce0f174e07ac5db836301fd002e02e800f001217943aa8b39000e36640c1818501b61e3c9b8965b00360fb4005961d00260bbc19197a92b6a086c1a3807c801f0174003800f0012006c248831707860a6cb0e974d039e073417780fb0f5e200c009879304365ea203ccc231a4e065c41d83651af64d8439981d280bb01e40398003010203ac00485e50006620c3f3878900ba1eec6e58bdd2e5e33c2040c0730012000c00380eb01361f9c0458bdd08f6055203cc073000600245b880cb00f2020c040810d19e10206039800300122dc417140798116380c5ee847b2f9233c2039c00300f232140398007171e163c1b28117197e04c41a48c4e80f300240018b8f16e2032c61c8cbf00e6001c534407380e6000c63a8c85171e146c004800331060c92039c003001231d45c78b71197e032c61c8073021a026a039c74502f2166c951403f8fce0e3a001c0070036002407e8003007e01e400a80730102175403b89c92b9a23fc42281ea8103175403b80150036001c03f89c911f64aa404097df07760462040c077268207aa039c077121623ec8f780730baa01fca6687b680ff1d5406d82211a6e3ce489883910c5a5e3443a4079807e000c07e801b000e07ec03c807f077e23b46d4407f80f2161c6168b7b06ca10641a4831480f32e4c61e8c8901ba01fa01fc0030012001c3c487e724ce005404d801d0756620c8c588fb11fe47bc422803e8007161c07e8003001204cc2f2808100f201dc2ea83b71216475c08988fe80f3000c03c8081801204cc2f280fd0006620c00e87e70f120eac3dd87330276242c47d88ff23de239cbeb8080827731a461596fd170104ce08b8015000601e600d8c7903f601e208bd45d001103f600480fd002a17943c78b710036001c08b875526e2036c59c8d990daa1b3c0c2818309220f0c14d858d2c3a004c0e782cd05de0c8c1698eef2b6a1c0454e814d1a3d045e00480fd002a17943c7801b159e12441e1829b039a63348d781c12b6a0c8423f823280e717545d5807308a1044eb778be1277e638c2c88de881fb) (q (ReplayFast.packedGroup 6 0x4ec1068e43021e0384706803b008202bc07380ab17f5039e01d80bf029e024c02e914c8157043c8108f47037a009c05587790be217841d587cb12a20f044648e3509a208a2057c10f0342067c08680e7039260241dd80ae81c30644087800700ee009c0fd8e430276393c3bc820d03960f3c070947b0ec2046c5fd85690e02013c02083c10cd261f471a419183f60894003802700ee393c8ad80ab8dce1bc44638e42800f04ec11281fb000e1b9c463877d0436174c0558519044617ec47d92a9040e1bc410e8c890efe0644866421d821e0f3c03f82d2840f4a9c65a40ab844a001c37388c7043602ac10e914c815704ec11280070dce231c10d81fb0efa123c21d80ab09f64532055c22b1969001e0fd8007192602ac28584fb19164c9464740ab827607ec0038c93192e51fc4ab92e301562e12003c13b040e1de400383b50f96256445583b5027660ac1ad8c750306313a003c13b040e123c003850b09f608ae240822796ea6052003c2250276081c11485d30ef2001c42a4207844a32fc1038cb509f6089c65182298a324532113c225197e04ec1038cb509f6174c21485fb11f624040da891d09ae169c9f08191997e174c2fd88fd252e0b5c629818326ba0642103ccbf0a2a120c97a8361194504ee09d81fb03e632f41038c94827704ec0a580e900c904ee08785e703f60894106814b01d206143dc81d9273e19642e2842131f2013c418810d02361d5429e813b05821a6c1bc90bc844b07ec3f7422399461bc464d4221843a32c427c8c9e843b142c27d8c9a843732fc3788cb0842b001c301420b8582046a103c61f198107f633c808e83e7009c03b8e4c8273254c448807a803b04e400e41ebac3a0072098c13100390336066801c808b011400e4127824e00720b7c16f003904be097801c8233046400e41e78b06007208bc1170039078eb7d801c83bf2abc00e41db84960072089c11300390766b10801c83af4f2400e41d3ad6a00720e7d2890039070eada801c83835dbc00e41bbaf06007207ec0fd003906e62d7801c816702cc00e41b18da200720d7c6cf003906b6157801c8357088c00e41a3845600720cec2a90039066e156801c832f0aac00e418b853e00720c2c29d0039060e110801c83030adc00e417f8dae00720bec6d5003905e6112801c82ef08b400e416b8562007206fc0df00390396072801c82ab258400e414b8db20072099c133003903a6074801c828362ac00e407b876a0d2a008c01100f504ee00881b0827300441754133802205fa098c0113131049e0088126825f004410340b1802202c208fc011054d046e008823482330044491411780223642089c011195d039e00880e6821b0044a2540ff802236d207ec0112ce102f600880bc81f7004491440f7802257f2079c0110f1903ae008937681bb00449bc40d7802234ba067c01125f9032e00891d0817f004423940b98022474a059c0112331023e0088632804b0044012408ba2aa1c2c8a7407f8536007203ecd07004e30ca02ece311c6a13e4721402396de008c27d84ff16d9008e5b78b6b0a223992007c003001e01cc531899906da274c03b962d1405003e007802713e20174011802700fd0176007802300e65e741d580270422084c4f8805d13ea0ea43ca89b900fa1a8a02ed79d07560844106805c80f3009c4e6405da982174cc1186bd006d003e007805d004e01cc4fa95b91371003e01382110426003c03c89cc81073b1cc02405d8106003e039800300ba003a041c073004e084410989cd07525d2c4dc4081aeca007203fc89b139901f61088213036e070c1d389cc80f3072c74e4073800605da02fd6f7003900de159801c8047000c007401f80ea307a00bc011042202fa00ac19906ca0e22008c003032a00440138a0500ee1a5a008c9d7002200547ae807313b6603434b4015802a000c31486250c3a1b6c00c80170d22007c5528ab9154e1a1436487f122e5007e013861d0032005c00a86290db6000c4f989dd0d921fc400f4017802200dc00b401f8c4a1874348818122e500660018202802b004400185e3002e0fec1ff8015098a14541014015802a000c34b80730b1e005c1fe84b909c6052c37380f9003227ccbac88fb255251fc37f89f68033009c03b80b91409005600180110bc6005c1fd888b0405004600a800300222ae4558873d00322a9c316861d0eb218a436d87f12619004600180150fe2187400c86290db6007c3168759002e0ffc00890ed22f60b6c38886c922ee25d4a35911c8023009c008401f804e00544f94019891e01e4008805f0006005401381a30e7a2ae2008c0150022008c00f801913e61cf40474079800600543f880150c5a18743ac915c80bf000c34b401580fa009c03c805f1e6a01f403c805f013607cc00a8a11290e20cca1e89ae80fb01e402f89f7137656e44f7407980f2000e001801c80f31a5c02f80110046007c00c807713ee023c03b858713ae45f48c5405f80be18b4318861d13be0044011863110521ba202fc07913de008c00c8011003e023ca2e89d70c6226ec8c58907115604e402f980e80f351740138ab10b0218c434b8077140a066c6d080f9025d01ce4ce802712f1019615a801c80bf275c16d8962807f0eb4170803f07c101762c38059875a6294170803f914622a444b92e300f217fa018c05f0cce) (ReplayFast.packedGroup 6 0xc1ea89c30fc9085e001827906f90106001823f042e1b8402083e11146229445492a9252e4b8c12f8ca90b7a32fa12fd81528922e4a12ed04f06264572125c2fb310108d60c291c8834f000c646807700350686001805c830f000c11e82f5257d055e001810f079e51ec328911903420de407e81e682ab000c3f841538ce21c0209ecfbf22a2111c8a041279c6a01dc6454123804e01dc721410782d612e401b40a38f1205543a68753024e028a045c307208902161b783731709016e3878000805308f405780771bb10006001820300024554863802903021c340a691468053431c00091550052426c02d824904aa095c7de914f0e1a5c1c8a3405b827a407c02d90c700024554767886710461c348a3814d027a407c090825c805300040bb808a8003000484d802902ee453c863800121360af412580648053000411a909a800300040a68ffb029e3ef401490c704aa04f480f80a900ca060412f805b0242041c576808508760e74140818302ae443c0d3904904c20b7443b85ad02a6061a083c80f1026206443e84d30245000612f813d000205440c08283068500068a3825f027a407c863812102923ef412a80e9020e09c483a819d0c9e42a4c5e880d10ee000457682dd005641245358a5c84e3095402d802d01122034407920d10b2136212fc25f229d09861ed82c12269097e863813d203e087c433882300b60484125825d9ff602a4081824f83c2076a125c14d0e2a451a09ec147027e01948a390c7058604f20edc00303fd07662b681da81e303c40ec422da4265e9a0c4c27f03110896112917522e61c1c872417f806605fa003c1ff000e080a112d87b141e43a2105d0c314564322103c027067e5d2c64f420184321b8401380771c9e0eec05541fd84a242320fbc74b0ea2023a045c08b218d073e86781cf0e221c1c8b041cf839e457a0f4c5892625076e2b5852f03f907667da96051f2500fe2c4803e839f1c2c8b14083800631ec2c3835f0105070e161820a83832e1403b8bfa837f140463d418f86d20b220c6c029010905de13b989082af0394116401183960f3c72b8011074904f638691548187030c8f0413b840e43a4875870521c504c66ac8027189d04ae0ec814b08410466002986a82270834108803681eb0ce4c4582fc81cf2fdc2798bf4805f0f44bce87951cae1bec0e0807f03d60e9417785c7023203d44ef81770256044c0ed81c3039e03240a4814d0dee103cc5d807f0dfe000c1c0929f0ace1f4cbc980e721c6107c8b590291f7242bc223802f027504ae3ca81df022f000c10040f587a21e540ef80032f3a045c10040ad86fa02b4889409b81ae1f72029c2251ab1012e35a86a9006d00e629580390cb614bc02580530eb200e429594d30cb614bc0a5875f030606fa029c04b00a600e429594d3041a16fc2988561013603d4001814b0a4604c409580ad1e3903d602580390a56196c29787588137012c04d832f007214aca6984b50279026e29580390cb65ff2029c52b0a5e4c9a025ceff0a5600e40258053009e39ec194813d084a116c0ab866900720a0432d869280a700e4025852b29a617040aa80f508ba09fc905818d01363c247aa80530e263a942128f60813714ac01c827f08ba482c0c6809b031e1c4438a8f56831f3c143878f0c81eb00e4001852b29a615ac2b0847109661fc47b68f750e223c4a04dc4250279012e78e8003015a000c0c1869a807300e40258ad280733bfc21d820d031e03d4779809b15b206b40fb84651d923cbc7588f3d1e6600e431f81e9092e54c443741f7835a0cf204dc1f7013503d604d80f50279063e04d818f0ac215ac23780531d42060c0d681bfacbe093a0c7ceff031e06fc125814d041a14c42b5856104be11aa125c52b1606026c29580030306097207ac24b01e9097e04980fc84bb0b6416d8d56831f04f404dc0030ad6158404d985d08d2053c101409b800615842b5846f0c9e14bc295875f031e097429581bf070a026a12ec5610ad611bc1408376849f3cf41cc8efe8497000c12585190405092e2df85b1098606b4262409b81362fe40138b8c848f09c47c8402389da008c8d9830a813f018c04f423d815e31aa00ac199004e0f9440488a3114e22a444688e7261e4b8c1a587732eb218dc00a4239876a0f9445188a925524b8caf192a4846b0af401b40c5818a552401b423386ba30fa057c027015e30acba58c74815f009c63a8b81015e1e0463c40af87b2009c5c08c750b1208cc3018907115601040d281df267a02ba119c5050a22142c27d8c6f162231b499a8c708463327c65b94471979084e1c883528023084400840f7846605aa007c00f01ed036e06d800e825f084c394808e80c305f4097401780c2005a116c1ab030108ae1bc828e8453052c263422580ee3112111c34b05be05ba110c0270afe313a10ec0272441081e103870d0e2645e2103d16f0e0e45c20fdd0b70e0642ea052c43b0149072683f84471f3506a606787e48323097c7d6417f9d323f52078c26501e209a482f413b84de232a078c26f04c9004e28284fb002603c202ec05d004e0882078c50509f638e2073c17f02fa103c0d440e1804e2e4a057cc69004e3702055ce0d004e3212020c35f05962e12003c2250322001c28a848325ea00ec8a688ef01e1001e0c88007004e07ec11280771c9e)))) (q (q (ReplayFast.packedGroup 6 0x30c0b54011822e1eb422f809f00220bf204fc2c70b2208bc3aa80db242a14ac3968063013e03ac06181e2822f1d54b2d813681ef639c021817d1bf23954071890f01ee1ebc158810b85c6444a07bc2b100321644171852b013a024c07b80530d0e3c94b87812681ef105497840e381c60062073c4152f71038e08b8197035a47e4a6980430cb637e4a64820d121e0274049844f01ee5ee407180eb00a6042c3439145221a0dcc1b780e6822f47e4a69865b041a010c08b8019013a024c11b845f01f9045e8fc94d30086196c6fc820d00ca006404e8093089e08dcbdc818501d500460088116829f11b402e814f03da0c6c7d541ed888211247d4414f88da053c02e412183da04820a7d0dd1f5a110c86c412183de07c405f411d8ade170a03dc2cd04bd00fe0a78018803f007c01381f303b5007e13f807b190e0eb45c8819906ba32f40ed8019007e1624087823d023a0bdc26f87c7267e254c4ab85d1261e4b8c65581b30c0603a400f411d821e04842c4819906ba04741ea80ed08760bac27d82fb0c060b5c47d88ff00a622349878183036605543cc902304e241ea12dccc302dd01ee5c8819904fe0d7412782e5079e01fc0ef81eb317e1ddc16f82f700f622446bb4257a27241c418490f48047062c01140d584ae096c06a90c484bb0b8c3da4247859a097c00541919fb23f1410f8fd28163097483c404b85a20b3c08782068047008c0b58149007600dc310862b0c4e02cc0aa4023806e06c401b816b0c56189c31080b102aa00dc356804b032213d4011914c832305ac01b803b036210fa078c0f1048e09940c88f98864b19b433484e88643009c5bd4289830203a425b8036824f0a240934307860e000218fd02d20064294749974101b10c76182828c8637435c22390dc8633035c166431788de017218ac013003613cc189c2ab004e32c2188c07703b50c3e12f803a829b053400c430d84be0c2e3c487be860f0c1c864871122a109ae7d3830b2189038e19580e283ab09ac0ea42518cc609443a1426d861a1c4c136430da1861c1c8a4426d8e0a432206ac0d52131096e136825b2111095e88690b104ae424a185c44721810c1e38387032189093685090012052448c8b390830152191c126817e818b00dc06287ad0b950c1610a818305610c0e0c096eb02d5025604a805c85f730fc9a1421d88660172092c125040a191c42c817f10f20872153c5a90b324a1a042cb89004e0a9a001c003010908060018200815b000c05640078006001a014c003005106fe00181be831f000c0c740e78006039a11ec00304790bde001862e8457000c11540ab800602aa03ec00300f90bd6001863c8027000c009401b8006006a0b7c00302dd0bbe001869485db000c3be42eb8006133a172c00309810866001821885c7000c34d429580060a52170c0030ca10b660018a12859b000c4a042cb800621b2164c003158d0b1e00196568583000c2b142b78006274a15ac00315650ace00189988563000c1bc42af8006323a156c00317ed0aae0018e428553000c72342a780062fd2152c00317f50a8e0018bfe8543000c63d429f8006381a14ec00317c50a6e0018a848533000c64942878006323213fc003192909d60018c9684e7000c4ea426180062742119c00306fd089e0018c2e8447000c67b422180062e7210ac00306f9081e00183d68407000c70841ff91ee0a2c0294113822612fc02f40398a5600e441841e18006325c03b8e4e838311b402e41a3800632040138e08824f1bbc029403f804e00fc5c8412380060d7c1b281c0823b01742c5811d024662a46c541238d0a017208ec11d0282049a08ec1a30246009c08e8cbc8347048c02e835f277d049e0918027024e03b464041278006048c0138b8306e2017405584f7042a23fc34293e88247000c09381a30dfe000c02e81a30dce070446881228347072c3ca823e8247000c0918c8e8343000c0e04195800609d2093cc7b00ee02aa08ec11d024d04c60d18180824f000c055800300ba01dc2c285d3023a31ec2fd868509aa23fa08ec0030f3a2d22076c11d01d90406032816b0caa1b6a046c2332685017600182030006049c1038127011a009c651810100ba0884057858706d20f540878b8701da0684ac68603193a23fc01f85e531c6307463e410183c2049c0138131194101760018127011a009c65182210b0e2e1c1b8805d0c0623ec47f888d11ce4c3c0cc972315061ccc0b4802f18fa0eb411140f587aa27e43f282d504e603d2076c3f302021bfc076405d800602340938027194613b4c43805c82af13ec1d892ab2685023604681278006049c0ff408d811a000c0138221170e0c341b883b50f0d023600182270f86009c11089d918fa2e1c0ca87ef06e20cfc1da8a8902ae0232113c027170e0884b2e984d12a6239cb3d87152cf104e6953835d033204e2110c0031c6a009c64f417b800605ea098c003004e327c19f8587170e0dc4c0a88fb11fe2234473930f0262328cc518199113a362c4138c7d015e19ec03a81cb0c960f4c3ca82df23ca0d344d280528263009c64f8227170d014e0018053004e088462981310f022df2110c22100a6009c1308c430f2a077a130c00307aa014c0138b7d06e20df469142218442014e0018053032a332212fc0030fdd07ce00181f31929049e0018126847f) (q (ReplayFast.packedGroup 6 0x38c0088e9b03a9012e0258027049e0bd40a0801503c21e142a58201042a0772028c0270e661d549e182a88097009c12782f5028200542a581e103060144100934112a622447ac804b0f310146013824f05ea050400a854b0306008c0f087850be2043c0de82b5013a024404b8149007e04840f18181052206140d6814b0402069c1e0934105562544274889900a215cc21c8393055207dc16f8060814f012407f40a1896604a204fc037097e05aa03bc0630149005600a8076811b120c08b4077854202ac03b824f0179020e074822880eb087408484e880df03a40c5406d8cae058200ac0ab002a0302015c21d09d100560098589004e005400f981500da23ec47e88ff00ea4aa446688e7261e4a9c04f802b01860284364806f0192075402c81a31d36064ca9684011906038c255406f8d92174c2539865054e068c07680bc80b303b40ed402b803e605447f88e700da01d407481d52e6a006200ac01306ba0054015814b03025d2c05e810f060a4efc00c80cd04521ed409391008057004c2c480c311e2241cb938083002a06641ae80130186174401380a1230201d40ea858911e223fc47388fb111a07a4015816900de0eac1d98201017a1e24076810f05c23a6c9c7812d2cf2014c399867b0412206c4378059006206ac0b5822b237a0a2c15e80f480b3029c0c280d3052605ac1828fe0806304340188024802b004c037858906ba066401380e501d2037c06180a111e217448c088ff00ea239c00a83ab076602f4087810d017e4e3c9df805300630384a6c40158b1203a4061991111e1004e2c4835d03320eb402c8015015e004c47885d10a0a02348c082d700ea014c0c181d080270eb42c48059015e250c07485ed06ba066403e81b305ae014c0c1801305924d0499f815712a6255c2cb889125c622fc1a7895d0061004e0768013029207449a141b38b120d7411c808d059203b418a40158b120eb41ae8199002a0f740d982d7261e23fc9a1895d09da014c04e81d4802b070c2c48059004e08f403a824f075a00520eac0cd021e076a00ac58906ba005416b8053030606040a581d111e24d0c03e84ed021e03320e8c8fb11fe2234473879913c259e20e1d8a3003d020e013851105b602341d68082822f08742724019822e0062084c1090031027604e80188127024c00c40e981d200620dbc5150031051e0a38018828b051400c4097812e0062087c10f0031024604880188223044400c40df81be0062072c0e5003105260a480188287050c00c41ad8422070a0c9c5d12841062e0a5852282ef10ec20e41618876108a0a8c43b0d310176238805c827f116c02e413788ba0172093c40b00b9045e28c805c8213145c02e40fd88ae017204ec09d00b903de233805c81df118c02e40e788c20172049c09300b9038e2c8805c81c310dc02e40db86420882061c29f004e31fa060c29d004e2e0a05ec341044502ee1568027171502de07082a2813f198410140798566009c4bb406f80f20a6a036d8150b1206641ae883c80d310e437e404b8cf608ec0ff401d8bce052c185400f860a534c8fc8591009e196c6fc8039041a01bc33d84550096113c3a587550d1a09dc059808f001e00741608069033a01b42bc809f0b8e1aec3e98782813f083402791f900de012c22782770d1a534c3a580b30cb6023c3aa801d00d206746fc867b00da00e416086b1059e534c8fc859108aa00e416092510af101b601c82c10cb6003c05d819d041a023c399804f03260434171806d319a0eaca1380b9036e171c3b786bb125a1b9c3eb91ef255207943e482ee80db00e416080bb009e0834086857729a647e42c8809f0d621224168813f00d9027e027820d021a05840e84069a9a6012c8fc806f089e196c106868d0e96023c059818b00c9012e037849f009e196c6fc91f929a6083400897b900d2482c3468277003a03cc16087bf035e06b40cb80b3019a027c06b872d0096610c5b2404b8b8e3a74270804b0031027e027920b23f2196ca69820d0d1a00741608df90b2200e407391d880d3534c027865b1bf25ee4037849f23f2164401c8011016e1efc0d680cd03060b1c10697d500d2027c07540b7817a060c8fc805300de127c0848177068653d418a90e32246094c850406fa9a6013c32d8df9041a0044037801d016e1eec2dd80c10306014c343912b03aa4392060d4d323f2164401c920b051a039c93040b78cb6534c106806f003a0044c13844e80df534c06087550f5e097400880c1089e0a34a698755041a196c0278df923f200e422980c300de0b8c06d406f8f5e19cc0fb82c10d6a1ac49198065016e0584037802481b71ebc06d40c38f5e1d5406187d305c6036eb7181fb0e0e1c4489340c3851a19d439240c1841a196c0278df90022030406187bf01e619d4146825900a5030e10681af01850306008804f29a647e432d8df92f720c3416080db0182097a06dc591041a48ec03083232c7103360a880188183534c8fc84532466013c32d8df92f7208342c8801101ce076c0c1832303ea014c03082cd0ce6096205ec78904bd02d605a813f01dd027e05e80c1013d030e06b825e813f1eec1608b6480230044071804305120332008d8e70022006404e821480233954c7380f7008605f46fc80e32bba1d5406d845f242a0b1c29581170f5a004404980fd01d6) (ReplayFast.packedGroup 6 0x94010852b008617e400680a10006027c0898127030a04340248285005600e2024c00d00dd009602185f9001a02840018023008a44040b09211042206148c681d901ce03f404a84bb095a052c0868025038e013a01bc007001a028401b80530092010c0b0809c8093000c0ff804901d25b02024c00d0006060402f816a806f001c006800300a600dc024809f057e03a40664049800600dc006804900be02f2024c16b05a2012405a405f83360afc0664037801a0284001803700be0044181405f800600dc0b5807f030a017c0c0800d0142008c0378285005601a4c3c82070a5617dc06b8063242603ac0d24069850a00ac2f180430a564bc410385f701ae018c0128047009b0cc403b404782c6577c097403781d20082015c53d0a7e02ba010c043001a0284094809c800f003405080030046031c02382b9006e027c00380110db5001e001800d018e011c00380a700a60b140068003018e0ae4011824304820034001816b01be0284107808f013e04a4015804502d600dc012848d00421fd42ba85730ae2013403482f300e101a60478207019e026c04585b702ca5b84bb580688117033c00a808f0a56059c2e58b6505e2173400f818b27120682026c15f02ba151c05c92fb040d0086107808f008a027c09480e3006e09ec02686db004207dc1608093015e0734c3c4047800e029c107800d0142000c011805304860904047852f0162030c062818500fe066c012918d04f6022c0ae80cb081212f402340cba4220c04075818a818b027c05a82d28187000c011820f0486023c2978241001a06040b5818500fe0aec0668279011661e44ff80c30602062a061c2c701ba08b2045c0af025e022c198818a808302740664007801a028400180530486090406182c505720f541e78037008a05ac04f86bd009204a401580df0092000c011820f011e14bc2fc8025091a071c00380c50a8a03ac2e580f30081031609480e318b24bc41788df90081001e2a3874f000d030e0068003018a030c063c0490086031a061c2410185031e0b582bb0199030e10781210185031608a818505a5030e107810f023502c6001872f0e4e095c0c5833304f642fc89b870b2265029e107800d0142000c01183ab014e014c12180b10402032c0ef40a7814e090c02940a78756083c00680a10006008c04780b100a6090410c807f073e032c17980a702d502c606b81a88143194c326918c812714ac0628a1480ef164c0c540698f5e5b9a026c5430a8a02ba022c037084a05aa006c003029a0604006801900ee0114329816b035e017c09f813704be035c0ff82bd057201ea022c00d026e00ea006c003029a01140b5807f029a0604049804d001a194c0bb805f028e01dc74d85e50162008409980690b8a499c05040b180b2097a057cac10676062a050c18b049602c2049c653014101b632b806d02521d5400e408d857a07fa03bc14d0302194c181407181f602e2037c06f04161c543869150800f071c0cf816723460f3cc2b4003800601c4003815480e3000c32d803b0312042a027c5790b960e5c3ec81aa808f16e407484c88073577c848400f913a0392003c01d001d000e003800f030600e40aa80530006444a01cc1830429001e0ed810f008e060c029800700061a2c01c8215221900e62b4856703060b1c0d840078cb6013c0238161000e060c02981b700721d9c0018f65018500e60ed80e90072121c11a4039809e00e40c182c7008e01dc32d8161036e076c029820d021a047c046812100e206c412c408d809e076c106810d28be001a023c183042a076c0038183021e0064093805301d2013c32d8039041a0334046910101ce024c07e812102a6121c0638047015e46320a9c20d023e046c3ea81530fb608920d8c0392805054e10681b10296035c0aa8153001506deb64970b25e506ce0c18150835b00d409641ab8e560e1a013c027063d069e0138ef08347009c1264187804e061a020c027008105fe013817e8007009c00141a1804e06fa0c7c0270461062e013823c82eb009c10d4173804e0bb20abc02705f10506013852c8263009cb40412d804e48d2095c027056d036601380d881ff009c15740f5804e2e3a072c02705310386013828681ab009c13a40d3804e27b2060c02704e502fe0138260812f009c4f44083804e089a037c20b228a1c2c8a44061812e005200ec027047a00740a580e900de020c0308065030202fc02780cd05864634456835904da42e205fc027047a0604503985d031e1ed200ec01d029603a40c0401d804e03040ce801d09da1ccc11e8019036e009c342858b0bce052c0c7876f125a24d449b81b523ba247497180bf0852112c2008421099604ac8fa85c704be1b9c11f81da81871a2c88640c1829603a4032401d8296007412f87b8817f0c4c9a180ba817b09b400040af857a0352056c0e5026102ae1e88014805f00bc00a40a3802a050400f4097879e07aa048c07f002901862d985c50f7d01460d081da805306ec00a4027804e00a418882a48097050400a40298622012c014805102f602743429153050a0a54889405180520552025c02902aa02b2014c027049e0bd40258141002a06f40cc836500524da4399801d034e177c2f54029804e093c17a804b06ca1e2407683d5056a05a40ba8173055200a42f280a300a24dc497885512dc2))) (q (ReplayFast.packedGroup 6 0x2a4340811d1036009c45987f700a2101c0b681c505ce0562010d3eb0aee1d940fc80b3273d00760ed800f0059006e6dd8006801f003c028400d80ba003418b400f800e076c07285050b1225ac47d92a9001e06d400d800701ca14142e887c3003a1b9c0b984eb0b8a2b54021401d809e1f1200dc00701f204440b880fe801f001c072858903b615d42e8933f0061001e034806b0036001c00f800f0026012a00cc3712745003e00d974b00c5001e0348007001e018c1d7801a800f01a400780630f3a001c1d9801900ca0134a43818b11460d6c02980370052060c0a4802300fa0a3a00cc79d000e00bc055818b06aa441a007c00f00d2018402182df00420092007c06900d6004c00d40098f3a002400781552225003e1af80e508b2006406880d5001e012200cd74b0066116400e85050f3a055400c8091007245340a6808480671774282860111fa4a5cb0080830bba141430088fd252e23ec954967f031600bc95382ee80131e74003c007001100b607680d4804b01ac09c8064801300240aa8a7c801300b40048024805b1a1c3428053013a05ea004c07d001201c4011400980fa1abc03b828102d5001e10a828502f5001601e863b000e098c002802d0e16066c0048ffd1fee00347fa820510ae483410f82bd1fbd00b6054817e800b011c01f8047001a001c01e82630e16066c0a38055000a00b4223860910ae483415e88f5201d00b602381471f0d00160cd80070e1600f41318047001a051c02a863b057a00b47bc8f85006605fc0028250805b18ec304802d10ba204c045808900ae3f1a02ac67b1f12409c8158fcd0232055a023c0550cf6011c03740558012050c80d403d8d5e00f403680070e16066c0cb800900aa42047eb907d057a416c02f805b2011017e0a1803c80ab00fc01ec0070e16065c01e8055001a02340e44055800e1c2c0cb800900a900f6003870b032e002401e8055808e420201ec0070336065c0068147007a0af45d680551f063e5c7bd8f8f00b700d41c5812c80ab19ec51180551f8a4014293900680ab2bb4406880f241a20640968190807b1c2c83f8f9b20163f6c01a826f15da5cac0964007832e41840cd800700123f9c01e803f1ef900f6003819b00123f9c0068fe5088e09a4c358055028e3f22003c67b007a016c0a78047000d016e01e863b032e19ec00680671f4e09ac860811902fd00f631d803d0152069c0bf82ff0492099c11990b0807b002480881452185002638a800900b61abc01e806d218100f602d819b032e1c5438484ed00be011c7f590671f5e055c002803c811b19ec046400981261c3c38a86390882023c7f4819d20ca13b4004867b0802070404e8053057a07f2049c19b0e2a18e42208fe3011f017c24c8035080a47cc06c406d8006194c036408b8d4a05fa043c1353095004616f816f0315000e0018010810b000c080408180060c5203fc0030961006e001801a80fb000cc5d40278006009a03bc003224101c600196c480db000c36d406b80060212034c00301c1019600182c880c7000c03e405f80061424288801a809f1e143bc80a2809b000cc1582c8808f066c0234049805e062a023c2c3019900560408014808b0e040c3404383be005201cc761002900de0f3801480630b6400a402bb17e0052013d013002900863ca8014803b072c00a4019879e0052001c1950005002e41480308007000c00c86850016000c006814d028e00fc00e801909da123c1358fbb1ff2407489e8445087a036405480551036205c40e88b3102221ac40f887d0042019485386bd249a041414b86a711b5008640f8055006a02a40cb830700020af447c909904aa16b40c682dd020605b41d9875c8017000c0068147007e053400e801903fe041c15e802104d6019c7fc901d20e6002c89e402184d61c2c09e401d803a008400f401d800603a400c801d029606cc0c0402180061e740aa8017807e00ea001c1db002e043c01080e9000601040a5815529cd00960aa91528043014c00b80030296007c0aa892b01ca01442e997de802f000c0a5864901d20554012866b24620544432866d0cde001c78a801703aa076c07b80210af100961248003029605540748649091e07541418285013a09f4848865f0cd219b40038763081a4a0c0a181a3004e142c0ba40178b6216fc262400381d2000c263400b81520492001c0030301001e0068003000e005c0058043018e23da010c10f03ea0b52005c017000e0924001800b042a03c2005c007002e002c01082c7048a092401280a501cd00960068017231a009405080070492002c31180030046008401586750cee15e401b809f0db500de00181b902b6058c10b804c8057000c298852b03720112010c24900060082012c14b0021002e00b80070492000c0058021842a1bba005c00d002e46340038249001615cc0358eb50fea0332005c003001a001c00b82c70142008c107808f049214bc8c680a1048e002c15c8155008a05ac3a58df92dc214fcc474017800e092400680a102a23bac003800301de021a003c00d0142000c01180211bbe0c6400380530006008c00680a100420b3c16a81d300920c3c021890f01de44041428017005600941c8821303150096295854700da1274a8482c7008e0cc2010c037000e014c010800d004a043c168402587aa017c12f813a8043) (q (ReplayFast.packedGroup 5 0x42002c007075600cc00e88fb11fe223447395cf002200f2000c007001e00bc0298003001600c4000807b000a00cc54093bf0cf6027400640058012001c005800100f61d943b3803100e602cc0cc8005039e19eca32892d23de22341a5834f05be08ec00a82d52ace043c17a400180061b9c000868500321bfc0094019800e1a1401880868003001c37380030062007c00080870027001c007802f000600c42c7809701a60c4c0cc8005009a24b449a888d036a24741a5834f00761c5c16f842d0f4a005443182e900710006003800f005e014c04e80310cf600040cc800500264644496888d069e08ec18e81fe8027001c0008005003e0c4c01b8199001e00bc029809d0cf6169438880310e66004c00c889306960d3c16f823b189a05e40ff4019800e496454140138e66001400181690022014444780350a6a233401340058052006c17a4001800e003c38880130002001401581da801f0064007400d8ace15cc0064019800e00c400e890711560092007c0070b1e006400d800e8023001c0b48733033200c41a583450021003e00381990062008c007804f11461c8c0b48733111a096c0c5401b801200b40254019800e0bd401f80410052011a001c4ed00060202005c00903b64b4408783d50ece30dc010400780120654024801f017600dc07a8033000e01e400c80db0096043c00d80b707aa161c8d1860111fa23fc46688e702460114540938f0262014c021809d030a0014056800a809303d44ae88ff11ce1614342804c803f04240014019809203d2007c019001d004e009800e8013002400f4045808a003a028c009031d013e404800e809b362c0074049ae96003a003c141000d011e6d8800e8087075c0034041b01e003a01fd31d001d00f6b91800e80774c5400340398d8e001a01bc477000d00d62eb800680671744003403186e2003a017c2d7001d00b61d6800e80530ecc00740278942001a012c3e7001d008e1f2800e8007002400380030a06109c00f868500b2097c8b5877b0049000e2138117004e122c001807f0075000e004800f003e0334020800300a60b5c0114027884e01d437f825e804b0c94848402389e2001a004c009000d007636f8006801f001c0078009003d003e00380e50046161c28285d10c0223fc473938f00a64c3c47e88cd001e03543c4801d01fe01448c88a830e661efc2f28099059614d40c591bf030603240c0402383b6003c06a83d5000e039428285d10c021af400e80ff08ee23f446684a7032600d4480891d11f606d4095800f01aa06bc0be80d70f12076c06080bf0fca1f7c37387b3262a589427787170e32157421780f9035a) (ReplayFast.packedGroup 1 0x1800104be4534000825f002d00060ca80070b1e00c400083ab000a0f5405582f52dfa559c8d4884f1122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40761 : (runProg 6 (evenMask 217) (s40761,get4 s40761 0) p40761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h76 h78 h80 h87 h88 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s40761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R Z7026 u64 64),(R u1 Z3 1)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u112 112),Z4212,(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1731,(R Z5023 u76 76),Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5645 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z159,Z3555,Z7476,Z159⟩,⟨Z1030,Z4467,Z1030,Z1030⟩,⟨Z1913,(R Z5141 u78 78),Z1913,Z1913⟩,⟨(R u60 (R u56 Z2639 56) 60),Z5962,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z318,Z3761,(R Z7711 u64 64),Z318⟩,⟨Z1309,(R Z4744 u76 76),Z1309,Z1309⟩,⟨Z2060,Z5266,Z2060,Z2060⟩,⟨(R Z2834 u120 120),(R (R (R Z6460 u30 30) u88 88) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z484,(R (R Z4062 u22 22) u76 76),Z484,Z484⟩,⟨Z1466,(R (R Z4908 u76 76) u78 78),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5433 u22 22),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3117 45),Z6724,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R (R (R Z7144 u30 30) u64 64) u94 94),(R u65 Z31 65)⟩,⟨Z920,Z4276,Z920,Z920⟩,⟨Z1780,(R (R Z5049 u76 76) u112 112),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z5732,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3613,(R Z7556 u64 64),(R Z189 u76 76)⟩,⟨Z1076,Z4551,Z1076,Z1076⟩,⟨Z1964,(R Z5163 u78 78),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R (R Z6066 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z3831,Z7755,Z353⟩,⟨Z1337,(R Z4767 u78 78),Z1337,Z1337⟩,⟨(R (R Z2101 u112 112) u120 120),Z5301,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u49 Z2902 49),Z6538,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4092 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R Z4929 u76 76),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z5468 u22 22) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3179 u64 64),(R (R Z6797 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z7255,(R u65 Z64 65)⟩,⟨(R u87 Z968 87),(R Z4326 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R Z5075 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z5768,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R (R (R Z7653 u30 30) u88 88) u94 94),(R u65 Z233 65)⟩,⟨(R u87 Z1189 87),Z4600,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,(R Z5192 u78 78),Z1989,Z1989⟩,⟨(R u56 Z2737 56),Z6174,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z383,Z3874,(R (R Z7779 u30 30) u94 94),Z383⟩,⟨(R u27 Z1365 27),(R Z4802 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2197,(R Z5347 u112 112),Z2197,Z2197⟩,⟨(R u60 Z2960 60),(R (R Z6590 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4130 u22 22) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1596 u23 23),(R (R Z4956 u22 22) u76 76),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2323 109),Z5598,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3210 u94 94),(R (R (R Z6855 u30 30) u64 64) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R (R (R Z7425 u30 30) u88 88) u94 94),(R u65 Z115 65)⟩,⟨Z1001,Z4428,Z1001,Z1001⟩,⟨Z1878,(R (R Z5096 u22 22) u78 78),Z1878,Z1878⟩,⟨(R u49 Z2578 49),(R Z5809 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z3710,(R Z7675 u88 88),Z277⟩,⟨(R u27 Z1255 27),Z4689,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2038,(R Z5216 u22 22),Z2038,Z2038⟩,⟨(R Z2784 u120 120),Z6338,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3976 u76 76),Z7809,(R u65 Z443 65)⟩,⟨(R u27 Z1421 27),Z4862,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2226 107),Z5389,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2997,Z6674,Z2997,Z2997⟩⟩,⟨⟨Z724,(R Z4165 u78 78),Z724,Z724⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z4990 u76 76),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),Z5618,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3261,Z6961,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7076,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4228,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R Z5029 u76 76),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z5710,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z164,Z3564,(R (R (R Z7503 u30 30) u88 88) u94 94),Z164⟩,⟨(R Z1037 u88 88),Z4520,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1930 109),(R Z5147 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2647 56),Z5986,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u87 Z329 87),Z3765,(R (R Z7734 u30 30) u94 94),(R u87 Z329 87)⟩,⟨Z1316,(R Z4750 u76 76),Z1316,Z1316⟩,⟨(R u56 Z2065 56),Z5271,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2846 56),(R Z6474 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4070 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1483,(R (R Z4913 u76 76) u78 78),Z1483,Z1483⟩,⟨(R u43 Z2249 43),(R (R Z5438 u22 22) u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3134 109),Z6745,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3403,(R Z7162 u64 64),(R u1 Z36 1)⟩,⟨Z924,Z4289,Z924,Z924⟩,⟨(R u43 Z1789 43),(R (R Z5058 u22 22) u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z5742,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R (R Z7601 u30 30) u94 94),(R u1 Z195 1)⟩,⟨Z1127,Z4564,Z1127,Z1127⟩,⟨Z1968,(R (R Z5167 u78 78) u112 112),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6092,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3848,Z7761,Z360⟩,⟨Z1347,Z4778,Z1347,Z1347⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5312,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),Z6558,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z585,(R (R Z4101 u76 76) u112 112),Z585,Z585⟩,⟨Z1518,(R Z4935 u76 76),Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R Z5479 u22 22),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3183 u30 30),(R Z6822 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R (R Z7261 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z989,(R Z4344 u22 22),Z989,Z989⟩,⟨Z1856,(R Z5080 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z5777,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3665,(R (R (R Z7657 u30 30) u88 88) u94 94),Z247⟩,⟨(R u87 Z1193 87),Z4626,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,Z5198,Z1993,Z1993⟩,⟨(R u56 Z2748 56),(R (R Z6198 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 Z390 80),Z3878,(R (R Z7784 u30 30) u94 94),(R u80 Z390 80)⟩,⟨(R (R u27 Z1382 27) u59 59),(R Z4811 u22 22),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨Z2202,Z5365,Z2202,Z2202⟩,⟨Z2971,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z659 109),(R Z4139 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1606 87),(R (R Z4960 u22 22) u76 76),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),Z5602,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z6889 u88 88),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R (R Z7433 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1005,Z4440,Z1005,Z1005⟩,⟨Z1884,(R Z5116 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z5826,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,Z3719,(R (R Z7684 u64 64) u88 88),Z289⟩,⟨(R u27 Z1267 27),(R Z4704 u112 112),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2047,Z5236,Z2047,Z2047⟩,⟨(R u56 Z2789 56),(R (R Z6368 u30 30) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z459,Z3997,Z7833,Z459⟩,⟨(R u60 Z1426 60),Z4875,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2230 107),Z5396,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3047 u91 91) u124 124),Z6684,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4169 u78 78) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1657 80),(R Z5005 u76 76),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5624,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z6978 u88 88),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R (R (R Z7109 u30 30) u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4236 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R Z5035 u76 76),Z1771,Z1771⟩,⟨(R u49 Z2499 49),Z5716,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z173,Z3575,(R (R Z7513 u30 30) u94 94),Z173⟩,⟨Z1042,Z4531,Z1042,Z1042⟩,⟨Z1946,(R Z5151 u78 78),Z1946,Z1946⟩,⟨(R (R Z2675 u120 120) u124 124),Z6008,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z335,Z3774,(R (R Z7739 u30 30) u94 94),Z335⟩,⟨Z1323,(R Z4755 u78 78),Z1323,Z1323⟩,⟨(R u56 Z2069 56),(R Z5280 u112 112),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2853 56),(R (R Z6489 u64 64) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4078 u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1491 u30 30),(R (R Z4919 u76 76) u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2270 107),(R Z5458 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3143 109),(R Z6781 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z7225,(R u1 Z40 1)⟩,⟨Z929,(R Z4295 u112 112),Z929,Z929⟩,⟨Z1807,(R Z5064 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2520 113),Z5754,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3633,(R (R (R Z7643 u30 30) u88 88) u94 94),(R u1 Z211 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4568,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1979,(R (R Z5173 u78 78) u112 112),Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R (R Z6134 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z369,Z3860,(R (R Z7769 u30 30) u94 94),Z369⟩,⟨(R Z1354 u94 94),Z4789,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5318 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R (R Z6576 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z589,(R Z4114 u76 76),Z589,Z589⟩,⟨Z1576,(R Z4941 u76 76),Z1576,Z1576⟩,⟨(R u109 Z2314 109),(R Z5487 u22 22),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3196,(R (R Z6828 u64 64) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z7270,Z87⟩,⟨Z993,(R (R Z4351 u22 22) u112 112),Z993,Z993⟩,⟨Z1863,(R Z5086 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z5788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z265,Z3675,(R Z7663 u88 88),Z265⟩,⟨(R (R u87 Z1197 87) u88 88),Z4648,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2000,Z5202,Z2000,Z2000⟩,⟨Z2770,Z6294,Z2770,Z2770⟩⟩,⟨⟨(R Z402 u88 88),Z3882,(R (R Z7788 u30 30) u94 94),(R Z402 u88 88)⟩,⟨(R (R u27 Z1386 27) u59 59),Z4832,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2206,Z5371,Z2206,Z2206⟩,⟨Z2989,Z6637,Z2989,Z2989⟩⟩,⟨⟨(R Z665 u78 78),(R Z4149 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1613 87),(R Z4980 u76 76),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2331 45),Z5608,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3241,Z6911,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R (R Z7453 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z1009,Z4447,Z1009,Z1009⟩,⟨Z1888,(R Z5120 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2612 113),(R Z5838 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3735,Z7689,Z296⟩,⟨Z1290,(R Z4734 u76 76),Z1290,Z1290⟩,⟨Z2051,(R Z5242 u112 112),Z2051,Z2051⟩,⟨(R u56 Z2795 56),(R Z6400 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z470,Z4012,(R Z7841 u64 64),Z470⟩,⟨(R u60 Z1432 60),(R Z4889 u112 112),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2235 107),Z5402,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z6694,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4182 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z5011 u76 76),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5631,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z6995,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R (R Z7137 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R Z905 u22 22),(R Z4256 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1775,(R Z5041 u76 76),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z5724,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3591,(R (R Z7534 u30 30) u94 94),Z180⟩,⟨(R Z1067 u22 22),Z4545,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1956,(R Z5157 u78 78),Z1956,Z1956⟩,⟨(R (R Z2679 u120 120) u124 124),Z6020,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3826,(R Z7747 u64 64),(R u87 Z343 87)⟩,⟨(R Z1330 u30 30),(R Z4760 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2088,Z5290,Z2088,Z2088⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6498 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4082 u76 76),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1507,(R Z4924 u76 76),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z5464 u22 22),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),Z6788,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,Z7243,(R u1 Z44 1)⟩,⟨Z934,Z4308,Z934,Z934⟩,⟨(R u107 Z1827 107),(R (R Z5068 u78 78) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),Z5761,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R Z7648 u88 88),(R u65 Z226 65)⟩,⟨(R u87 Z1185 87),Z4584,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1985,(R Z5181 u78 78),Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z6152,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3864,(R (R Z7774 u30 30) u94 94),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),Z4793,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,(R Z5326 u22 22),Z2177,Z2177⟩,⟨(R u60 Z2950 60),(R (R Z6584 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4122 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 Z1584 27),(R Z4950 u76 76),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2319 109),(R Z5498 u22 22),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3206 u94 94),(R (R Z6850 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R (R Z7402 u30 30) u94 94),(R u1 Z92 1)⟩,⟨Z997,(R Z4364 u22 22),Z997,Z997⟩,⟨Z1874,(R (R Z5092 u22 22) u78 78),Z1874,Z1874⟩,⟨(R u113 Z2557 113),Z5796,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3684,(R Z7668 u88 88),(R Z271 u22 22)⟩,⟨(R u56 Z1220 56),Z4672,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2018,(R Z5209 u22 22),Z2018,Z2018⟩,⟨Z2780,(R (R Z6316 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z429,Z3886,(R (R (R Z7793 u30 30) u64 64) u94 94),Z429⟩,⟨(R u60 (R u27 Z1417 27) 60),Z4853,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u43 Z2214 43),(R Z5377 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u124 124),Z6660,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4154 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1625,(R Z4984 u76 76),Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z5612 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3250,Z6941,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z150,Z3546,(R (R (R Z7460 u30 30) u64 64) u94 94),Z150⟩,⟨Z1023,(R Z4452 u112 112),Z1023,Z1023⟩,⟨(R u45 Z1898 45),(R Z5126 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,(R Z5868 u112 112),Z2626,Z2626⟩⟩,⟨⟨Z300,Z3756,(R (R Z7700 u30 30) u94 94),Z300⟩,⟨(R Z1304 u91 91),(R Z4740 u76 76),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u56 Z2055 56),Z5259,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2830,Z6428,Z2830,Z2830⟩⟩,⟨⟨Z475,(R (R Z4052 u76 76) u78 78),(R Z7850 u64 64),Z475⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z4897 u112 112),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u107 Z2241 107),(R Z5410 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3108 45),Z6713,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z776,Z4190,Z776,Z776⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5637,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,(R (R Z7004 u30 30) u94 94),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z7035 u64 64),(R u1 Z4 1)⟩,⟨(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),Z4214,(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112)⟩,⟨Z1742,(R (R Z5024 u76 76) u112 112),Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5646 u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z161,Z3557,(R Z7478 u64 64),Z161⟩,⟨Z1031,Z4468,Z1031,Z1031⟩,⟨(R u109 Z1918 109),(R Z5142 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2642 60),Z5964,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3762,(R Z7717 u64 64),(R Z321 u23 23)⟩,⟨Z1310,(R Z4745 u76 76),Z1310,Z1310⟩,⟨(R u56 Z2061 56),Z5267,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2841 56),(R Z6469 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z495,(R (R Z4063 u22 22) u76 76),Z495,Z495⟩,⟨Z1477,(R (R Z4910 u76 76) u78 78),Z1477,Z1477⟩,⟨(R u43 Z2246 43),(R Z5434 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3119 45),Z6733,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,(R Z7151 u64 64),(R u65 Z32 65)⟩,⟨Z921,Z4280,Z921,Z921⟩,⟨Z1781,(R (R Z5050 u76 76) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R Z5733 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3614,(R Z7560 u64 64),Z190⟩,⟨(R u87 Z1082 87),Z4552,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1965,(R Z5164 u78 78),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R (R Z6068 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,Z3833,(R Z7758 u64 64),Z354⟩,⟨Z1341,Z4768,Z1341,Z1341⟩,⟨Z2102,Z5302,Z2102,Z2102⟩,⟨(R Z2916 u59 59),Z6549,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4096 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1515 u94 94),(R Z4930 u76 76),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2307 45),(R Z5471 u22 22),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6801,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R Z7256 u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z969 87),(R Z4328 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R Z5077 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R Z5769 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3652,(R (R (R Z7654 u30 30) u88 88) u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1190 87),(R Z4604 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,(R Z5193 u22 22),Z1990,Z1990⟩,⟨Z2742,Z6178,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z384 80),Z3875,(R (R (R Z7781 u30 30) u64 64) u94 94),(R u80 Z384 80)⟩,⟨(R u27 Z1368 27),(R Z4806 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2198,Z5350,Z2198,Z2198⟩,⟨(R u60 Z2961 60),(R (R Z6592 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4132 u22 22) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1600 87),(R (R Z4957 u22 22) u76 76),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),Z5599,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z6877 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R Z7429 u88 88),(R u65 Z116 65)⟩,⟨Z1002,Z4430,Z1002,Z1002⟩,⟨Z1879,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R Z5810 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3713,(R (R Z7677 u64 64) u88 88),Z283⟩,⟨(R u27 Z1257 27),Z4690,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2043,(R (R Z5217 u22 22) u112 112),Z2043,Z2043⟩,⟨Z2785,Z6358,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u78 78),Z7812,(R u65 Z446 65)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z4868,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u107 Z2227 107),Z5391,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2998 u124 124),Z6676,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4166 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5002 u76 76),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z5619,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3262,(R (R (R Z6973 u30 30) u88 88) u94 94),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7079,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4230,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R Z5030 u76 76),Z1768,Z1768⟩,⟨(R u49 Z2493 49),Z5711,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z165,Z3569,(R Z7507 u88 88),Z165⟩,⟨(R Z1038 u88 88),Z4524,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1931 109),(R Z5148 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2648 60),Z5990,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z330,Z3767,(R (R Z7735 u30 30) u94 94),Z330⟩,⟨Z1317,(R Z4751 u78 78),Z1317,Z1317⟩,⟨(R u56 Z2066 56),(R Z5272 u112 112),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2847 56),(R Z6476 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4071 u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1484,(R (R Z4914 u76 76) u78 78),Z1484,Z1484⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5441 u22 22),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3137 109),Z6749,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7164,(R u1 Z37 1)⟩,⟨Z926,Z4291,Z926,Z926⟩,⟨(R u43 Z1792 43),(R Z5060 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),(R Z5745 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R (R Z7603 u30 30) u94 94),(R u1 Z200 1)⟩,⟨Z1128,Z4565,Z1128,Z1128⟩,⟨Z1969,(R Z5170 u78 78),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6110,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z363,Z3854,(R Z7762 u64 64),Z363⟩,⟨Z1348,Z4783,Z1348,Z1348⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5314 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4102 u76 76) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,(R Z4936 u76 76),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R Z5482 u22 22),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6823 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R (R Z7262 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z990,(R Z4348 u22 22),Z990,Z990⟩,⟨Z1858,(R Z5081 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z5778,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3671,(R (R (R Z7658 u30 30) u88 88) u94 94),Z249⟩,⟨(R u87 Z1194 87),Z4628,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,Z5199,Z1994,Z1994⟩,⟨(R Z2759 u22 22),Z6202,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z392,Z3879,(R (R Z7785 u30 30) u94 94),Z392⟩,⟨(R (R u27 Z1383 27) u59 59),Z4827,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2203,Z5366,Z2203,Z2203⟩,⟨Z2978,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),(R Z4140 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1607 87),(R (R (R Z4961 u22 22) u76 76) u112 112),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2328 109),(R Z5603 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3237 u59 59),(R (R Z6892 u30 30) u94 94),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R (R Z7435 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1006,Z4444,Z1006,Z1006⟩,⟨Z1885,(R Z5117 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z5827,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3721,(R (R Z7686 u64 64) u88 88),Z292⟩,⟨Z1279,(R Z4708 u112 112),Z1279,Z1279⟩,⟨Z2048,Z5238,Z2048,Z2048⟩,⟨(R u56 Z2790 56),Z6380,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z460,Z4000,(R Z7836 u64 64),Z460⟩,⟨(R u60 Z1428 60),Z4876,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2232 107),Z5397,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3067 60),(R Z6685 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z750,(R (R Z4170 u78 78) u112 112),Z750,Z750⟩,⟨Z1658,(R Z5006 u76 76),Z1658,Z1658⟩,⟨Z2382,Z5626,Z2382,Z2382⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z6979 u88 88),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7117 u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4248,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R Z5036 u76 76),Z1772,Z1772⟩,⟨(R u49 Z2502 49),Z5719,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z174,Z3578,(R (R Z7522 u30 30) u94 94),Z174⟩,⟨(R (R Z1063 u22 22) u23 23),Z4532,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1950,(R (R Z5152 u78 78) u112 112),Z1950,Z1950⟩,⟨(R (R Z2676 u120 120) u124 124),Z6012,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3816,(R (R (R Z7740 u30 30) u64 64) u94 94),(R u87 Z336 87)⟩,⟨Z1327,(R Z4757 u78 78),Z1327,Z1327⟩,⟨Z2076,Z5283,Z2076,Z2076⟩,⟨(R u56 Z2856 56),(R (R Z6490 u64 64) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z512,(R Z4079 u76 76),Z512,Z512⟩,⟨Z1492,(R (R Z4920 u76 76) u78 78),Z1492,Z1492⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R Z5459 u22 22) u112 112),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R u109 Z3145 109),Z6783,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R (R Z7237 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z930,(R Z4296 u112 112),Z930,Z930⟩,⟨(R u107 Z1815 107),(R Z5065 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z5755,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3635,(R Z7644 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4570 u112 112),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1981,(R Z5176 u78 78),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R (R Z6136 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z3861,(R (R Z7771 u30 30) u94 94),Z372⟩,⟨(R Z1355 u94 94),Z4790,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2155,(R Z5319 u22 22),Z2155,Z2155⟩,⟨Z2946,(R (R Z6578 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),(R Z4116 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1578 27),(R Z4942 u76 76),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2315 109),(R (R Z5489 u22 22) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,(R (R Z6839 u30 30) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R Z7282 u64 64),Z88⟩,⟨Z994,(R (R Z4352 u22 22) u112 112),Z994,Z994⟩,⟨Z1864,(R Z5087 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z5789,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3677,(R Z7664 u88 88),(R Z268 u22 22)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4652,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2006,(R Z5203 u112 112),Z2006,Z2006⟩,⟨Z2777,Z6306,Z2777,Z2777⟩⟩,⟨⟨Z406,Z3883,(R (R (R Z7790 u30 30) u64 64) u94 94),Z406⟩,⟨Z1413,(R Z4833 u112 112),Z1413,Z1413⟩,⟨(R u43 Z2210 43),Z5372,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2990,Z6640,Z2990,Z2990⟩⟩,⟨⟨Z689,(R Z4150 u78 78),Z689,Z689⟩,⟨Z1614,(R Z4981 u76 76),Z1614,Z1614⟩,⟨(R u45 Z2332 45),Z5609,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3242,Z6932,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z139,Z3524,(R (R Z7456 u30 30) u94 94),Z139⟩,⟨Z1017,Z4448,Z1017,Z1017⟩,⟨Z1889,(R Z5121 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z5855 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3737,Z7695,(R Z297 u78 78)⟩,⟨Z1299,(R Z4735 u76 76),Z1299,Z1299⟩,⟨(R u56 Z2052 56),Z5245,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2801,(R (R Z6414 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z471,Z4016,(R Z7845 u64 64),Z471⟩,⟨(R u60 Z1433 60),Z4892,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2238 107),(R Z5403 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z6696,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4184 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1678,(R Z5012 u76 76),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5632,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3317,Z6996,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R (R Z7139 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R Z906 u22 22),Z4269,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1777,(R (R Z5042 u76 76) u112 112),Z1777,Z1777⟩,⟨(R u113 Z2508 113),Z5726,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,Z3593,(R (R Z7535 u30 30) u94 94),Z183⟩,⟨(R u87 Z1070 87),Z4547,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1957,(R Z5158 u78 78),Z1957,Z1957⟩,⟨(R (R Z2680 u120 120) u124 124),Z6024,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z344,Z3828,Z7748,Z344⟩,⟨(R Z1333 u30 30),(R Z4762 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R Z2096 u112 112) u120 120),Z5291,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6522,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4083 u76 76),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1509,(R Z4926 u76 76),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R Z5465 u22 22),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3153,Z6790,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7246,(R u1 Z45 1)⟩,⟨Z936,(R Z4317 u22 22),Z936,Z936⟩,⟨Z1837,(R Z5071 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z5762,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R Z7649 u88 88),(R u65 Z227 65)⟩,⟨(R u87 Z1186 87),Z4588,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,(R Z5182 u78 78),Z1986,Z1986⟩,⟨Z2731,Z6156,Z2731,Z2731⟩⟩,⟨⟨(R Z379 u16 16),Z3866,(R (R (R Z7775 u30 30) u64 64) u94 94),(R Z379 u16 16)⟩,⟨(R Z1359 u94 94),(R Z4794 u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2178,Z5341,Z2178,Z2178⟩,⟨(R u60 Z2957 60),(R (R Z6585 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4124 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1585 27),(R Z4951 u76 76),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2320 109),(R (R Z5501 u22 22) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3207 u94 94),(R (R Z6851 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z7405,(R u1 Z100 1)⟩,⟨Z998,(R Z4367 u22 22),Z998,Z998⟩,⟨Z1875,(R (R Z5093 u22 22) u78 78),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z5797 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3686,(R (R Z7672 u64 64) u88 88),(R Z272 u22 22)⟩,⟨(R u56 Z1221 56),(R Z4674 u112 112),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2020,(R Z5211 u22 22),Z2020,Z2020⟩,⟨(R Z2781 u120 120),Z6318,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3898 u76 76),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u65 Z434 65)⟩,⟨(R u27 Z1418 27),(R Z4854 u112 112),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2216 43),Z5384,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2994 u124 124),Z6662,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4156 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1630,(R Z4985 u76 76),Z1630,Z1630⟩,⟨(R u45 Z2336 45),Z5615,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3255,Z6943,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z152,Z3547,(R Z7467 u64 64),Z152⟩,⟨Z1024,Z4462,Z1024,Z1024⟩,⟨(R u45 Z1899 45),(R Z5138 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,Z5882,Z2628,Z2628⟩⟩,⟨⟨Z304,Z3758,(R (R Z7701 u30 30) u94 94),Z304⟩,⟨Z1305,(R Z4741 u76 76),Z1305,Z1305⟩,⟨(R u56 Z2057 56),Z5261,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u87 Z2831 87),Z6432,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z477,(R Z4056 u76 76),(R Z7851 u64 64),Z477⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R Z4904 u76 76) u78 78),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨Z2242,(R Z5411 u112 112),Z2242,Z2242⟩,⟨(R u45 Z3111 45),Z6716,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u80 Z811 80),Z4192,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5016 u76 76) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R Z5638 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3323,(R (R Z7005 u30 30) u94 94),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7068,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R Z5027 u76 76),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z5652,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z162,Z3559,(R (R Z7492 u30 30) u94 94),Z162⟩,⟨Z1035,Z4514,Z1035,Z1035⟩,⟨(R u109 Z1924 109),(R (R Z5143 u78 78) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z5974,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z323 u23 23),Z3763,(R Z7732 u64 64),(R Z323 u23 23)⟩,⟨Z1311,(R (R Z4746 u76 76) u112 112),Z1311,Z1311⟩,⟨(R u56 Z2063 56),Z5268,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2843 56),(R Z6470 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z505,(R (R Z4064 u22 22) u76 76),Z505,Z505⟩,⟨Z1480,(R (R Z4911 u76 76) u78 78),Z1480,Z1480⟩,⟨(R u43 Z2247 43),(R Z5435 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),Z6734,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,Z7153,(R u65 Z34 65)⟩,⟨Z922,Z4284,Z922,Z922⟩,⟨Z1782,(R Z5056 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z5738 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3615,(R Z7565 u64 64),(R Z191 u76 76)⟩,⟨(R u87 Z1083 87),Z4556,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1966,(R Z5165 u78 78),Z1966,Z1966⟩,⟨(R u49 Z2699 49),Z6082,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z356,Z3842,Z7759,Z356⟩,⟨Z1342,Z4771,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5305 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),Z6552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R Z4098 u76 76),Z573,Z573⟩,⟨(R Z1516 u94 94),(R Z4931 u76 76),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2308 45),(R Z5475 u22 22),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6819 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R (R Z7257 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R u87 Z981 87),(R Z4336 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1852,(R Z5078 u78 78),Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z5772,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R (R (R Z7655 u30 30) u88 88) u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),Z4616,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,Z5195,Z1991,Z1991⟩,⟨(R u56 Z2745 56),Z6184,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z386,Z3876,(R (R Z7782 u30 30) u94 94),Z386⟩,⟨(R u27 Z1371 27),(R Z4807 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2199,Z5363,Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R (R Z6594 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4137 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1601,(R (R Z4958 u22 22) u76 76),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z5600,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3232 u59 59) u64 64),Z6886,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R Z7430 u88 88),(R u65 Z117 65)⟩,⟨Z1003,Z4434,Z1003,Z1003⟩,⟨Z1882,(R (R Z5100 u22 22) u78 78),Z1882,Z1882⟩,⟨(R u49 Z2588 49),(R Z5818 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3716,(R (R Z7681 u64 64) u88 88),Z285⟩,⟨(R u27 Z1258 27),Z4691,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2044,(R Z5220 u22 22),Z2044,Z2044⟩,⟨(R Z2786 u120 120),Z6362,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3988,Z7818,(R u65 Z449 65)⟩,⟨(R u60 (R u27 Z1423 27) 60),Z4869,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u107 Z2228 107),(R Z5392 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z6677,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4167 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5003 u76 76),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),(R Z5620 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,(R Z6975 u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z7081 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4232,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,(R (R Z5031 u76 76) u112 112),Z1769,Z1769⟩,⟨(R u49 Z2495 49),(R Z5712 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z166,Z3572,(R Z7508 u88 88),Z166⟩,⟨(R Z1040 u88 88),Z4528,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1939,(R Z5149 u78 78),Z1939,Z1939⟩,⟨Z2664,(R (R Z5994 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z332 87),Z3769,(R (R Z7736 u30 30) u94 94),(R u87 Z332 87)⟩,⟨Z1321,(R Z4752 u78 78),Z1321,Z1321⟩,⟨Z2067,Z5275,Z2067,Z2067⟩,⟨(R u56 Z2850 56),(R Z6478 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4072 u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1489 u30 30),(R (R Z4915 u76 76) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5442 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3139 109),(R Z6752 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R Z7171 u64 64),(R u1 Z38 1)⟩,⟨Z927,Z4292,Z927,Z927⟩,⟨(R u43 Z1801 43),(R Z5062 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R Z5746 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R (R (R Z7604 u30 30) u64 64) u94 94),(R u1 Z206 1)⟩,⟨Z1131,Z4566,Z1131,Z1131⟩,⟨Z1975,(R Z5171 u78 78),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z6124 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,Z3858,Z7763,Z365⟩,⟨Z1349,(R Z4784 u22 22),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5316 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4103 u76 76) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1573 27),(R (R Z4937 u22 22) u76 76),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2312 45),(R (R Z5483 u22 22) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3186,(R Z6824 u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R (R Z7263 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z991,(R (R Z4349 u22 22) u112 112),Z991,Z991⟩,⟨Z1859,(R Z5082 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z5781 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z256,Z3672,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z256⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4632 u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1995,Z5200,Z1995,Z1995⟩,⟨Z2768,Z6216,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z394 80),Z3880,(R (R (R Z7786 u30 30) u64 64) u94 94),(R u80 Z394 80)⟩,⟨(R (R u27 Z1384 27) u59 59),Z4829,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2204,Z5367,Z2204,Z2204⟩,⟨Z2979,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z663 109),(R Z4146 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1608,(R (R Z4964 u22 22) u76 76),Z1608,Z1608⟩,⟨Z2329,Z5606,Z2329,Z2329⟩,⟨Z3238,Z6898,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R (R Z7444 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1007,Z4445,Z1007,Z1007⟩,⟨Z1886,(R Z5118 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z5830 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R (R Z7687 u64 64) u88 88),(R Z294 u78 78)⟩,⟨Z1286,Z4732,Z1286,Z1286⟩,⟨Z2049,Z5239,Z2049,Z2049⟩,⟨(R u56 Z2792 56),Z6384,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z463,Z4008,Z7838,Z463⟩,⟨(R u60 Z1429 60),(R Z4878 u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2233 107),(R Z5398 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z6686 u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4171 u78 78) u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1661 80),(R (R Z5007 u76 76) u112 112),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5627 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3313 u112 112) u124 124),(R (R Z6981 u64 64) u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z7128 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z883,Z4252,Z883,Z883⟩,⟨Z1773,(R (R Z5037 u76 76) u112 112),Z1773,Z1773⟩,⟨(R u49 Z2505 49),(R Z5720 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3579,Z7526,Z177⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4534 u112 112),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1953,(R Z5155 u78 78),Z1953,Z1953⟩,⟨(R Z2677 u120 120),Z6014,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z340 87),Z3817,Z7744,(R u87 Z340 87)⟩,⟨(R Z1328 u30 30),(R Z4758 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2079,Z5286,Z2079,Z2079⟩,⟨(R u56 Z2859 56),(R (R Z6492 u64 64) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4080 u76 76),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1503,(R Z4921 u76 76),Z1503,Z1503⟩,⟨(R u45 Z2297 45),(R Z5462 u22 22),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3147 109),(R (R Z6784 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7238,(R u1 Z42 1)⟩,⟨Z932,Z4305,Z932,Z932⟩,⟨(R u107 Z1818 107),(R Z5066 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z5756 u112 112),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R Z7646 u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4572 u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1982,(R Z5177 u78 78),Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z6144,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3862,(R (R Z7772 u30 30) u94 94),(R Z375 u16 16)⟩,⟨(R Z1356 u94 94),Z4791,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2175,(R Z5321 u22 22),Z2175,Z2175⟩,⟨(R u60 Z2947 60),(R (R Z6580 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4118 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1579 27),(R Z4946 u76 76),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2316 109),(R (R Z5494 u22 22) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,Z6843,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R Z7399 u88 88),(R u1 Z89 1)⟩,⟨Z995,(R Z4361 u22 22),Z995,Z995⟩,⟨Z1866,(R (R Z5089 u22 22) u78 78),Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z5791 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z269,Z3680,(R (R Z7666 u64 64) u88 88),Z269⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4656 u112 112),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2015,Z5206,Z2015,Z2015⟩,⟨Z2778,Z6310,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R (R Z7791 u30 30) u94 94),(R u1 Z411 1)⟩,⟨(R u27 Z1414 27),Z4836,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2211 43),Z5375,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2991,Z6654,Z2991,Z2991⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4151 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),(R Z4982 u76 76),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2333 45),Z5610,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3244,Z6939,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z141,Z3525,(R (R Z7457 u30 30) u94 94),Z141⟩,⟨Z1018,(R Z4450 u112 112),Z1018,Z1018⟩,⟨Z1890,(R (R Z5122 u78 78) u112 112),Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R Z5856 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3739,(R (R Z7697 u30 30) u94 94),(R Z298 u78 78)⟩,⟨(R Z1301 u91 91),(R (R Z4736 u22 22) u76 76),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2053,Z5246,Z2053,Z2053⟩,⟨Z2827,(R (R Z6416 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z472,Z4020,(R Z7847 u64 64),Z472⟩,⟨Z1450,Z4893,Z1450,Z1450⟩,⟨(R u107 Z2239 107),Z5406,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6698 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4186 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5013 u76 76),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5633 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3319,(R (R Z7002 u30 30) u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R (R Z7140 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z907,Z4271,Z907,Z907⟩,⟨Z1778,(R Z5045 u76 76),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z5727 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,Z3595,(R (R (R Z7538 u30 30) u64 64) u94 94),Z186⟩,⟨(R u87 Z1071 87),Z4548,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,(R Z5159 u78 78),Z1959,Z1959⟩,⟨Z2681,Z6032,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z346 87),Z3829,Z7749,(R u87 Z346 87)⟩,⟨Z1335,(R (R Z4763 u78 78) u112 112),Z1335,Z1335⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z5293 u112 112),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z6534 u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4084 u76 76),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1510,(R Z4927 u76 76),Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R Z5466 u22 22),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z6794 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,(R Z7247 u64 64),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R Z4318 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1841,(R Z5072 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z5763 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3644,(R (R Z7651 u64 64) u88 88),(R u65 Z231 65)⟩,⟨(R u87 Z1187 87),Z4592,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1987,(R (R Z5185 u78 78) u112 112),Z1987,Z1987⟩,⟨Z2734,Z6160,Z2734,Z2734⟩⟩,⟨⟨Z380,Z3868,(R (R Z7777 u30 30) u94 94),Z380⟩,⟨(R u27 Z1361 27),Z4797,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2195,Z5343,Z2195,Z2195⟩,⟨(R u60 Z2958 60),(R (R Z6586 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4125 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1588,(R (R Z4953 u22 22) u76 76),Z1588,Z1588⟩,⟨(R u109 Z2321 109),(R (R Z5502 u22 22) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3208 u94 94),(R (R Z6852 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,Z7406,(R u1 Z101 1)⟩,⟨Z999,(R Z4368 u22 22),Z999,Z999⟩,⟨Z1876,(R (R Z5094 u22 22) u78 78),Z1876,Z1876⟩,⟨Z2574,(R Z5802 u112 112),Z2574,Z2574⟩⟩,⟨⟨(R Z273 u22 22),Z3707,(R Z7673 u88 88),(R Z273 u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4676 u112 112),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2021,(R Z5213 u22 22),Z2021,Z2021⟩,⟨(R Z2782 u120 120),Z6330,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3902 u78 78),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u65 Z437 65)⟩,⟨(R u27 Z1419 27),Z4858,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2223 43),(R Z5385 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2995 u124 124),(R Z6669 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4160 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z4986 u76 76) u112 112),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2337 45),Z5616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R Z6945 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z156,Z3550,Z7468,Z156⟩,⟨Z1025,Z4464,Z1025,Z1025⟩,⟨(R u45 Z1904 45),(R Z5139 u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z5899,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z309,Z3759,(R (R Z7703 u30 30) u94 94),Z309⟩,⟨(R Z1306 u91 91),(R Z4742 u76 76),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2058,Z5262,Z2058,Z2058⟩,⟨(R u87 Z2832 87),Z6444,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z478,(R Z4060 u76 76),(R Z7852 u64 64),Z478⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R Z4905 u76 76) u78 78),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u43 Z2243 43),Z5417,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3113 45),(R Z6719 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),Z4202,(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5019 u76 76),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z5641,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3324,(R (R Z7006 u30 30) u94 94),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7075,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4220,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z5028 u76 76),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z5709,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z163,Z3560,(R Z7502 u88 88),Z163⟩,⟨(R Z1036 u88 88),Z4516,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1925 109),(R Z5146 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z5984 u88 88),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3764,(R (R Z7733 u30 30) u94 94),(R Z325 u23 23)⟩,⟨Z1315,(R Z4749 u76 76),Z1315,Z1315⟩,⟨Z2064,Z5269,Z2064,Z2064⟩,⟨(R u56 Z2844 56),(R Z6472 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4069 u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1481,(R (R Z4912 u76 76) u78 78),Z1481,Z1481⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5437 u22 22),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3125 45),(R (R Z6739 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z35,Z3401,Z7155,Z35⟩,⟨Z923,Z4288,Z923,Z923⟩,⟨Z1784,(R Z5057 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z5741,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3616,(R (R Z7600 u30 30) u94 94),Z194⟩,⟨Z1093,Z4560,Z1093,Z1093⟩,⟨Z1967,(R Z5166 u78 78),Z1967,Z1967⟩,⟨(R u49 Z2700 49),Z6084,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z359,Z3843,Z7760,Z359⟩,⟨Z1343,Z4773,Z1343,Z1343⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5306 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2924 113),Z6554,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,(R Z4100 u76 76),Z579,Z579⟩,⟨(R Z1517 u94 94),(R (R Z4932 u76 76) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z5476 u22 22) u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z6820 u30 30) u88 88) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R (R Z7260 u30 30) u94 94),(R u65 Z67 65)⟩,⟨(R Z986 u91 91),(R Z4340 u22 22),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1853,(R Z5079 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z5774 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3656,(R (R (R Z7656 u30 30) u88 88) u94 94),Z244⟩,⟨(R u87 Z1192 87),Z4620,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1992,Z5197,Z1992,Z1992⟩,⟨(R u56 Z2746 56),Z6194,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3877,(R (R Z7783 u30 30) u94 94),(R u80 Z388 80)⟩,⟨(R u27 Z1377 27),(R (R Z4808 u22 22) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2201,Z5364,Z2201,Z2201⟩,⟨Z2965,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),(R Z4138 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,(R (R Z4959 u22 22) u76 76),Z1602,Z1602⟩,⟨(R u109 Z2326 109),Z5601,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6887,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z7431 u88 88),(R u65 Z118 65)⟩,⟨Z1004,Z4436,Z1004,Z1004⟩,⟨Z1883,(R (R Z5101 u22 22) u78 78),Z1883,Z1883⟩,⟨(R u49 Z2591 49),(R Z5823 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z286,Z3718,(R Z7682 u88 88),Z286⟩,⟨(R u27 Z1266 27),Z4692,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2046,(R Z5221 u22 22),Z2046,Z2046⟩,⟨Z2787,(R (R Z6366 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z455,(R Z3992 u22 22),(R Z7822 u64 64),Z455⟩,⟨Z1425,(R Z4871 u112 112),Z1425,Z1425⟩,⟨(R u107 Z2229 107),Z5395,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z6682,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4168 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5004 u76 76),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z5623,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3294,(R Z6976 u88 88),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7088,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4234 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z5034 u76 76),Z1770,Z1770⟩,⟨(R u49 Z2497 49),Z5715,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z167,Z3574,(R (R Z7511 u64 64) u88 88),Z167⟩,⟨(R Z1041 u88 88),Z4529,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,(R Z5150 u78 78),Z1943,Z1943⟩,⟨Z2670,(R (R Z5996 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z334 87),Z3773,(R (R Z7737 u30 30) u94 94),(R u87 Z334 87)⟩,⟨Z1322,(R (R Z4753 u22 22) u78 78),Z1322,Z1322⟩,⟨(R u56 Z2068 56),Z5276,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2852 56),(R Z6484 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4077 u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1490 u30 30),(R (R (R Z4916 u76 76) u78 78) u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5455 u22 22),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3141 109),Z6779,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z7193 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z928,(R Z4293 u112 112),Z928,Z928⟩,⟨(R u43 Z1802 43),(R Z5063 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z5752,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3632,(R Z7622 u64 64),(R u1 Z207 1)⟩,⟨Z1140,Z4567,Z1140,Z1140⟩,⟨Z1976,(R Z5172 u78 78),Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6130,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,Z3859,(R Z7767 u64 64),Z366⟩,⟨Z1353,Z4788,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5317 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4104 u76 76) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1575,(R Z4939 u76 76),Z1575,Z1575⟩,⟨(R u109 Z2313 109),(R Z5486 u22 22),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,(R Z6826 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R (R (R Z7264 u30 30) u64 64) u94 94),(R u65 Z71 65)⟩,⟨Z992,(R (R Z4350 u22 22) u112 112),Z992,Z992⟩,⟨Z1862,(R (R Z5083 u78 78) u112 112),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z5782 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3674,(R Z7662 u88 88),Z262⟩,⟨(R (R u87 Z1196 87) u88 88),Z4644,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1996,Z5201,Z1996,Z1996⟩,⟨Z2769,Z6220,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z397 80),Z3881,(R (R Z7787 u30 30) u94 94),(R u80 Z397 80)⟩,⟨(R (R u27 Z1385 27) u59 59),Z4830,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2205,(R Z5368 u112 112),Z2205,Z2205⟩,⟨Z2982,(R Z6628 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z664 109),(R Z4148 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),(R (R Z4965 u22 22) u76 76),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2330 45),Z5607,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,(R Z6900 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,Z7448,(R u65 Z128 65)⟩,⟨Z1008,Z4446,Z1008,Z1008⟩,⟨Z1887,(R Z5119 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z5831 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R (R Z7688 u30 30) u94 94),(R Z295 u78 78)⟩,⟨Z1287,(R (R Z4733 u76 76) u78 78),Z1287,Z1287⟩,⟨Z2050,Z5241,Z2050,Z2050⟩,⟨(R u56 Z2793 56),Z6388,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z466,Z4010,(R Z7839 u64 64),Z466⟩,⟨(R u60 Z1431 60),(R Z4884 u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2234 107),Z5401,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z6690,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4172 u78 78) u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1670 80),(R Z5010 u76 76),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5630,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z6992 u30 30) u94 94),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7131,(R u65 Z26 65)⟩,⟨(R Z904 u22 22),(R Z4254 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1774,(R Z5040 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z5723,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z179,Z3589,(R (R Z7531 u30 30) u94 94),Z179⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4536 u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1955,(R Z5156 u78 78),Z1955,Z1955⟩,⟨(R Z2678 u124 124),Z6016,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3823,Z7745,(R u87 Z342 87)⟩,⟨(R Z1329 u30 30),(R Z4759 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2082,(R Z5287 u112 112),Z2082,Z2082⟩,⟨(R (R u56 Z2861 56) u64 64),Z6493,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4081 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1506,(R (R Z4922 u22 22) u76 76),Z1506,Z1506⟩,⟨(R u45 Z2298 45),(R Z5463 u22 22),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3150 109),Z6786,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R (R Z7239 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z933,Z4306,Z933,Z933⟩,⟨(R u107 Z1819 107),(R Z5067 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z5759,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R Z7647 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4582,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1984,(R (R Z5178 u78 78) u112 112),Z1984,Z1984⟩,⟨(R u113 Z2725 113),Z6148,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3863,(R (R Z7773 u30 30) u94 94),(R Z377 u16 16)⟩,⟨Z1357,Z4792,Z1357,Z1357⟩,⟨Z2176,(R (R Z5322 u22 22) u112 112),Z2176,Z2176⟩,⟨(R u60 Z2949 60),(R (R Z6582 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z618,(R Z4120 u76 76),Z618,Z618⟩,⟨Z1582,(R (R Z4947 u76 76) u112 112),Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R Z5497 u22 22),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,(R (R Z6848 u30 30) u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7401,(R u1 Z91 1)⟩,⟨Z996,(R Z4363 u22 22),Z996,Z996⟩,⟨Z1867,(R (R Z5091 u22 22) u78 78),Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z5794,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3683,(R Z7667 u88 88),(R Z270 u22 22)⟩,⟨(R u56 Z1219 56),Z4668,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2017,Z5207,Z2017,Z2017⟩,⟨Z2779,(R (R Z6314 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R (R Z7792 u30 30) u94 94),(R u1 Z414 1)⟩,⟨(R u27 Z1416 27),Z4837,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2212 43),Z5376,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2992,Z6658,Z2992,Z2992⟩⟩,⟨⟨(R Z693 u16 16),(R Z4152 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1621 u91 91),(R Z4983 u76 76),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2334 45),Z5611,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3246,Z6940,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z146,Z3545,(R (R Z7459 u30 30) u94 94),Z146⟩,⟨Z1019,(R Z4451 u112 112),Z1019,Z1019⟩,⟨(R u45 Z1892 45),(R Z5125 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3741,(R (R Z7699 u30 30) u94 94),(R Z299 u78 78)⟩,⟨(R Z1302 u91 91),(R Z4738 u76 76),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2054,Z5258,Z2054,Z2054⟩,⟨(R u87 Z2828 87),Z6424,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z473,(R (R Z4050 u76 76) u78 78),(R Z7848 u64 64),Z473⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z4896 u112 112),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2240 107),Z5407,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,(R Z6708 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z758 80),(R Z4188 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5014 u76 76),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5636,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3321,(R (R Z7003 u30 30) u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3382,(R (R Z7141 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R Z908 u22 22),Z4272,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1779,(R Z5046 u76 76),Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z5731,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3609,Z7552,(R Z188 u76 76)⟩,⟨(R u87 Z1072 87),Z4550,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,(R (R Z5160 u78 78) u112 112),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6048,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z3830,Z7754,Z348⟩,⟨Z1336,(R Z4766 u78 78),Z1336,Z1336⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z5298 u112 112),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2893,(R (R Z6536 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z551 107),(R Z4088 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),(R Z4928 u76 76),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2303 45),(R Z5467 u22 22),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3163,Z6796,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R (R Z7248 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R Z4319 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(R (R Z5073 u22 22) u78 78),Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z5767,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R (R (R Z7652 u30 30) u88 88) u94 94),(R u65 Z232 65)⟩,⟨(R u87 Z1188 87),Z4596,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,(R (R Z5186 u78 78) u112 112),Z1988,Z1988⟩,⟨(R u56 Z2736 56),(R Z6168 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u80 Z381 80),Z3873,(R (R Z7778 u30 30) u94 94),(R u80 Z381 80)⟩,⟨(R u27 Z1362 27),Z4798,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2196,Z5346,Z2196,Z2196⟩,⟨(R u60 Z2959 60),(R (R Z6588 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4128 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1591 27),(R (R Z4955 u22 22) u76 76),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2322 109),(R Z5508 u22 22),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3209 u94 94),(R (R Z6853 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7424 u88 88),(R u1 Z104 1)⟩,⟨Z1000,Z4426,Z1000,Z1000⟩,⟨Z1877,(R (R Z5095 u22 22) u78 78),Z1877,Z1877⟩,⟨Z2575,Z5806,Z2575,Z2575⟩⟩,⟨⟨Z276,Z3708,(R Z7674 u88 88),Z276⟩,⟨Z1254,Z4688,Z1254,Z1254⟩,⟨Z2032,(R Z5214 u22 22),Z2032,Z2032⟩,⟨(R Z2783 u120 120),Z6334,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3930,Z7808,(R u65 Z440 65)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z4859,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R (R u43 Z2225 43) u59 59),Z5388,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R Z2996 u124 124),(R Z6672 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4164 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z4989 u76 76),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z5617,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3260,(R (R Z6950 u30 30) u94 94),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z7471,Z158⟩,⟨Z1029,Z4465,Z1029,Z1029⟩,⟨(R u45 Z1905 45),(R Z5140 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2636 60),Z5960,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z315,Z3760,(R (R (R Z7704 u30 30) u64 64) u94 94),Z315⟩,⟨Z1307,(R Z4743 u76 76),Z1307,Z1307⟩,⟨(R u56 Z2059 56),(R Z5263 u112 112),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u87 Z2833 87),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z483,(R (R Z4061 u22 22) u76 76),Z483,Z483⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z4906 u22 22) u76 76) u78 78),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u43 Z2244 43),(R Z5432 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3115 45),(R (R Z6722 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),Z4204,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5020 u76 76),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5642,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R (R (R Z7008 u30 30) u64 64) u94 94),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40761 ok40761)
