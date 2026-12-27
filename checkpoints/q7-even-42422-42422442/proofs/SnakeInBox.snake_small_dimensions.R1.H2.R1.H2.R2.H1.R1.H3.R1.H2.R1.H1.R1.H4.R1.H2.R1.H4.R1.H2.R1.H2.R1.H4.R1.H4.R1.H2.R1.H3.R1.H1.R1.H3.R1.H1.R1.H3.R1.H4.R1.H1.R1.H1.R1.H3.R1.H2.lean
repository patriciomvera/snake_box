import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 855781789896425520) (lf 57349)) (node (lf 105014166282383) (lf 9298023783451228373008) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117023) (lf 1062965520469164052) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990819) (lf 1062952875548573708) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 1062957276816310340) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 6641584558137745408030) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 1728560) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 103364025516052) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 1008895936929988632) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 9371846801737359360040) (lf 16040583339) (lf 16040583339)) (node (lf 100948774286038799349235726) (lf 8707493781512778776584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389566517) (lf 936849888300892216) (lf 8389566517) (lf 8389566517))) (node (node (lf 434197) (lf 1135012667535654947) (lf 434197) (lf 434197)) (node (lf 4228325427) (lf 9298167929425630068808) (lf 4228325427) (lf 4228325427)) (node (lf 9076798002143725928598) (lf 720657313635139596) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1148555360443678942) (lf 1098981674178215972) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1540144) (lf 1335443)) (node (lf 123708011454609) (lf 7600770210677578252312) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624304824) (lf 1826976) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 87970460073998) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261177481) (lf 3424627) (lf 114361960628286) (lf 110512261177481)) (node (lf 128105521160359) (lf 7379508364282998194206) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302231115) (lf 1062972119954849848) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 882808890990297108) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 1144003926154002462) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381414440) (lf 9371810775139363586092) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750395977) (lf 738665108900970504) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233883240) (lf 13154648132) (lf 25233883240) (lf 25233883240))) (node (node (lf 10671546515) (lf 1135020368882270286) (lf 10671546515) (lf 10671546515)) (node (lf 532537) (lf 950340894362599432) (lf 532537) (lf 532537)) (node (lf 2056403) (lf 855771899526365196) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 11140464678) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 9002839868166017318962) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 7527046284777389129752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649893058) (lf 1062972118612672548) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 1062952875682791438) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 1053936882281627786) (lf 9298077834343338311710) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 1540191) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 936838893184614436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389090457605750796) (lf 864785690951942188) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864371) (lf 7600923348458071916596) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 855758700152225800) (lf 14027432137) (lf 14027432137)) (node (lf 16980599019) (lf 846770199440212004) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 9297843639466133225488) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532881048) (lf 122606285062156) (lf 105565532881048) (lf 105565532881048)) (node (lf 2089183) (lf 8560036924712169029644) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 882798990016774186) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 12617973816) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 9298023787849274884120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1071972720931880998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 6567779561946705330196) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884139) (lf 7379508369780556333096) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 15570985064) (lf 130305886822541) (lf 130305886822541)) (node (lf 15839592656) (lf 11409817642) (lf 15839592656) (lf 15839592656))) (node (node (lf 936836693155233928) (lf 1008905283517022260) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916265447589) (lf 7527172407557188288576) (lf 103916265447589) (lf 103916265447589)) (node (lf 22817964052) (lf 1098981672299167752) (lf 22817964052) (lf 22817964052)) (node (lf 139104127525053) (lf 7010564478907416199204) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671579275) (lf 9297915697060171284496) (lf 10671579275) (lf 10671579275)) (node (lf 138551351550124) (lf 116011094360078) (lf 138551351550124) (lf 138551351550124)) (node (lf 876647) (lf 936825693676109836) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 882808892466692138) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 103366441500720) (lf 1106053)) (node (lf 8191210140627843104910) (lf 9298077826646756917264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356228145) (lf 116009483894820) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 104463000387596) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3309929) (lf 1044949475376562256) (lf 84122371432583)) (node (lf 57727649128485) (lf 8264898036627138740254) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 950363986925699122) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 9932505108) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961593097067841052678) (lf 1135014318682636312) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040386703) (lf 9372080988917983051816) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297862) (lf 666607514862911496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576181) (lf 107764757299268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83572884127876) (lf 1144019869408149568) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228276263) (lf 9298167931624653324364) (lf 4228276263) (lf 4228276263)) (node (lf 123159866572952) (lf 6567707499954620760076) (lf 123159866572952) (lf 123159866572952)) (node (lf 9408965512754617893054) (lf 107763145932836) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 12751192112) (lf 1409359877)) (node (lf 1008911880453079184) (lf 6346436649659320827928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 950357388916310052) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 738668407435853838) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 9002947964452679057476) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 9297969747952281223198) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 14966784056) (lf 13893214411) (lf 13893214411)) (node (lf 9298226494919463764140) (lf 12617678868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 9298059827641410191404) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12396576851988690042896) (lf 90169080578056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233784888) (lf 15570567272) (lf 25233784888) (lf 25233784888))) (node (node (lf 13745439023113) (lf 1144037461594194016) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 950360685572194312) (lf 4362543157) (lf 4362543157)) (node (lf 2056347) (lf 1098966279404814348) (lf 2056347) (lf 2056347)) (node (lf 3293453) (lf 101166210285606) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 1098981675117740082) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 9371720692151699734552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 14161313828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 134149948997646) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 9371873817837565493278) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124497688531386380) (lf 1062972120357503038) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958095) (lf 765703206855852070) (lf 1958095) (lf 1958095))) (node (node (lf 88520417992845) (lf 918841537910636588) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638464533) (lf 8265042163909842763828) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 846774595607740424) (lf 14027432081) (lf 14027432081)) (node (lf 2072701) (lf 93469494558756) (lf 2072701) (lf 2072701))) (node (node (lf 119307280490633) (lf 6641539514444890226704) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228276267) (lf 950360685840629772) (lf 4228276267) (lf 4228276267)) (node (lf 193520556818512) (lf 846770197829599244) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375389) (lf 11408900138) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8781505964177399201848) (lf 11208351879)) (node (lf 11342766215) (lf 9298059816646293913624) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 122608164356138) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 8707601874500905631764) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 734173610880778264) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 9297969753449839362088) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1099009165123027054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 104464342564912) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 1144013272338382900) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 9371846814931498893376) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 7674728314962298044424) (lf 1777875) (lf 1777875)) (node (lf 1139548160517701820) (lf 846777896021721124) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2326540) (lf 7600833256674315042832) (lf 2326540) (lf 2326540)) (node (lf 532543) (lf 14161133582) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 9395634188) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 1098981674580869162) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 12348489776) (lf 1597573)) (node (lf 106113677910169) (lf 9371954874934276915216) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028272) (lf 14966587440) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852630117) (lf 8560226075896518934540) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3244397) (lf 13960183888) (lf 110511187370119)) (node (lf 31339370061833) (lf 7084324430306089467934) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906121) (lf 1098994319501459506) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 97866467393556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365063) (lf 878307491057238046) (lf 87420906365063) (lf 87420906365063)) (node (lf 130853293572238) (lf 8264952087519248678956) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092016033906830) (lf 765699906710355976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908754100) (lf 130854501482606) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 1396149973103722518) (lf 9371954909019137376334) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1810643) (lf 8707529812508821061644) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 134151425392676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 13959299120) (lf 2483134469)) (node (lf 319523) (lf 7527028270378879615000) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 122608164306980) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 846770197963816974) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3539321) (lf 134153572876356) (lf 1006739467)) (node (lf 1044928033423917192) (lf 7600923336363444011038) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 116011631607876) (lf 13893197963) (lf 13893197963)) (node (lf 1648386740300103782) (lf 9003074038853966594068) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 26939175854089) (lf 927848736896958504) (lf 26939175854089) (lf 26939175854089)) (node (lf 98968060313746) (lf 9371864818334892130348) (lf 98968060313746) (lf 98968060313746)) (node (lf 114912858316945) (lf 8560036922513145774088) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615731) (lf 747687701318516772) (lf 8389615731) (lf 8389615731))) (node (node (lf 1261038683667218452) (lf 6198790635077291409424) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543145) (lf 950367282642059272) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 6789140486433576091660) (lf 16980353229) (lf 16980353229)) (node (lf 3326223) (lf 12617826342) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3473749) (lf 129754318340146) (lf 1105927)) (node (lf 99517145063557) (lf 7600869289869380583448) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912860231) (lf 950360687585460262) (lf 6912860231) (lf 6912860231)) (node (lf 7047274537) (lf 103364831641620) (lf 7047274537) (lf 7047274537))) (node (node (lf 1140957195) (lf 878285499884830736) (lf 1140957195) (lf 1140957195)) (node (lf 26941055082509) (lf 6641602578033813061672) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1044951125180874820) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960209) (lf 93469226172458) (lf 16040960209) (lf 16040960209))) (node (node (lf 114909770817679) (lf 1135001675037114412) (lf 114909770817679) (lf 114909770817679)) (node (lf 103916265447603) (lf 9298077846437966217268) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101206673) (lf 9002839845076273135624) (lf 15101206673) (lf 15101206673)) (node (lf 1711436586065756268) (lf 855774093315014692) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 119309428007049) (lf 7600770206279531741200) (lf 119309428007049) (lf 119309428007049)) (node (lf 172631513251882) (lf 950363984375562252) (lf 172631513251882) (lf 172631513251882)) (node (lf 1013431976714764496) (lf 8707628891700623392780) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490077) (lf 8707664936990316838954) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3408225) (lf 129754720993336) (lf 1122313)) (node (lf 26940786663461) (lf 9371864807339775852568) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 116010825220144) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 765693303735009300) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 810737553325326360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 7600923341861002149928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 6051162634893771505672) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 1310768) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 9371864829330008408128) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777815) (lf 114358336749576) (lf 1777815) (lf 1777815)) (node (lf 69827243663423) (lf 9002839860469435924516) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1288081172555022350) (lf 7084360451406527102992) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8523358271) (lf 950350790772703252) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 97865930522636) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 8707746001783609655338) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 127555966140464) (lf 1597575)) (node (lf 123708011454623) (lf 6641539518842936737816) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 116011631378500) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 3211631) (lf 15839232108) (lf 92919001325701)) (node (lf 101716168335525) (lf 8264916051025648255006) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 950363987328352312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 7674674278363839266836) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 1008895937332641822) (lf 13892722831) (lf 13892722831)) (node (lf 26941055115281) (lf 7527136367765052981292) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523155985) (lf 855771899257929736) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114783987) (lf 936853186835775550) (lf 17114783987) (lf 17114783987))) (node (node (lf 188423) (lf 1008918479804039244) (lf 188423) (lf 188423)) (node (lf 3825639449) (lf 116009617580070) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 765699906978791436) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 828753594659766310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3539273) (lf 15972810800) (lf 4630814725)) (node (lf 1400995) (lf 9371702677753190219800) (lf 1400995) (lf 1400995)) (node (lf 4899512325) (lf 950373881590972452) (lf 4899512325) (lf 4899512325)) (node (lf 7449927719) (lf 846777894545326094) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 10994736873683535806474) (lf 8265042151815214858270) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 129757338894444) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718443) (lf 90170691289124) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361882121) (lf 1134999476013858856) (lf 44531361882121) (lf 44531361882121)) (node (lf 133052920774802) (lf 9371954890327439704108) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101206735) (lf 846770197561163784) (lf 15101206735) (lf 15101206735)) (node (lf 1040507) (lf 91270471270436) (lf 1040507) (lf 1040507))) (node (node (lf 88520954929301) (lf 7379382255796850196496) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 1098994316682887176) (lf 106115288703129) (lf 106115288703129)) (node (lf 1040479) (lf 9002749775282748817420) (lf 1040479) (lf 1040479)) (node (lf 3522833) (lf 801734195516145706) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 936852088934760504) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 7379562404179991855128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 950373881725190182) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 1062937482922655764) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167521805) (lf 878307490117713936) (lf 5167521805) (lf 5167521805)) (node (lf 103915460059301) (lf 8264916056523206393896) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 14161674320) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973843176) (lf 882798996190953514) (lf 15973843176) (lf 15973843176))) (node (node (lf 114909770817673) (lf 918841538447507508) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702859460787) (lf 9371873829932193398836) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728659) (lf 936852085713534984) (lf 1728659) (lf 1728659)) (node (lf 139105067180221) (lf 1098968476816900132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822186296669536392) (lf 6346436645261274316816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139101174472877) (lf 950349690858405902) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976446263456) (lf 828739301008605196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440927) (lf 8707691958588081111082) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 1098982775300456510) (lf 40133852274697)) (node (lf 31339370061863) (lf 9298167903037351002136) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532530700077023300) (lf 116011227922480) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943787) (lf 9002776801278559600660) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 900827138058944536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819194023) (lf 7527172394363048755240) (lf 12819194023) (lf 12819194023)) (node (lf 61028331806735) (lf 6789032397843495747592) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566579) (lf 11946688562) (lf 8389566579) (lf 8389566579))) (node (node (lf 3556974613) (lf 1008911876090232867) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 9298167925027583557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827015) (lf 720654015100207116) (lf 1827015) (lf 1827015)) (node (lf 14093884496544365527102) (lf 936852087592583204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357615255) (lf 7379562399781945344016) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 116011094409236) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 855787292689154060) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 129753781469226) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 1062947375842476080) (lf 90117)) (node (lf 87421577519247) (lf 9371810759746200797200) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 1071972719723921428) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 1098981672567603212) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 1071964476071067716) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1826864) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 855765297221992468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961376916589078724614) (lf 1008889885857701912) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040419471) (lf 9371864816135868874792) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 76974940848136) (lf 131405666967695) (lf 131405666967695)) (node (lf 958565) (lf 1062950677867495480) (lf 958565) (lf 958565))) (node (node (lf 99516071190675) (lf 1135012670153392192) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825623079) (lf 9371954905720602493000) (lf 3825623079) (lf 3825623079)) (node (lf 15101272265) (lf 6051198665889813790732) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443547838) (lf 12617809956) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3522881) (lf 882809985133166640) (lf 1597587)) (node (lf 864779649745617040) (lf 8264852997332330070040) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115624304800) (lf 950350791846445092) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241445) (lf 103364831592462) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261243017) (lf 3252619) (lf 127556100358206) (lf 110512261243017)) (node (lf 128104447402121) (lf 7527082316872943042590) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181279307) (lf 1071972722139840568) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 936852086518841364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706439) (lf 1144021518340046878) (lf 13892706439) (lf 13892706439)) (node (lf 1369121227708629008) (lf 7527172396562072010796) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535388905489) (lf 846766899026231304) (lf 44535388905489) (lf 44535388905489)) (node (lf 206715971502136) (lf 1044949473497514064) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10671546503) (lf 1144027568137027662) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 950349690455752712) (lf 3825541145) (lf 3825541145)) (node (lf 1728667) (lf 936836692819181580) (lf 1728667) (lf 1728667)) (node (lf 3178765) (lf 9002812839971183280166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 101167015591986) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 7600833261072361553944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 918844288368394372) (lf 1071972720797663268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 1098981672701820942) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1827004) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958119) (lf 1062939682751217700) (lf 1958119) (lf 1958119))) (node (node (lf 10035389090457605750792) (lf 878307491996762156) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 882780298319101960) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114816755) (lf 7010528450110397169700) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954912905) (lf 9371630615761105649680) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716906541208) (lf 1004392886252634124) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826975) (lf 91268860657676) (lf 1826975) (lf 1826975)) (node (lf 3473689) (lf 1044928579018031146) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 7674701319752812838968) (lf 10134560903)) (node (lf 1368103) (lf 9371810764144247308312) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1098994318696153126) (lf 1646665) (lf 1646665)) (node (lf 15638012073) (lf 6789140490831622602772) (lf 15638012073) (lf 15638012073))) (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 7527082322370501181480) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 1071986467847127148) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990771) (lf 97867272699952) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155217544) (lf 1008905279020490804) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916265447573) (lf 7600959383852160712768) (lf 103916265447573) (lf 103916265447573)) (node (lf 778263) (lf 12617580552) (lf 778263) (lf 778263)) (node (lf 1139548161054703836) (lf 8707664933691781955620) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86871821664394) (lf 9371702673355143708688) (lf 86871821664394) (lf 86871821664394)) (node (lf 138551150149804) (lf 950363984509779982) (lf 138551150149804) (lf 138551150149804)) (node (lf 843843) (lf 1044912086343614476) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 936852087995236394) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 855785088431358000) (lf 1138821)) (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 122606553661476) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 7674728317161321299980) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454791) (lf 3342697) (lf 1062963873886077008) (lf 92918464454791)) (node (lf 31338833158153) (lf 9297915704756752678942) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 950367285460631602) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726093) (lf 6789203541226405904404) (lf 15906726093) (lf 15906726093))) (node (node (lf 87420906365067) (lf 1144021517937393688) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040583311) (lf 7084360466799689891884) (lf 16040583311) (lf 16040583311)) (node (lf 8191291231262545068174) (lf 846758102933078024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461493) (lf 114361827065936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966248267922) (lf 1144021520621748288) (lf 98966248267922) (lf 98966248267922)) (node (lf 4228276247) (lf 9371954907919625748556) (lf 4228276247) (lf 4228276247)) (node (lf 1007691) (lf 6789068428839538032652) (lf 1007691) (lf 1007691)) (node (lf 3162371) (lf 127554355527716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 936856480001851440) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 6641584554839210524696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 565315) (lf 1004400584444756004) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 846766899428884494) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 114362363281476) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 9371756724247253647390) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 116011228954686) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8707718968091217477652) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 878307491728326696) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 9371846803936382615596) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 747672308155727880) (lf 114912858317001) (lf 114912858317001)) (node (lf 206715971502136) (lf 15839002732) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 31337759301641) (lf 1144037463741677664) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 828737104602660872) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 10738565132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 882808892198256678) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 12617924658) (lf 13221666949)) (node (lf 99517413531813) (lf 7084360455804573614104) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 116009617195046) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 738678309751390228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 9298167906335885885470) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 1071972722542493758) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718443) (lf 103365234393126) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 927848737165393964) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 9298059832039456702516) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 846777894142672904) (lf 15101206729) (lf 15101206729)) (node (lf 1711436586065756268) (lf 801730896981262372) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 101715631349897) (lf 7084261372214724771856) (lf 101715631349897) (lf 101715631349897)) (node (lf 8254808107) (lf 1004403881369075724) (lf 8254808107) (lf 8254808107)) (node (lf 23623114846) (lf 7010528436916257636364) (lf 23623114846) (lf 23623114846)) (node (lf 3391773) (lf 6789203553321033809962) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 104465953177656) (lf 11208417415)) (node (lf 15503532199) (lf 9371846792941266337816) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874311) (lf 14161362986) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 9002749779680795328532) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 878288798956634136) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 9371756729744811786280) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 15973638254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846332147) (lf 114359947362352) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 1144021519816441908) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 7600977398250670227520) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827033) (lf 8560172030501967134728) (lf 1827033) (lf 1827033)) (node (lf 9335178535360133824700) (lf 7010591500505180471332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 19059081228) (lf 8264916043329066860560) (lf 19059081228) (lf 19059081228)) (node (lf 4362592287) (lf 116009215361044) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 6789203536828359393292) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 12617859114) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 104466221613104) (lf 1138823)) (node (lf 123705863954585) (lf 9372080975723843518480) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047669808) (lf 116010826072120) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 9002947933666353479692) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3309933) (lf 1062977068025610344) (lf 110512261111943)) (node (lf 57728186064937) (lf 7379472335485979164702) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769540) (lf 14161428530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307900154029) (lf 846777894947979284) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956871) (lf 900827138461597726) (lf 9731956871) (lf 9731956871)) (node (lf 130854635782286) (lf 9297969755648862617644) (lf 130854635782286) (lf 130854635782286)) (node (lf 1712209) (lf 87970057420808) (lf 1712209) (lf 1712209)) (node (lf 134706416615604) (lf 134153036365940) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2080579607) (lf 1135017070347386952) (lf 2080579607) (lf 2080579607)) (node (lf 1396149972701069334) (lf 9372081009808703979598) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1810635) (lf 9002677717688710758412) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 765703199339659302) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 15570108464) (lf 4630618117)) (node (lf 352291) (lf 7600815246673852039192) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 950363985986175012) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 103363622862862) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3187075) (lf 129757942218856) (lf 2885787659)) (node (lf 1044936279962468488) (lf 8265006123018195828766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8634004080183119200394) (lf 116012436914256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1648378493627318350) (lf 129752305074196) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 44531361898505) (lf 1008898681950502947) (lf 44531361898505) (lf 44531361898505)) (node (lf 133052988022946) (lf 8265069181109560524844) (lf 133052988022946) (lf 133052988022946)) (node (lf 123709085573321) (lf 91268592222216) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389615723) (lf 6789149506826970382372) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428896601853558792) (lf 6346364587667236257808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1044951121154342920) (lf 4362543129) (lf 4362543129)) (node (lf 138553499295948) (lf 846766899294666764) (lf 138553499295948) (lf 138553499295948)) (node (lf 3375377) (lf 104464745218086) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 134152364916786) (lf 1006706695)) (node (lf 125906229469349) (lf 8264952076524132401176) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302181895) (lf 116011094556710) (lf 5302181895) (lf 5302181895)) (node (lf 7047258185) (lf 855771900063236116) (lf 7047258185) (lf 7047258185))) (node (node (lf 5167489035) (lf 878288798419763216) (lf 5167489035) (lf 5167489035)) (node (lf 59926672416805) (lf 7084324435803647606824) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 1062965523690389572) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927441) (lf 801734202898137130) (lf 16040927441) (lf 16040927441))) (node (node (lf 88520417976457) (lf 1135014320024813612) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740197) (lf 9371864822732938641460) (lf 101716973740197) (lf 101716973740197)) (node (lf 8265082710607389065360) (lf 101164197019656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 208915598835820) (lf 882795691481890852) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 6789122479188201341064) (lf 8264852992934283558928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414197357364789290) (lf 1004407179904008204) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 8302034753247350751392) (lf 9002776796880513089548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 9002812842170206535722) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133315338247) (lf 3440993) (lf 134152767569976) (lf 40133315338247)) (node (lf 31338833174565) (lf 8265069170114444247064) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 122607894986800) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 6567806583544469602324) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 878300893584719896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 8265006128515753967656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523139655) (lf 6124949611188743929864) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 828760198708920370) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677893651) (lf 918841539252813888) (lf 1677893651) (lf 1677893651)) (node (lf 134702322458773) (lf 8265069192104676802624) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728711) (lf 127552476479496) (lf 1728711) (lf 1728711)) (node (lf 1720444884832075870) (lf 101166076067876) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1288081174635470870) (lf 8264952072126085890064) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 69823350956063) (lf 116008409235476) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 846777894411108364) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 107763548586026) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 129754989428784) (lf 1204363)) (node (lf 106113677861009) (lf 7084261376612771282968) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389089) (lf 127557510103144) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 129751768203276) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3244399) (lf 15973449838) (lf 110511187370117)) (node (lf 92919941079177) (lf 9297933719155262193694) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 950367285863284792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980484301) (lf 8707691946493453205524) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605713) (lf 7600923344060025405484) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 936836692550746120) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 1044939577892864062) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 1135019269370642508) (lf 10268893331) (lf 10268893331)) (node (lf 466997) (lf 116011228192830) (lf 466997) (lf 466997)) (node (lf 2056415) (lf 87970325856268) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 103365233475622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 16375513136) (lf 9463472261)) (node (lf 1466531) (lf 6641602569237720039448) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 1044951123033391140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 101164599672846) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 9298059819944828796958) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 130856045215854) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 801730904363253796) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 810742501865848876) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 8707628889501600137224) (lf 123709085573265) (lf 123709085573265)) (node (lf 1007723) (lf 765702099828031524) (lf 1007723) (lf 1007723))) (node (node (lf 84122774184073) (lf 7526956208386795044880) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 14161084424) (lf 101716973658265) (lf 101716973658265)) (node (lf 778271) (lf 90169349013516) (lf 778271) (lf 778271)) (node (lf 3391763) (lf 828755793683021866) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 1044938479991849016) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 7527136356769936703512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 1044951123167608870) (lf 13490512007) (lf 13490512007)) (node (lf 15638257833) (lf 10738630676) (lf 15638257833) (lf 15638257833))) (node (node (lf 42334217707533) (lf 900827137522073616) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 9297933724652820332584) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1062977069569114216) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723298000) (lf 1044928582776586282) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 720655664502898824) (lf 927840490224205876) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99517816152213) (lf 9298167918430513791028) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852302357) (lf 1044938476770623496) (lf 7852302357) (lf 7852302357)) (node (lf 139104664527069) (lf 11006246948) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7969822190145161576584) (lf 6641584550441164013584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139100905971885) (lf 950350790370050062) (lf 139100905971885) (lf 139100905971885)) (node (lf 843877) (lf 103363488645132) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 9002839863767970807850) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 12752224318) (lf 40134926016521)) (node (lf 26940786663433) (lf 9371954879332323426328) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101424440460528091144) (lf 122608297689136) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16846250155) (lf 93468420816916) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 7600959370658021179432) (lf 11476983951) (lf 11476983951)) (node (lf 61028197556295) (lf 846753704886501384) (lf 61028197556295) (lf 61028197556295)) (node (lf 958579) (lf 103366442352696) (lf 958579) (lf 958579))) (node (node (lf 204821) (lf 1008911880586788928) (lf 204821) (lf 204821)) (node (lf 9002839869819446395028) (lf 9371954901322555981888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023623) (lf 846754804666581004) (lf 2023623) (lf 2023623)) (node (lf 140204578889967) (lf 1044938478649671716) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 88521357615247) (lf 7527136352371890192400) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 950363984912433172) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 882808890453426188) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 134151828045866) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 1098976173398310960) (lf 90119)) (node (lf 8191075032088930599054) (lf 9298059812248247402512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139650863194270) (lf 1098994317488193556) (lf 139650863194270) (lf 139650863194270)) (node (lf 8929278100447367282850) (lf 12617613324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209030) (lf 3211625) (lf 1098986073835339844) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 7379454321087469649950) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035269) (lf 950360688390766642) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590572) (lf 1062930883168043028) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593089371192508422) (lf 1008913529116033048) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 9298167911833444024360) (lf 12819161231) (lf 12819161231)) (node (lf 113813078204559) (lf 720654014831771656) (lf 113813078204559) (lf 113813078204559)) (node (lf 958517) (lf 12349341752) (lf 958517) (lf 958517))) (node (node (lf 99516071190661) (lf 1135012667535679552) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228325415) (lf 9372081006510169096264) (lf 4228325415) (lf 4228325415)) (node (lf 15101272217) (lf 6272559594774731063308) (lf 15101272217) (lf 15101272217)) (node (lf 1148555359906676926) (lf 8707718976887310499876) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1062953972912341040) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 9297870665461944008728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115624272032) (lf 1004393987374891044) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443613413) (lf 936836692953399310) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 129755123646526) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 7600869293167915466782) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996939) (lf 1098994319904112696) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 1062952876085444628) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892837519) (lf 774711505823563816) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381414416) (lf 7600959372857044434988) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750395921) (lf 8560027915313891016712) (lf 53331750395921) (lf 53331750395921)) (node (lf 25233883192) (lf 1098992669026058320) (lf 25233883192) (lf 25233883192))) (node (node (lf 711652314142883974) (lf 1135030262339436640) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 466985) (lf 950350789967396872) (lf 466985) (lf 466985)) (node (lf 2056395) (lf 1044923083876270092) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 846777896155938854) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 855787295239290930) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 8264916047727113371672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1098994318561935396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 12617629710) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 8265069173412979130398) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 1044951124778221630) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 1098968479770247204) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605734408) (lf 900814494413422636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 9298023803242437673012) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 1044909887320358920) (lf 15101206733) (lf 15101206733)) (node (lf 17114816747) (lf 8707628904894762926116) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715631349909) (lf 6198817656675055681552) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532782744) (lf 950350790235832332) (lf 105565532782744) (lf 105565532782744)) (node (lf 1843297) (lf 765688905688498188) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 1062942977795948586) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 8560145035292481929272) (lf 11208302727)) (node (lf 6912548903) (lf 7600959361861928157208) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453701) (lf 14161330214) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 846766899831537684) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 1135014318145765392) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 7600869298665473605672) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1099008065611399276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 101165807632432) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 1008913530995081268) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 8265042170506912530496) (lf 134702859493557) (lf 134702859493557)) (node (lf 581655) (lf 8707718961494147710984) (lf 581655) (lf 581655)) (node (lf 1139548161054703804) (lf 9002812838871671652388) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 19059081228) (lf 7084324422609508073488) (lf 19059081228) (lf 19059081228)) (node (lf 1135012671898681516) (lf 1071972719321268238) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876611) (lf 1062926485121531916) (lf 876611) (lf 876611)) (node (lf 3227941) (lf 1044938479052324906) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1044936275599491120) (lf 1204357)) (node (lf 8191210140077751713934) (lf 9298086833846011674640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 116009618112550) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 9002893890470824935436) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 3178861) (lf 1071971073140834384) (lf 110510650499207)) (node (lf 57728185999397) (lf 9371702681051725103134) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013001) (lf 1044951123972915250) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726061) (lf 846774596413046804) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 878300893987373086) (lf 9731956875) (lf 9731956875)) (node (lf 104465014505614) (lf 7379508371979579588652) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297806) (lf 8559955857719852957704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554908754148) (lf 127555966599272) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 98966046916740) (lf 918844288233209928) (lf 98966046916740) (lf 98966046916740)) (node (lf 3422871575) (lf 9372081008709192351820) (lf 3422871575) (lf 3422871575)) (node (lf 190223699656778) (lf 846758103201513484) (lf 190223699656778) (lf 190223699656778)) (node (lf 3187075) (lf 9003074047650059616292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1062957271447273520) (lf 4630585349)) (node (lf 1008911880453030032) (lf 7084306412609045069848) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 950360687451242532) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 90169483231246) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399558) (lf 3473785) (lf 127556503011396) (lf 7379454317793767399558)) (node (lf 828755251310133384) (lf 7379562407478526738462) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 104466221883454) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324303) (lf 104463537258516) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854093) (lf 900827139132686376) (lf 26939175854093) (lf 26939175854093)) (node (lf 434227) (lf 8265060173910305767468) (lf 434227) (lf 434227)) (node (lf 123709085573325) (lf 6789149491433807593480) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056315) (lf 15973220462) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 1144052856904466556) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 116011094310920) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 6272631652368769122316) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 936852087726800934) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8707718984583891894322) (lf 13221798021)) (node (lf 95119098552453) (lf 7379508360984463310872) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 122606686961702) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 765699907515662356) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 9371954882630858309662) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 1098994320306765886) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 855775199403425830) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417992841) (lf 1008900885470511148) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864341) (lf 9371846808334429126708) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 7674674271766769500168) (lf 123709085524113) (lf 123709085524113)) (node (lf 208915598884980) (lf 828752495148138532) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 119307817394313) (lf 7379409277394614468624) (lf 119307817394313) (lf 119307817394313)) (node (lf 172631513350194) (lf 116011094343692) (lf 172631513350194) (lf 172631513350194)) (node (lf 123709890896033) (lf 7231889365801174908940) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 846774597889441834) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 107764488110136) (lf 13356032135)) (node (lf 1035920284480454790) (lf 8265060162915189489688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120453641) (lf 116010422517808) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 90169885884436) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 774708756306296856) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 7379562412976084877352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 16376291444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 129753110380592) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 900825489529700416) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 8265060184905422045248) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777863) (lf 9002893888271801679880) (lf 1777863) (lf 1777863)) (node (lf 1139544861982818492) (lf 8560118002699601379364) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 19059081228) (lf 9297933711458680799248) (lf 19059081228) (lf 19059081228)) (node (lf 8523358271) (lf 950349691261059092) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 7010564465713276665868) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 8707718980185845383210) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 107764756545584) (lf 1204359)) (node (lf 106113677910161) (lf 6198817661073102192664) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926222979120) (lf 101165807951928) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315693605) (lf 114358605185036) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 3342701) (lf 15570796648) (lf 84122371432581)) (node (lf 57727649128457) (lf 7527046288075924013086) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 14966734898) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980484325) (lf 7010591491709087449108) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671497359) (lf 918841536971112478) (lf 10671497359) (lf 10671497359)) (node (lf 130854635749518) (lf 9371756731943835041836) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535523156041) (lf 828750301493657608) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 1540256) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 204823) (lf 1144024269602144328) (lf 204823) (lf 204823)) (node (lf 1515577) (lf 9372081019704308629600) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 81373255860236) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 846770199574429734) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 1099008059235991600) (lf 2483200005)) (node (lf 1351843) (lf 8264898033328603856920) (lf 1351843) (lf 1351843)) (node (lf 5167980613) (lf 1004407181514620964) (lf 5167980613) (lf 5167980613)) (node (lf 7047274567) (lf 9529851918) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3219847) (lf 134155988795496) (lf 5033271307)) (node (lf 1044936279962452104) (lf 9298023791147809767454) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 127557510332520) (lf 1679437) (lf 1679437)) (node (lf 1648386740300103758) (lf 134150351650836) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 44533509398543) (lf 1008898681950724136) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 9371873825534146887724) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14027448521) (lf 765686706665242632) (lf 14027448521) (lf 14027448521)) (node (lf 1024123) (lf 846768000416923684) (lf 1024123) (lf 1024123))) (node (node (lf 1261038683667218440) (lf 6641512492847125954576) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 1062965519663857672) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 7010501415318493364236) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 127554489745446) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 855787295641944120) (lf 2617319431)) (node (lf 99517413499013) (lf 9297969744653746339864) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912794631) (lf 950363986120392742) (lf 6912794631) (lf 6912794631)) (node (lf 7047028777) (lf 882793497827508244) (lf 7047028777) (lf 7047028777))) (node (node (lf 1140957189) (lf 810737552788455440) (lf 1140957189) (lf 1140957189)) (node (lf 59926672416781) (lf 7379472340983537303592) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 1098994320709419076) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 828755800662409258) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697043081) (lf 864790095440904244) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 8265069185507607035956) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728707) (lf 855787292420718600) (lf 1728707) (lf 1728707)) (node (lf 139105067245805) (lf 1044925280483147812) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7969714099905612644488) (lf 9297870661063897497616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557138605) (lf 1098994316951322636) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714764448) (lf 93467883945996) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 97867943788586) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133315338245) (lf 3490145) (lf 936853188714823742) (lf 40133315338245)) (node (lf 22542605918217) (lf 9298086838244058185752) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 14161510448) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 6789167512429386874900) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 864780748853870616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709974640019669132) (lf 9298023796645367906344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 6272523563778688778248) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224480056519836713138) (lf 103366039699506) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 172051) (lf 927847087293972544) (lf 172051) (lf 172051)) (node (lf 6936804533563976614036) (lf 9298086860234290741312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023635) (lf 129751499767816) (lf 2023635) (lf 2023635)) (node (lf 1720444884831944766) (lf 855787294299766820) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1288081174635470862) (lf 9297969740255699828752) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 516127) (lf 950357387842568212) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 7010591487311040937996) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 8707908131370195288106) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 130854501072944) (lf 1335435)) (node (lf 123705863905425) (lf 7379409281792660979736) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171361) (lf 130856044986478) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906709733) (lf 134149814779916) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001391241) (lf 3342703) (lf 16376103028) (lf 92919001391241)) (node (lf 128104447402149) (lf 9371720695450234617886) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 1044951124375568440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484269) (lf 9002839851673342902292) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955787) (lf 1134996726899245086) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 8265006130714777223212) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 10738532360) (lf 44535523123217) (lf 44535523123217)) (node (lf 139654554599654) (lf 12751994942) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10671562903) (lf 1144026468625399884) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 130856044576863) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 828750301762093068) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 855775192826642470) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 846777896961245234) (lf 10000343173)) (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1044957720103157796) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 855787292823371790) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 15772000427) (lf 9371846796239801221150) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 134154580099188) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958123) (lf 103365100175396) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398537) (lf 864785690750451747) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 7379562419573154644020) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 828737101985349640) (lf 14027448465) (lf 14027448465)) (node (lf 17114833147) (lf 6567806592340562624548) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929289) (lf 7600743184681767469072) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288604825) (lf 950340894631034892) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843423) (lf 6272640659568023879692) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 103365501911082) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3473751) (lf 1062952878501363768) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 7600923333064909127704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 1044957720237375526) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 6272631656766815633428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5167751181) (lf 918841536031588368) (lf 5167751181) (lf 5167751181)) (node (lf 130303739125925) (lf 9371720700947792756776) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1071984268823871592) (lf 130306960629957) (lf 130306960629957)) (node (lf 15973843152) (lf 1062942981286101034) (lf 15973843152) (lf 15973843152))) (node (node (lf 936828446616682632) (lf 927848737702264884) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573477) (lf 9371954894725486215220) (lf 134702322573477) (lf 134702322573477)) (node (lf 22817964100) (lf 1062952875280138248) (lf 22817964100) (lf 22817964100)) (node (lf 139104664527037) (lf 6789203550022498926628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7969822190145161560200) (lf 7084306408210998558736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565801316524) (lf 950357387439915022) (lf 105565801316524) (lf 105565801316524)) (node (lf 876645) (lf 855760899175481356) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 101166478721066) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 936856487249707076) (lf 40134926082057)) (node (lf 57727649128487) (lf 9372080980121890029592) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532530700077023240) (lf 127558314950704) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15772246187) (lf 801722100888240148) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270731) (lf 927848735823216664) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040419495) (lf 8265042157312772997160) (lf 16040419495) (lf 16040419495)) (node (lf 61028197556239) (lf 7674476113383164837896) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389566565) (lf 855785095008075832) (lf 8389566565) (lf 8389566565))) (node (node (lf 3556974613) (lf 1008911876090257472) (lf 3556974613) (lf 3556974613)) (node (lf 9002857884217955877012) (lf 9372081002112122585152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1630359) (lf 7674485122781442850828) (lf 1630359) (lf 1630359)) (node (lf 140204578824383) (lf 1062952877159186468) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014166282395) (lf 7600923328666862616592) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 950367283447365652) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 936852085981970444) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 828760191729549360) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 11945787440) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 8265060158517142978576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 14161182740) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8707718963693170966540) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209028) (lf 3228009) (lf 13154877508) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 7527028273677414498334) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 116011094655026) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 1098959680723877908) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961593097067841052682) (lf 1134996726496591896) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040583335) (lf 9371954888128416448552) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717199) (lf 846754804398145544) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566517) (lf 104466222415934) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1135014321366990912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325399) (lf 9298086866831360507980) (lf 4228325399) (lf 4228325399)) (node (lf 14564270233) (lf 666609713886167052) (lf 14564270233) (lf 14564270233)) (node (lf 1148553160883421374) (lf 104464611000356) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 872488965) (lf 3178821) (lf 1098982770468175920) (lf 872488965)) (node (lf 1008911880453079192) (lf 9371657641756916432920) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115490054304) (lf 122606552743972) (lf 106115490054304) (lf 106115490054304)) (node (lf 15906676933) (lf 10738581518) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 134153170223166) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 8264952079822667284510) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181295691) (lf 14161477688) (lf 7181295691) (lf 7181295691)) (node (lf 139104127393965) (lf 1098981673104474132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600770206283894702214) (lf 878300894658461736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381381648) (lf 8265042159511796252716) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750363153) (lf 8707601867903835865096) (lf 53331750363153) (lf 53331750363153)) (node (lf 206715971502136) (lf 13959954512) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 466969) (lf 950357387037261832) (lf 466969) (lf 466969)) (node (lf 1663131) (lf 1062937482385784844) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 936852088532107314) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 9297933715856727310360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 1099000915631702052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 114358739402766) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 9298086841542593069086) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 1062965523287736382) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2089199) (lf 11007164452) (lf 2089199) (lf 2089199))) (node (node (lf 79724190736521) (lf 900827139401121836) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 9371810779537410097204) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 9127198728) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144052860663513322) (lf 9002776810074652622884) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 101715094446217) (lf 6346391609265000529936) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845361676440) (lf 950357387305697292) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556818512) (lf 6789167508031340363788) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522841) (lf 1098971775351783466) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 8707718987882426777656) (lf 13355786375)) (node (lf 10847144904496058220550) (lf 8265042148516679974936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 1004403883382341674) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7010501419716539875348) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 1144021517400522768) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 8264952085320225423400) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 15839420524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1666398940121948210) (lf 12617777200) (lf 1666398940121948210) (lf 1666398940121948210))) (node (node (lf 1234013787166769171) (lf 1135006073083625524) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 101716973625493) (lf 9298059838636526469184) (lf 101716973625493) (lf 101716973625493)) (node (lf 188022797156374) (lf 104462731952136) (lf 188022797156374) (lf 188022797156374)) (node (lf 1139548161054572732) (lf 97867541135396) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2326548) (lf 7379472327789397770256) (lf 2326548) (lf 2326548)) (node (lf 1564735) (lf 1098994317085540366) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1098955282677366796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 1062952877561839658) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1062950674377408560) (lf 1335429)) (node (lf 88521357598865) (lf 9298167898639304491024) (lf 88521357598865) (lf 88521357598865)) (node (lf 175926223028280) (lf 122606956314666) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 107761535320076) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3195245) (lf 1098992670905106512) (lf 92919001325703)) (node (lf 57727112224777) (lf 6641602572536254922782) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 1062972119552196658) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 9002812830075578630164) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113809185431691) (lf 864777994168983582) (lf 113809185431691) (lf 113809185431691)) (node (lf 130854635782310) (lf 7527082324569524437036) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092566125265038) (lf 81372987424776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513980596) (lf 129754989854828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966248267908) (lf 927851487487967304) (lf 98966248267908) (lf 98966248267908)) (node (lf 1396149973103820822) (lf 9298167932724164952142) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1827037) (lf 7674512144379207122956) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 13153894448) (lf 1409392645)) (node (lf 303139) (lf 7379454317788934766616) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 116011094540324) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 846767998940528654) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399556) (lf 3506553) (lf 129755526299716) (lf 7379454317793767399556)) (node (lf 1044936279962468516) (lf 7527136360068471586846) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772278987) (lf 122608298721342) (lf 15772278987) (lf 15772278987)) (node (lf 69826438291535) (lf 7674728321559367811092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898509) (lf 918841537642201128) (lf 44531361898509) (lf 44531361898509)) (node (lf 942131) (lf 9298077842039919706156) (lf 942131) (lf 942131)) (node (lf 14027448525) (lf 846767998537875464) (lf 14027448525) (lf 14027448525)) (node (lf 8523849851) (lf 16375873652) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261021641035644936) (lf 5829855753602429288464) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3825639449) (lf 950363984107126792) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 738667307924226060) (lf 16980386013) (lf 16980386013)) (node (lf 3293455) (lf 1098981674312433702) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 104465550524466) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 7527082313574408159256) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912811079) (lf 950357389050527782) (lf 6912811079) (lf 6912811079)) (node (lf 7047274569) (lf 87970862727188) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 123158389325859) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 9372080983420424912926) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 14161526846) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960233) (lf 11141382182) (lf 16040960233) (lf 16040960233))) (node (node (lf 114908697059465) (lf 1008913530458210348) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 8265060178308352278580) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 8560117987306438590472) (lf 14027399313) (lf 14027399313)) (node (lf 208915598884972) (lf 103365099257892) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 119309428072601) (lf 7526983229984559317008) (lf 119309428072601) (lf 119309428072601)) (node (lf 172631513350186) (lf 122608164110348) (lf 172631513350186) (lf 172631513350186)) (node (lf 123709622460577) (lf 8560054939110678544396) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 7010564482205951082538) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 127555697705016) (lf 7305658333200028598407)) (node (lf 1384489) (lf 9298077831044803428376) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 122607492284464) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 846767999343181844) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 878296495538143256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763674276) (lf 7527136365566029725736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 720652915320127496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846348531) (lf 134151156957232) (lf 16846348531) (lf 16846348531))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 9298077853035035983936) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023641) (lf 107761266884616) (lf 2023641) (lf 2023641)) (node (lf 2089087) (lf 8707691955289546227748) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1004392886789505044) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 8707664920497642422284) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 104465013653546) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 114361826410544) (lf 1335431)) (node (lf 123705863954577) (lf 6346391613663047041048) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421881) (lf 14161510560) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 3162479) (lf 1099008064067895404) (lf 92918464454789)) (node (lf 57728185999369) (lf 7600833264370896437278) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 116011094704184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 7231952420594004721684) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124972175) (lf 927848736225869854) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605737) (lf 7379562415175108132908) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 103364831543304) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554908639412) (lf 882809991307231294) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 253975) (lf 927853686511222860) (lf 253975) (lf 253975)) (node (lf 3825639465) (lf 116009483362340) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 738678309214519308) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 8707628905994274553894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 15838576688) (lf 4630683653)) (node (lf 1368227) (lf 9297915701458217795608) (lf 1368227) (lf 1368227)) (node (lf 6778593349) (lf 950367284521107492) (lf 6778593349) (lf 6778593349)) (node (lf 7047274535) (lf 846774596010393614) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3375485) (lf 134156257230956) (lf 2885804043)) (node (lf 1400875) (lf 9371810767442782191646) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 129756533588076) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648386740300070990) (lf 765702107344224292) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 26939175837705) (lf 1008913530189774888) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 9298167914032467279916) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858284177) (lf 6789167505832317108232) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523833459) (lf 8560036937906308562980) (lf 8523833459) (lf 8523833459))) (node (node (lf 1261038683667202056) (lf 7084234350616960499728) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115288703145) (lf 1071972718918615048) (lf 106115288703145) (lf 106115288703145)) (node (lf 778319) (lf 8707601870102859120652) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 129753513033766) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 882808893406216248) (lf 1543626759)) (node (lf 125906229502117) (lf 9371756720948718764056) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 950367284655325222) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 936836693356052500) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3020038157) (lf 864780748316999696) (lf 3020038157) (lf 3020038157)) (node (lf 59926403915789) (lf 7527046293573482151976) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 14161576004) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723298000) (lf 103365502828586) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114909770817677) (lf 900827139937992756) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915996995749) (lf 9298086853637220974644) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990867) (lf 882808890184990728) (lf 1990867) (lf 1990867)) (node (lf 139105067245757) (lf 1062939679261065252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7969822190145161576596) (lf 9371657637358869921808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139101174472885) (lf 950340894765252622) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 801717702841729036) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 846777896424374314) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 1071961177536184382) (lf 22541666230281)) (node (lf 57727112241189) (lf 9371873814539030609944) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 14966816816) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 8707628896098669903892) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 878307490654584856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 9371810772940340330536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523106831) (lf 630578717843881992) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 855781796473192498) (lf 2007157) (lf 2007157))) (node (node (lf 1677893637) (lf 927848738507571264) (lf 1677893637) (lf 1677893637)) (node (lf 9002857885867424759972) (lf 9371873836529263165504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728663) (lf 134149546344456) (lf 1728663) (lf 1728663)) (node (lf 1720444884026638398) (lf 882808892064038948) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10551960982613777367054) (lf 9371756716550672252944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1040447) (lf 950360686377500692) (lf 1040447) (lf 1040447)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 9003074050948594499626) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 134153036005424) (lf 1597579)) (node (lf 123708011454617) (lf 7526983234382605828120) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305118368) (lf 134154579869812) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443580645) (lf 846758103335731214) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 3482023) (lf 107764890763326) (lf 110511187435657)) (node (lf 101716168335497) (lf 7084360459103108497438) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1062965522885083192) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 101165002326036) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892706443) (lf 1135014319085289502) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 9298023798844391161900) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412305) (lf 6125057697579801018376) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852597305) (lf 936856485370658884) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268893319) (lf 1008919579315667022) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 950337595827666952) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 103364831576076) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 1044926379994775590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 8707691962986127622194) (lf 11074084997)) (node (lf 29140078370853) (lf 7379472332187444281368) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 1062965521542905892) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 936852086116188174) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 15771984011) (lf 8265060166213724373022) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 1728700) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 855774099891798052) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389073414974177288) (lf 864785697394393132) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 7527136372163099492404) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 103363220209672) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980599027) (lf 6789167521225479897124) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349911) (lf 8264825971336519286800) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532881064) (lf 116009215295500) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827023) (lf 747674507178983436) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 855777391849898026) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1098981675520393272) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 8265006119719660945432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165191) (lf 1062965521677123622) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 738671705970737172) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 927848735286345744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 7084360464600666636328) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1099005866588143720) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973810384) (lf 1098971778305130538) (lf 15973810384) (lf 15973810384))) (node (node (lf 936836693155233932) (lf 1008905279020367907) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702322573461) (lf 9372080995515052818484) (lf 134702322573461) (lf 134702322573461)) (node (lf 22817570836) (lf 1071960074534895624) (lf 22817570836) (lf 22817570836)) (node (lf 139104664395965) (lf 846774597486788644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671579283) (lf 8264898028930557345808) (lf 10671579283) (lf 10671579283)) (node (lf 138551351550132) (lf 950360685974847502) (lf 138551351550132) (lf 138551351550132)) (node (lf 827459) (lf 882782497342357516) (lf 827459) (lf 827459)) (node (lf 3522847) (lf 855787294702420010) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 1044942878306795588) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 6346436652957855711262) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532530700077006856) (lf 134154579509296) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9224444023324234301610) (lf 828743699055116308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43431850270727) (lf 1008889885857439768) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819193999) (lf 9298059825442386935848) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465414) (lf 8559919828922833928200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1024117) (lf 882806692772347960) (lf 1024117) (lf 1024117))) (node (node (lf 172037) (lf 1008913531800387648) (lf 172037) (lf 172037)) (node (lf 9002857885867424645268) (lf 9298077857433082495048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023575) (lf 78074720927756) (lf 2023575) (lf 2023575)) (node (lf 140204310388927) (lf 1071960076413943844) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014166282391) (lf 8265006115321614434320) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114341567) (lf 1044951121959649300) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1044938477039058956) (lf 1990851) (lf 1990851)) (node (lf 3178801) (lf 103366038798384) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p37026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa42018f06a49f2b4c926c3a10b6a172c43a88771042492e1f4840ea47f170c9248ad924762b6c39792470b8648ec91f8adaa49316e42e5886f248f2314461924587ee490e2dc87390ee9475e1d083f10b72475a920cad90baa16542cb87830afe081a91fc8b7247b1bfc3a6523b8b5e175291cc5570b5548de29e850ea3931cbc8e452358b5a15142e8523382f2079a918c079035d48be1fb8774a45b10d478f522b8d121d043b152298c46096a0eec72f03ba4312913c5270b914896092820ca44704541165221a32e29fa90fc5cb032621e40f987df904a1f7a90ecefb1e260d2c75e521b8b5a151c2e952199156203290bc5cb03624856439921391561f02908c81b23bb23148ee41dd83ba4722907c739238948362b387bd118a215a8e2c3f1238a472a8cad1951185103640d840ca4171b1428452098b82100410385a90f05481e2e491e1a3c21f52902c7450e861812901c043030e006c07b46f58aae1d0c37a5201822e142a8ffc8210fba07d28fec0cf03d147ee43b8874a3af475c2e551f9832a06c28fbc1e723eb46743df518f8326463c0f951f3a1be06c28f8c5c1080602be3638786815b02b400480aea3df16bc3b351ed8faa231440d8410a3d71b1c3c051e982f6468a8f3c7350e9941161969044a3cb1ae435f8604a3c716d4863886f118a1f5486251df8b72477a8f0c8c510dd47762dc91dca3bf172c43788c523bb230c3ba51db83c2042c10251d9865a0f328ebc40f10ea21dc41051d582fa46aa8d6d1ad1099474e43791d1918a230a8e7c5b10d361da28e6c72f239716e41f88774a39316e41fd8774a38f1dd48e2c8c3118a206c20751c38e6a16ec0cb832d07ea0f3440988bb0fae07ca8e0c457093546fe45d88b8a37b16ec1f581f2a37722f44278560a373214c43b88bf0e9946de42691b5917620ca427c8ab109d46ce2b091b1a202431a8d7c8b9235b22ec46351ab8ac206c48d4c84d11761efa8d3c5b90e5e464c45c88bb118e1dd28d2c86f0b95468e2b091a1909e22ac3e681e6a1df1d342e590ef1171467e41090cb0fbb21dc3ee519d91761f2a8cdc725233321d443b88aea32f0fbc869840f0faa4656462881aa3271cbc3a65191a1a6463e0f3918d8faa23143e4518b83c2081a122c03904891fae04087eb11661e6a324c6490c8e1602036c2370c9201b28bbc23922ed462602180f6a30f18543435185857a18128c1c8af230321dc3e2517f817e03ba3fbc7f7116a2004192517d8fc622d44008322a2f708e405f82df058145de33980bf05c60b0244ac31f112a1f8a07cc75d0c4a1aa207ac0f5001603e28b4c23b0de245a41365173847645da2eec059045e177413385db0bc2090c8b991748bbb08bc3f587ed116622d43f087f7048617748ba51798ada15bc2e7517782d60d7c19b5175816e0ae28b9d1370fc145c611d8355066d20b6436882ca2df45343f0516d89a6138c2d5516b88b600928b4c0150671459e3f18895064145960b58330a17b08ec85e468d8d1a1812036c06d04d9441e0259106a2c7200c443c8a3110d4586202876f0d61457e46288a48f171e2c003515d825a0c7a8adc7eb11661ffc18f478f8f1e001a8acc7610eb242fa3e3d143064d112621684e10891137611a804906da0982267c4dd099e16aa3ccc7990f8d455e2d284eaa2ab19a431986850bce2234459887a8ecb1d942ca876ca2a710b422451518d0a0c848a7c895111d449611a804505ca09623c6c66b04661e323d2c7a5112b22d4400478d8166130c3c647f5846a44923c6c687111a1e343fa82b88f2f1e5c44a514d91661faa8a5c235009a18bc12f47ef911a1a1a3c9c7930fdd45263fe88818bce1e5c44051478fea1e343ff8320a28b0c848a1c7eb11661ffa8a0c7ff064544b611a912ca27f1fb489ec8b50fed1e8e89b87a2a27710b4026862f088944e6216804d0c5e111a89bc8b30fe913be028826c89d313bc2c984e88f5321b43d4482b914620aa19bc6ed066d44d611a804d0c5e0972899c8910fcb228c3f251318c2a00d4124512f8cfa032c160512d8c5a1bb419b800d04c144ae18186daa2530c0c36f487d8f2621f42f351278fea22cc446512586620ccc00685ed04c1448e119805904cd448646287d4a23f159c3ec88ab10b544761aa83c0a237015431b8266a2331bb430f870ca22f1b043025115915222ac40f45cf8b7a173c3c085a50a11444e2de85830a9a174a692c27d04e23492888c5bd0a5a12a4285510f8b7e43a2886c6f1221708ec19c46ef8b0216ac37786050e8a1c72884d0d5041a12760f08024892f12742b68496a20f10b431584488cef19dc33a85aaa20b161c0ec51038b0e076a880c87121ff22ec42650fd83c2033287dc55f21f3079487bc84f21eb22ac3e650f383ca1724878c7cb21df22ec43850ed8942131a2b1c5630ee943ae2df8457095214ac28550e988ae143a873c5bd0a7e16b42e850e589521392871cd2b1a7a0a046a250e1836a437e3ea88c50f7943762dd873903ea436e3ba81dd8fba21dc46541d383ba15c40e950d981920b0286bc66b0d0943560d081df0419434e2dd90caa1a30cb41c750cf81461262866c3a70e49432e1f790c4a1930eec0ec50c78b6a172a862c19703e5430e29284c6a18316d429285c6a17f02f406085aaa17b05ac19a50bb845e091285cc04301e1) (ReplayFast.packedGroup 6 0x111a97ec73d0b864bee2018784a5f3170c36281170f0215ec91b52f7841e067497ac5c30b2e100c10352f3a55a20c2874c5c321d1489628985c3127e250c290851b16322c6c34d81170952081428584eb03be078422f91a581d20092874c12521d1230e87188c31639438e2e185af0b0a084c2ea48c38e7216e40ce8339244a4bf48d28395075a2c2c87189e50b9621bc46288c30ee61aac97d85cb10e622ac41a887510ee22bc43888bb107a21bc4628863075a2c2c1ca819d25e640cc2c687210daa4bdc37b807100f60a2c3b28b171eb60db488250e38e7216e40ce85c3041e4bd43ba88c3118a21bc2e3851321c5469639c85b9234a231446187750ee64bd435589e50b9621c443a88bb10ee1f2c45787290c9a195458b92f90a82499c58c52f993ca4be436b51a58b72469297ec7390b720ce42e5886f10e221d443988c5117621dc4558863118620f445788350eea1dcc35592f30e520a4497a89e525f6163497bc49f25ee2c5c2a085351632128458d52fb93ca1b7497cc69b163203d406c85251c294bde2e18527253a11f458d844b024a144297ac19d041e4bc2979c64d0caa1b7c36c8b170a261504340854f0a6a2c644f28b1b256b036425084c8a1c7438c2c38b17256a146c2d48b1b022e0812871c513033a24fc4a181db21c6027c2d492b4a5e3170c1f381150415489639c85b90b86165c2d88b190b9621bc4628863118616343ba84a107ce489458d52ef8b7a17542e8855104454bb60bd91aaa33f01ec0a247b5a33a2072209d19f0825050e94e8143106a22ac3da51ff863a04048ff840aa54b28f495283b5257a1f1694a87c4a5d7113423e52e98ba20874957c9e50a2616ec53f85390a8a4b9c58b8b1b163220c4080844d0942231495752e794fe14e458b929d16354b9611a8376a5c706040f352e18b6210d458c52bf86ee4afc1bc52df8302468a96ed21907211e56003886d0f29487e2dd921ea5b7187430252d9832606c296bc09f25ab153c0b052d3819e0572928c3e724a14b4603b81b4a59f27bc06c8b30a18b16ec1fd90c4a59b0e9439252c582e21582796cb1901ea03642928da2984316ec9624771984216ec32a807b244e149c4378873118a22ac3ea8863106a4a7423e8b1b089615940f881f301f60f9c95186c91642144424f8f2d0ee21632965c5b11632036429285c9259321c4963c8bb0f9607a2962d0c525870f9c95152c18caa4aea95fc04904b94af60c983b515ad4aee1d28728a5730efc0e952b782e2033c0f2524f8b76064c1da924ea56b2c5c28d852116362c6434d84a909ca1d8c31586e10dba1b04332520b88ae482a959c587013e058c0b080bb01ee011c0218495256315f40ea485390ee214a54bca910b7a0ce42c285d50ba208744e3831d0a2629fc29c854515262a5c54a807b253a036441c81450f7320943dc52af90821402956c8c510814aae03b807b147d4aa685f92a7807603ba952c5af0caa29fc58b52a38b824942950c54109d14a7e0c087050ac14a7632a807b089a147423e529b87e2103a94cc5b10d361d8a94bc5b10ec54a5643b88af0e514a4e0b881e6a1c706742e1820f040a076c0eb810b25250a5e7cf829721c54a4e0c1925ea21f14d48875291a1be07ca947c17b03cd4a363929273a4e622e2945d1f503614a261fc90db8b72436a87ac0d90f8243d40f2528782f64a1637f92838ac24a069308724a4ff05ec935527d81b2079293dc6f70ec949e68638705233549de3e481e8a4eb060438291a2a4e722ec45352718fa221dc45f526f82f6064c8d5526d8e6a1c043a650dba1b607ca910c5c1244149ae37f8560a4d31bfc8f451c787da471a8cad1950821499e06c81e8a4cb027c88152638b7a1b2a930d0ff114d497e04a8089004943be2da90ee90170e3c1e6880b102722ec409525d886a1572404c8c51011457e8af8808a4b747444525255889a2b6646288570acd2b4e38c871b0c0929fe2de854b0b061742411c8251045211644f884494531a6c2a484ea86730ce4569925514fe48fc56c821f24ae28a292cc17b0dfe46aa92bc3a7245f065c2dd922ea4ab08641088ad91452494e2da8195074e493e0bd9216a4431cf43c14add80f206d2569cad30742488419c924f15b2084c1e28ad307420fa4907906b08062b724ecc5b513b14946363878493b3172c43a887710420e842074339867229fc2dd819713b248fc56c858514520e9c917c17b036248bc3de4ad782f606c24ecd23f15b216f42ea89250b5a276456b924181ea03646d541dd8b760fec0ee523f8b76172c437922f918a1f541fa90c4a1a30ee40e94c158952142256dc39b21a12b561eb83b9084d2b461d09196924b16f42a885d886730ce42b78571124a2b642c1858515aa28a40ca83a702f606c48d587bd0f7e1bdc37f8705118a22ec56d8ad1118621342d7855f182a0f5c904876715ba1cb42dc922e982b28a40ca83a703621f1443b88af0f7a231442b83c5182a159c2338728924b15c42b7924f2492482456e46cb8aa2175a19cc5c3247e2b749288401248248fc56e84010b8624942da85cb10e221cc45d88ab0f961f0419c85a9040e08240c8819d022a28a44ec81e9074e06d409b8ef086733c742e187830f0a15fc38c86cb040e462c16081df1dc20ce41e48ef8a4a348fc56e85c315a6493c56c923b07c2)) (q (ReplayFast.packedGroup 6 0x50c9438b1ea55f1bfc93f919ba4c21c9a461c10b02220092431c33910c616142c38b1d162e19544614863a3364af42e08143163e24fc4a18339255e16542d68b1907c21cd443185d9043a279407a80d91bfa4c0c28c92ff1635218e2a885390a96279458d8b170b6e128494e858d1062231443153039632250c58b8655086a148c7088e0b0c4211028cdd19b1639230e46190c6a3370ce40a19303163d172e2da919b0b954c162a7809f03aa15f424d53038b6a1bfc2e5887590ea21dc45792cca5fb1cd487747c5876a01f432a87c503694af695e8b20a5f7084c0eb52c3895216b429684e4a57b0ce41d2814311722c7a957c5bd0baa1744109821d255e2a4245cc72f0dfe1c9445388bb11721d32948c8a70e4149462dd819303e548a611a9228a3ff05c40eb51eb8e821cfc30251d78b2e16a43b54835915620d22e7c17b03ce43dc2af440d8d2a47fa0a1c5cf0672050c2b5856f081a1cf48f551c78f6a102a4f4c73d0b62471a206c40d0b06161c4f450cb82f6345643c81e70fa720943e9440d881a0ec49078a49165601f4593c17b101b47dc0db440d8b0a345440641438b9e0ce40a183b1164e432c8eb92e70819475e8eb90cb904227a61d889e9076216d42e5920f10e229243e5c8bb0f964a3a593c3390b9e050c1d890cb2522475c9288b271532291403e8193036a437c8de52919a2a2034928c5af25dd432e97390caa1d316bc36550cb8672173c0a18d150b860ec440685af0ba21b2c2a280ad01ea483c5248b2b13de4b3c03e831d19ed203695e8b268287173c19c8143101a43a48eb83b1081b208454c83eb0b76253c4a6873d0b821b1c3c087190e36494486589eb0faa231418e840ca4a3153c36f86dd0cbe47fe3448604a3af16d492850e98b9e050c973880c96670674107809f03a920364068338964b1b24874480d901a20862d78a7e901b0ec440689e9076216d42e5887510ee20848eb840f07d62a7254bc6ab0c9a1b7a406c3b1101a27a69078b38901b0ec42da85cb10ea21dc4108415063a20348eb89ee901b083c04f854f082704540b041438b9e0ce494881430b82104c59385af2476174487183b1043a14e454989e7164a16ec1f591fe8827050c2e085cf06722ccc2d7923b0ba2438c10e8539152e16ec28983b10caa4b0c209831d13d2113486981970faa1f6446288ab1062203423e827b07214b0e39e92c2a5f31cf47964b3382861cf419c85cf25220ec49738a990b760fac86981970faa1f6446288ab1036216c205831d13d64b2c599844d0acd4b9e39e91d8a38f1a6c8e7876307ba2cd6384870b23c9050e19c85cf2522050c59583b1241d050e19c85cf257a16f42d785d121c6144c2a88539152e16ec1d881430e72471a0a1c9ef166a0c740808142a57b2ce432a83b10e720fb4952c72923ba229294ac5bd24754a462da8d1524a3170439e83b10b9621d443b882124a2103a8ecc5c10d8e4bea796c5c123d5345668a91d7165534562da83b10b96195494a4baba48e1ef242bc69b0ec9213639c83f723b120de79689e48f87083c0ce85c3022a05841028089012a077c24e47c1841e06742e181170a7a08142d386c90a191dc60ce85c30b2e045410245cf86721dc43e08b1d0b5e16f451e83b514fe2c5c03e884d16424a9454886cb078a2794056819517562b5c68a87bd0f86231444f8857106e159c973929d0896174458d856f0d8a173a426c3390ee21f0458e85af147a16e439c884d0d962a4495e819307f24a42426ca3d067229fc58b807d076a279442692e70a7215144188b1b16324ba646284a1249f218c2c6484d82f606dc3de87bf118a22ec43187cb109a16340f2855f093e033c06c843309ce2c62365c5bd042e1b2a3e0ca3d076a492459087c1249e2a4294ad29510e91f0639e85b5032a2b5c3e088ab10e617249748b190a4a145c4f292f916354ba62d8869b240f1d8c420c6f723d11dc64208a9106721dc458e85bd0b5e161497485d4828701ec0a1477195224804590873d0b8a16ec49f894325fa08a44f28771162e4bfc58d851f240e308297fc5c10d8a115c29a87810a1212bc569865f0dbd4bf639e85c1152216ec49f894325962c6c61087d5118a21bc2e485170a362c6458b85b10d36473c04f876307ba1c24385836506e24794882857f0f01308639e8c20a597170436287810af6046491b52018e720fe48ef48419082438c58e45378b86115c29b9200918721d443b88af257521064618b210e7a0ce41d285b50b8624fc4a1884113ca4b2c97e8b1725fe2c6c28f85c910e221d445d88770f9622bc9338b190d36473c3b183dd0dee1c24385872723ca1934980c5410dad4bfe362853521d14bf62da873d127e250c32a922710ea21cc43b88ab115e20d4393929d0dee2c6c91587630d8a1a545698780a59727942da92caa5ef193439352258caa01ec21a847e90831cf40ce820f25ee21042c3809f03b607541df836b06c61d9a420c73d25f22c6c97b820f067216d40ce85c3162e1954912844d25fa152458c84a125fe2314420850101f6100c10552ff906210d423c52fd8e7a4be458d8339074a4bfc39e92f916362c5c22683390caa4bf435584ff10822314452883110761c9c23e86f700e21d8c340869b1632058c06784c8a5ff250c24f84a116321a6c27584e5239e1d8c07483dd0e16) (q (ReplayFast.packedGroup 6 0x4cdc0d48513147a085c5488193221a208458b817b222e44c2886d337042e2a448868b1ea40f4cdc0d485130b5a175c99b85ad0352144c4318a3d127e250c10b8a91221a2c7c34d86e10cc2196c8f59206a21b06a42898a3d032649fc98e9339109601c4890910d10494d2608c850ca67305ec87c927ea66f06a42898863163a4cdc58c85210a2e2c5c58d80a126724d0e08c8160a67306a458e93371632148458b851310c6028433184970a2e2c6c1138537022e12c40ae804701ed4cde58e81a90a2628f49a18b170a362c6c2549349267201c499b8b1f0d3616c42758147268d4cde254817b266d4d2e07d81171522064c412533982c203ec08b8a9103264ce29a4c1a9163a4d0c58b851b163612a42898227022e4d1e364850ca68b1cbc3a5534390c62c740d48513147a028433184970866431c43890ff268305ec2af533f8dfe431c99ed1010ab94cee3ac85aaa673431c437912110494cde99b80fb022e2a440c981af21be209299bc50d0d561b14590872f218e21bc8e88772a36346c42af44c5886a157c26292bd907e2142930c55f249f43fc68dc8710b9106a60d485511a353c9621a92bd0abd3c0642f88ca9a3728f40ca8d1b147a2c742e4887324263b061d381b09caf068401246538e5e1dd20d5c5a70a2106a651e83a70356218c0d48ec10ca51c5e930855c8ca73c043298e570e2e3c8e2d785d69dd712a42844ec19a3606ac0d48f011cae1c5c88b90e915211c5e58f86ff1e4a0dac388c7170bda1c4268dc17b147906a658e8d1b035228f492781b69a3706a40d588630ca704a41378f011a360aac15280a11e463b047758b170ca600d4209c895217506a60d58b1d035201c40b180cf116506a603881ab0352104c54841a9835628f40d48071163a172499ac86f2242058407d8824a66706840b75331a36e11ea0d5ca3d074e06ac2a89330a23705ec56b843522354cc651e8b1d032a4cbe2e4887324262b5a996c79510c906ae51e83a703562c9c51e41ab8356085c5489117947a064c038817b222e4cae1d38ad6a653188422241ab947a2c742e48873242621c487f886f0b6a01c4431817b0abe10cc99481ab15b211a458b8663092d4ca651e819515ad4c760bd927f235206ba982c0bf01ed445e3de87bf2242467488b52d38cf20b0294dc04d0c5e0982927d213246f21cc2e444ff89fe2c6a913c6c5242f1cf43c0520b894213fa8c7c04b08891e9e3d380dea2eb12a42855131886a06bc88dd1a90abd445e41281e5221b03ec96951098c421102879c25304a2454a3d3c0070f4d43761d1931c83e316dc0f84d258ce2445a462c5b5242d22ee2dd918e89df08dc27748b58b864422459c5b521e522ae2c3930491530e8494d478d859e1e32451c01b221922861fc90dc913f14d4905489d8b7e48da44bc5b5244d091630d8244911f08c48ba488b84f6349243fc283223521de117913083eb16ec0fa42678462099a15cc233057110ee215843a848708bc1214249845e0922280c5b70a011dd62dc8774904b16ec0f841f78b7607da3b9c5b90ee51de62dc877889ff16dc27f4247845e091a120c22f0481205e412881690bf21dc42f47bb90ee1eea3e8c8770fa1001e45180068f3b228c3ce478f916a1e3a414c8b510511f8e45a87e290f722d4447483f913e20fa3dbc89f0f6d1b9e45586e690b322ac42c486d915622a242ec8bb10b9059e45d8166907b22ec41e486b918a493a408c8c51021206640c889c90d32064445484990322122417c819105d1ebe43687ae8f3f21b43cf45e79166179a3c5c8b30f15219e45988968f5722cc3d546e791421b9a2f3c87b0bcd219643f85e68b1b21ac2c6486190ce163242fc8690b192176432858c8acf21742b3485b90c2159a42cc85b0acd1eee42f85668f2321642b341678f76059a003c791000d4a2639c9288a64f065c0f9c5bb03e517262da85c8a64b067410347778b721dda90dc5bd24352cce2c38b32964b14d459253238e7a4a8a8c5c5c3231548ee1109262a2cb08ec8b251698b8248ea323c64722d10cde11d8336a25b0d748964261846a098212fc23504bd11062168440888f10b422350d9847243620b7c55902dd096e11a825a84bb08d412e4259846a0962136c23704d9175e2de85d68bab16f42ea45d38b7a174a2e8c5bd0ba112ce21884b2888710b42214445885a1112285c5bf0a1517662de85d888c310bc23042c184720b02286c5bf0a1914262df85088a1f16fc28745118b7e14423c4c5c10f111e062e087808f0b17043c2433584760cd2198c23b06610cce11d83328417170c10542058b860812103c5c3040d08262e182088f0717043c147878b821e1a983c583260d1bd638c86f4a25f08e489750e78b06439a86ac5c321a948962919224a6430464888531f8016049a106c5c3041902be2e083e7015d4c760ca85c78b6a06d490a85c6a63712a42755319a4b61c9298bc03b01494c560ca8390a6271a2456953118c7e19923b6c6950e161db2987c34d069e3da2986d1db15214c2e40987d6a3b7170c8ed53098d0213a28ddc70723751f563ea88c524ed4c1e2de85ad0a7e174a981c70725bd4bfe42988bea46b16f491a51b5889a43b423d91b51079305623e847f0896113421a877316362c64355852f182946ee3a6818123754af68db847890c70ce44318a3d076a) (ReplayFast.packedGroup 6 0x46c090802480e720dc58b8b1d035201cc03a8b190a4210d42e4887110e643fc43688350aba1c1458584a503a601c423f86550e3e0ce404c84431dfd01d621b8073106e2c5c58e81a90d3616c403a85130a4e146c4f28b1b0952193c2758047088e18843178863013a0ac436d830902c101d621b85b10d3601cc41b8b17163a06a44a0893d0b9221bc438887310f24ab48e890ff10da20d43dc84ff0aba158421984390c9e2c6c226856503a601c403a847d13ca19540ba80fd019e13b424f811d0a02040454844ff963a1724439883510da21bc8e89121086e1a6c3a48073106e2c5c2da81a9128224fc49e89430e061c1437d8b0b094a074c038936103ae15ac2b789e916421ce43b98c1522aa1c7c78144a583520eec96083388947045c0b0444f8a5e12a49a34075a4f206a2039c837162e2c74863886f10e221cc43c92ad23a2467487f87b909fe2794293843700e601d42b0822910da10cc970843516321a6c3278b1b089a20d494e8439128224f40ba811d09da033c07e84750e4104760d4819d093e169c791850080eb156c0f34073963a20dc58b90c710e243fc439883509fe27942938437107a250449e855f0aba1c0c37d873108fe11e403a8073089611342278b1b023a2c640ba80d921861294251932c823b1a6c2d8852f0952193c114850b09d6011c08e4731963a20dc58b90c710e243fc27f89e50aba1c1458581a90caa1c7c19c83bb0e622c6407a80d91bed1cc658e8837162e431c437887121fe21cc41a84ff13ca149c21b855d0e0a2c2c0d4865506720eec38f869b0b6208a4398847b0896113458d852f0952193c6a6850b09d6010408e47318b6a06a449f894300e211bc56c819103b215bc4f492491641193e29790e4886f2c7441b8b17218e21cc4368871237e250449e8b1f0dfe4c3499f84370e42193c87787530e621ccc2f387eea2eb19543904565872a1c9227fd0c710e243fc58b81a9041e2a44431809d27462c7c94f8b0b0776367427f85130a36148458d8b1909521a6c2d884eb0292142a27fd0c710e243fc94f8b0b163e218c439883510de448458b84ff22ea2c6421a84790aca11344128b1b01f64cde364889ca2eb431c439883510da21bc890869b0a9245d423c843309d2033c99b88b2a2eb15942268825163603ec8ba44ff83520eec58f809d10e243fc43792ad162e193415a825104a6111c27f8b19086a157438f906c89ff19340d4809d0d3615242d884e50db635c424f84a90d5611bc27f53a383520274863887310da1bfc986933f16321524390847108ea35c29cec26900dd49e604e8862a49f47842e451b1813a074a6d2c5c30af615cc3c481fd0b5536762b6857d03b120de58e81a910c6198c93c924f02e246c458c88370a26153c2e489e501ea21c406c8da521fe158494f871f16160eec6ce4837a22e20da927c6630352028c2c381d303aa0eec2be8b0b09364a7c289924ea4f3218c33181a901462c749ce927902e207148d88b192742279406c852511654e86331854f092e0ad4025939f8c5e454a8d8c6630352028c2a08497086646c293cc1a9014649e4882539d8b0e15f40ce849b0a9e08a293cc1a9072a0eec93c8b0aa7370dd488c837ea73306740ed53878aca14029bfc25100494d860d4819d152233f61fa9326947b193439041a9947a06a44f28cfd270e4d8458f85af10422c5c2eb80790a264dfa9cbc5830a9617629cac57b0a214e1e58e8cfd035227949c393950a26149c28f8837162e2c6c34d85b121d612a427584e5017610fc0775395947a432e86585c8a727484c995c19526554e1e51e817b163a2c7c9c385c910e24e4687f926aa71f1a6c2a084e50b4a1daa9c6c3f924a14e2e0238444a71316e40ca87bb11961dca9c3c5130352279429385250a3e2c5c58c8b1b08ae12a49c2c6c90a114e0e05d80f2a70315fc103537b8dee157267ec1a913ca28f467e851326f62c5c03c822d26ff151429c8b191636036421a91b4a6fb1694276537b99fa06a42a5822c81ff010405340fd827e051407f80fd06421e54402537989924dde41f87cea6eb01840535373814e00540c35371908a1f6a9b7d1eb0b554d8e26d80f2a58b1bdc962534d875e1c9267ec1a913ca28f49a6936310424dbc58c80f502f6036467e536f83524d349b185af147a27944108b1700f21a6c0bd8195074e481c8d587bf0dee43fc3b1855f0b4a10cc27249e98e7a27a43c0536d8b4a13ac9b5c4e5008e111a9b4c04301dd4d9e8d481b6a6cb12ac3024e0ba53e1c149404d8fa242431267ecb190352279451e8b1700f2148c21a8cfd1b1e382c01e8442a6c72c7c9b0d2691479047608e80eea6bf1cbc37f91b924fd4d76319935b8cd2182432b868710f622129acc72f0ee54d5e24d8497089610cc3c890ff0ab9460e903918326394d5601e80a6a6a700ec27353518bea1c329a7c47f236f46dc2ae41f18fb207c29a6c1a904594d2e00980a6a66f156c3904677886613a2283c6770a0e12ca98ec3a70e513c8e07d8f2304194c3621a933ea40f06541d381b4a2631134280510d8082110a791c403248a2c820d4c1a90a264cdc8868f23240e2c640d488630a26443451e8b1f222e2c5c28a8b1b24fe212c890934b02c2057c0388097263a03dc0c881932619445e050866302c6058424b8047017603da886d2071632)))) (q (q (ReplayFast.packedGroup 6 0x5ec8f9543fa8b650faa2ec84d1026231c922545b830251661ca9400a8af14ec2eb545587fa514e08a820aa89f513c2ea856f0ae24822a28c7bb0e51513e2cb859508024e042008782a8930ff4105543fa86650fca24527b8d3a0f6493d52558b6e4952a24d3f1272e0ef41db8395149a293c21a94490b5e2954a26c6ff2501512e36386d8a8934e5c52693f1149e10d42eb923b27e6144c4da8a5101b2113487684a1236a20ec956850102623bc29f8c5ad27e1511e2c194458a9a1762a21c6ff1e5d51068cd8560a87f05ec72d543d832a4bb2a1dc69d0ec950e62a385d6a16310d437f90b0a86f10d4790542f889a447a940d2810ab91c1e0cb942e82fb05f438354358fba203a883c435220d50ce1de83b7031550c638092fca85f0fd456d542d87fe108a8dcc6ff23721582a15c6830e9d50a6331854f092d509e2b885d4a4db1c0493654258d3a0bdaa10c3f51555506ea0d942528423ef2a12c2c505a23722a11c7690eca1cfc38954218596376aa0dcf4f28363d02a0fc2c505a63f9aa0ec2cd2035506e1638db2a83317d438954178092505631682609def0fd477b54138ac2212c42a90ff15b21e6445381b308de1c9aa08c69d05dd47ce0c991f324a1503e02591528b8f01e42e3448b91924912240c48b09021602a06c6410c7e1602a05c50b06161422a04c62d0e25501e41e84c8a7ab187c9ea5405a13a412c1a28f82a3bb47742e454038c520ba413054018e0a4a0a9ffc4350abd4ff697f9192a7f71c144fa53198e5e4c643ba53f98e4a46668cc85c8a7ef040468253f5886a43929f9c5390bad4fc62a285d6a51b160c2ea525ba4b64912936d28d24d944f689e880097572eac99553eda7da229c9f7c6ff0e494fb68df8e218dfe479a682cd791a0a04dc71053bfa77e124a9f3c70b0ec94db63cb8686a24f19ac3088687224e0ae2476c17927891bd603986f504324f7c50b93ed148e4f9c4768a489a4b20842d785450d364db48e74a4381b223be21a8e0e91db208451f85af0b7623bc4768197218a1f5c3ec90ff10b2112c2268a430a724a7c51d83d70eda349437b855d086610d4520864f8d36193a692c7670eca169439f8d24a7cf16bc10c8a170e7a4f9c37b87050ece0f5c51d51af8e5e0fe48f391af0ee94fb637f93e703ba29229f3c1970b7633f43eb87d921fe21b442c855d089610cc9f38a3f0b06152c249864d0cc61c9c1d28338a7cf112c22684351486290429c93a58d8a3baa596c6ab0db11bd603993e70dea2cb452251dda3ba21ba596cb2d24922922596cb2d07ae49d451d4b2d91da23bc39e91cf14824e9438c87730eca2cb436291e514861c2c28b8a3b0b924406880929e965b1e142008a170dba144c9d746f5a7ce2cb437a418f8b621a6c272418b831e00340c54b2d82f601cc9298195074e4cac8d587bd0f7e1bdc3829121233a2c4486283d715321d9410a869b13d649f45964d259a4a14229e7c17b11891bd69f3807302f6494c4a7894d167206541d3932b0e7a46ac3de86f70e0a202458883d70eca1a543b992210f020f9c8f2838f06561bd2383c1950e0e4f3a9f3d3e7148a291c9f5c6ff25f94fa62a4815ca7cf06541d3817b250a231459b53e5a3ce46fc3eb53e38016029a9f0c86b0f914f7e0bd93dda3ee4caa9edd32b21bf437c86253aba7561f229ecc04501dd4f5e0628024a7ab18743b253d3824a14428ddc72f23754f4629c86c90dbd4f3e1cc91aaa79b14e428453cb8b2617429e4c52521b94f1e29786dca78b0e640d852d1876a4b429e1c8090f794f06297850ca77f01048a953bd886216aa9ddc6ff21dd4ee6316870ca76f0edc15953b58d8e1e1a9d9c6730d514ec63628508a3c3478486353afa49e33f29d6c3ff0d9a1e1a9d5d12119f94ea631e861f0c094e9e1fa886f22424c9a9d2c3ff24414e8e022826090cb2194863538790da43329b0c6250e254c7e31286718ce21812432d199219920b6432882d08754c4e080813ea5c3040441252bd905610ea93cc2872021437603b90dca4c320bc3f44b19a05e156c74449e58c4e1112431c4610b0106a6388909c80e701cc43181a90b0a17642a8807310c606a42c285d50b5a2c6492089e4a41706047545155832e4a22883c55d257a132a872d0ed257a157258fcb1f0ab9430e435883a9e471cd44354d9d8b5a15142e9411b83c2046c1024d4d8ac22c7e87f92909637060475347bb8f7622ba58bc85911912c2e3e49121255a2a469c3882490c701cc43185af0352084c548821d13ca16144108b17246a174458c80f50a72036421a8b1b1c1e04042218d7f00124c7a431cb1f161635340d4807310c608744f28585246a2c6407a80d91e46028c2a586630b0a3bfc24b91071b393c8e58c8b17086a383c781c62b08813bfe331854b0935205e1e688171181389637f91a29a9b2c7c37f81a900e608744f28585246a2c6407a8d1581b23872585c1a910c60eec9818b0a91631f7c4584c15a1e2431a590c19f01512c760808e2493d3188415a4943817603ba4a0c39b0e5524fe22b8508927b0e6c39248378dee1c823f7d1fb0b911dce34a93128e6715bc2bf81d48e631a6c2a486e08acb011c22144ff8afe075a252c5a709d507d608081f488ff113490544398a4210d49304437888e189c275407380e605c458e811d9a2a431a07ec20d00eb) (q (ReplayFast.packedGroup 6 0x1e9619187a501bd450e31b882f8646450c13345db8bb6178434347a1810220bc3d054f981660ae2a30c3fd28c123160bc83ab118953de39a83f5264e1f5c8ce8813237e07a41e782cf0ea1486e2c2821d243553d62c2821f03ad518610a9460a9e700ec0a394929e970d2419f8f4aa9e31b0422e8508a6df16c49b754ef891218840208446a627146498954ed8ac243dc93e54eb813e22ac0ea865f0afa454c24a54e98a361722061c16901860092a73cddb1e9e0b5c80d54e5808218842448444a9430b6c02280f6a847189c31587649a571484a114d1f9a560a2413e82951a3d34aea50828f04ee34aaa71d4e320415286a508d20a9c73e0c1688e04a9c318b41b48712a9bf003407854dd9fca3dec16290188d4316c43508768a9b70dfc0b5910aa9b3083411254d78016006c0c454d5801200540c454d384ee09f47a754d1803e004407b54cf807e5336314825ca9970edc21054c98422081a8ccd1990e4d051606c8144a98f14b42e854c5843e4a52a61c62d04b553060228258a97f04441e1503f817e4b4a7aec67922f537ae16282c9058e3d7481f81b11bd552f68148381200d52ee85f9368a973401c8088341067e0cf481d8e89282e3d6a68dd19d1a3552de11a82391e913e367a38f8d05923d62a5ac3451d6952ce7ad8dbb05aa3e3aa58c3c91dc152be782833d1d8d52b67ee833d1e9152ae8978679295343642d554a79e920d141698ffb0eba3fe27f7cfef214b40a416282c9058e3e1c85281b11c1152968cc8728a94702640478024a9430a0c7984f6387ea413a745ce8b2942400c1628f62a9430b241668f4a9d1f006c0c64e8b9fa23ee41698f3c9cc33a2c7478f65069a3982747c34b06923a3a745d0411d160d3c7ae549f8c52096aa4ec0430319526e06e81ea8c7f18fc38e54998ade47c2a4bc7850f0e1c6c9025495808e524e05d80f0a92302fc078548f8aa6140e37085030db1523611b82350561522e36386dea913105c9915407a80e21c2a43c65b0d861b7aa42c7d90b76113442c54838c4a1c3aa40c1310a0151f62a78663093551e6135864aa8b745545ae5455801203c2a19c4b10049500e287850d0afa169c106446b88d62b62461d47111861276a38820b0412068c24e52f795a61e1a88bc10d0226009204bc097011600920d8c04528050446a2d81b1076e4bdc1ca911702224a1c5ad45c78a4e171a97bd479222d48de0508160a357195c43487e8a22f0edc088945b03620ef41ca8a5314aa1bfc2e54857842a5152088c3b7077a516c42b81b114a6044497384a3a492295a088c3b7077a516c0d8885714a6044450c91ab2492105c9918a5682230edc1de945b10ae06c4529839525ee286410a8111149e48dca199117149a10d425185212846025c528844328d714f485544a3a8fa508c528853d0945445e2a7946b222d51f6289851702c2045c5285433842a0ef41db80cf01ba28ec1ec9425022a0a940ad5423886a43b441e8d1aa46f0ef4a2d8857076e0e540d88a5325ee28640888a4f0c9a19843318a4d0882148421a94230a7a29442268479106a48daa11c2151e3d044610a945b077a0edc42b88f311e216c434d87310a920aac330816302c2508c07180e90222105ca388024a5ef492467e8a570fb2448439e886d10de1724a198a4f25321cc437b92f6a867144c28b852114a2293436292b58cc61b7a8d5c9b5249233f452b91210e7a21bc8e785c90a4a293a5aac73923b9215ea2d83b7036251e45aa8857154d2d561ca922e90af06c4a2d83b728f205ec0ca9433072a51f4a4092e716ba16e456c948313e64cac8d587bf0dee467441e90ff0abe215c5a48663164a2d5495a86e10eca150420e8b4f03da130c72c52b58d021a6c5a785192569215e0d8945b076e51e41ca817b032a46ac37b94331cb6446c20e8857169d520e22583fd2852085408a8b49041211342d38b550d921442a40c7bd15ad51fe2d284e4a8fb05ec0ca83950866157c42a879915ad51ee27285a525311eb637b886489ef06542da817b26561ef43df921322422b648ce90ff10e620940f2855f0b9213dc02d80b1006604bc23284bf020a10ec41487aca8f306541ca93cea8ef17e43895429814250a2a3ac41b1e2951ce20e904aa8e3077c0d08206a4c3498421d546f8a9e058a999c1df266551b639292730ea551ae34e86e0a203440486354698b621a9c3b4546790aa1e6499554658cae0204444c79f11114a2e0bc928aa8c7077c2d5528ba51648caa1fc03b01e106c61ca8e0b03612c6e3828b1aa86b06543ed53cd8d3a1da277fd0c50e0e1f5a6fcc0d91bf123b60cb87db91da1efc383d0ff253d13ee383943519f906c61db83bd287e106c1108219036228644da84fb032e33f42dd87d90fb621643db844b279a2944080844d149a439c2c18eff149e01c406c8519027d4f3629c86c50a1248862d2878489f7065c2dd8a5707f643143eb87d90fbe2164466844b0e721de442e86ab093e13ec9e68a50836306540bd8395076e50fc20e841b043206c48d587bd0f7e1bdc37f9121233a43fc2af9463155216bc3b292210ece2aac39685b910d6079425c869b1545518e1db9433287e107420d8221104a0794a3189f5218a16bc91089f6a8c704b47445221a4421cf438c93618ece4d843b44e578346395aa30c115041150e62d69438a8bf) (ReplayFast.packedGroup 6 0x28424d4851908a2142387c5f10c021c3ab1dc07d036958e602295feac6f3da481e83431d25205e40b91e6ac6b191415956338c9209b2ae6c5f70bfe1c74ae6540f8bd2503ab18c24b05de58be17c82aea8df027ca37562d8222109a9cfc04d273d27a62218441227601044f4562b8da21e02b14c0791a39589ea118440ac4b1ce41fc92a4ac47012412f562186560adc1e9561f8092580aa6dd4db06ed587689785aaac3719cc1605619846a08e417650cd84d61812458d0cd116233f2b0bc24b05d94ca62429328ac2b1bac3a3561382021402b08c0610149567e397959eac1f10d4535560d8bd617e4386560b83264b82acfd59f0ca515ae2b585aaac1316ec79155fdabfa4722b03c45b0935581628b85c8a74302849d056038c520982b00c0bf01e521864278860abff18b412f55fd896e231a9c3d387117957ee312870cabf31f64862438f874e21b490c90cd071e1bdc1958378abef117c28855f58e7a1da29a4c53d0d924d22af9c0c5062957c60918024abdf1c1499e55eda71a2e12af5c70514a9141e28393b4abd320441e7542b8e6a50aaaf3c25505ed579628395e387fe4ed2af0c6f72b01577e1fc9242a68b1bfc3419344abbb1dcc3b4472b8a6a1caaaedc3ff08414d36863887310da4d32aecc435215512de8df90ff0dfe157425b885ca67b148421a933d0b911d2e8e88652896f12dc3a554778bd651da8afd15f15b5575e0da872900e2193415955d58c5a1daa391d2730e4547062c1853323814dc62508101104a4dc428055d38cb6198490255d18dfe1c145a255cf858217ac13055cd885e15542c055cb81c2039c01250f3a1e60ad2adcc6c72b724be27c6cf8d2b93572416982c51fed572681a82cd1f8d3fc66f3855b1b0d3f067e082d5058e3fc27e0d02d059e3f02ae3c5eb0be61992ae2c5690aee075a27fc56f09fd570e0cf806ea73b116c9ce53438a7a4d0a856c4350caa42b2ae0cd6721460a3c7c355bfa25e0c4c36486bd096556f680a901f2b43156c74050238ab6408a958c56d256141b68398e9f0ab641b2ac8c09f2b425642addc49b092a18848a955b98dbe1b7430e9310ab6f018401d80a8a36f10d437f8087a36e11e2042c0850002021a395c6c9127d1c0638091a68e2f1c5c39555b5877646c2ad9c37f06ea1bb4885491d923a247c01255b1833e02440ea5281886a1c1494054278412082c2cb9426ab5f1bfc8d3544d886a5132ad6c20b041215c42cb85d2a46f153c91b55ab8b722b62ad4c53b0ba615b42b8850b0b4e08128d5c2892355541616b9504a28709f48a140c78b26031a9c7c5b1271d569e16394f8aa130f54a6554c9869a5422a0ec2c52839531e2d694c6a9430674a64489f817e5282122c5c1113d08be1178244a98b1614a62544f8432513aa0bc373282d472e39c91caa867143c286845f2865141e38d8719240a47943c240c7818e141aab6d56d06fd56961d38726ab470ffc99155a18bee17bc68f8664ab3f231c8df874aab3b0464285559b885a10c42d6854709c956661ea8426ab2f0ffc2125595a5fe1d4aac9ce611d3a0cf4735558581f601c40ad557f8b521da268fc54f2b09222e68f957f11163cdc1438d30ab2310b421785870931563e1ec8426ab1b004400f80ef01ee562e2a4818e9fb3403c7ec82d31f75403e16282cd201d343633280ab0caa01f468650cf8b0e10b42178663219d56261fc81f4ab0f14bc0c7c42d0862063aa03c5170942501c2e45585885a10bc04f8587092953ae2c394eaab0710c421793b0ab031a741ed8764aaff347c6a28f5504ea3e7aabec5c9246743c4919557ba49e07caabcc43512e512c64ce84351329043e08784b10a1555de355864d0db155d606b80d9152919d631e86750c0955ce2c29168a43f0fd490f525ba4b64c72ab8c44709c955be1bf86252adb0dd4376870c986331dc6188c688893011c3138448aad71b0c35e8604aad3262c4bf9201122132be2e085c3080a32baab3c6ff15e9559618382b2aac719fc302482f80b220ba43fc23110fd53360aa80ee8bf708e416085fb004930c61628c30997332e463b82d31861304602294cc981f302c60882c5181d5586311955f808a0972aaecc7305aa3282aadcc25067255665e79559186154fe14482d1067132bea9f8caeaab30b4463b55578c3e1992aaac6230552554e01f825c98fb0a8c63e5551813a089aa7ec2c729f9553e15d8024aa9b1914136554b8d9e0c3aaa4c48f0151551e1d1945eaa8b190c13655438d3a1daaaa0c435155954fe2e085c32a7b0fa4a9dc3f707ea2ada3c6c6130f1931f63218c5d80ca09b2626c66b057130f63348686984b313461e8c250512317261ec27d04e230f2626cc2718fa09dc626553982b21b7aa9bc12b00a601faa9ad16f2a4d54ce02a9522aa63118c221552f816e0ae28c3c669230d54b633682b8a357183c31991ab048554ae3198656aa5304a4078552780b2548aa92c05904cd548e31c8266aa4319b4a87551f8d261812a8ec47113f1546e02c863704cd546696485c8aa2f040457855158cae544e43487f2aa230184093550f816e53eea7d831eaa1b00c4120550b8b0a1752a84c3491f01541e01590baaa0b1854a809503a2661a1aa7ec0b329f9540601890ba888b44ec2228041056953fe243913aa9fb19b419194fba27a0ae28a1c0592285))) (q (ReplayFast.packedGroup 6 0x1ca6b5c846d15a2486cb63446d836a47dc3948ad108da27a693a8b428f7f1aac1884729a20217144f4846308da5ae456885bb167e148421c8435032e17240b8886f10e62b64436844d0f7e2d0404e91b1072a1ca4237853d1ad215940b149e995a248fc4f48b7b08da3bfc5a149e988da5ae456881b5261249d459e446dad722b44b64846d13d22dec610809d15e60e94b124c2195a227a42368b7b2d722db4b64819707f65b2c57995b502e24ffc4258777a2424744ad581f70eee112c22680fb0d5622745b949e988da5b2456889e924022dc24f4d6b915a214842e4887310da4b044f495b502e210e24f4d20115ed11b60da8ad12d725b2461081970b7611b404e8af30caa0e94a28844d25962dca236cad12d725b24610819716da10d423185bb2d962bcc1dd95b513d205c46b793ff10962b64226846d28d62dcab65c19715a216ec32a83a528a211349a18b72984306d4863886f22423082b64d6b915a25b2cb64809f0b0e25ec4bf96cd02195b2656896b92d925b2c04f85872d9a48044c4898b02195b2eb648ad116ca48045b456c9ad965b22b66c19b03060752b65d6b9013e06d42a792f90b0e15ec39981852b755b2656896c7a47e2d92b62c1710abd5b0e39e91cead831cf42328b350f015afe0bd8560a66b033c99a56bd801e00840c356b9836a47dcb5c56bb87f6517ab5ccad124ae48fc52f56b786120acab5ac56f25f15ace0bd8438ad5f12e442e568388a64cb2b3ec62722a54b2e39e92caacd759ac51683ad149559ae1d783b515bd59a676382711d9d599e024818ca9d70c140ad42438c2a090a9d2c2d71dd94e4615982ad0cc209829abc4fb16b94cfe40c87f2a66f15642d552d58092096244cc87b1131044e1d483b1076628aa086c09f0a9e4b5499b8163021a044c8d292b2a66f027c96a81130a9e058c38b966b01ce060ca75533582b6058c07d85130a014c262a792f90afe5aacb3452638d8e1a6c2a486dca3ef16bc93151c984f654ca457cad702f647da38bc5432cf911ae94c8365239d119639e9298836b2b4438b81b514c21194b588b7888cb2b4438b8197036a29842dd88af16ce472457a9309168a5744b33893d08ca4fe423588a4a6130274ada817108722dbc8638549266947260cb85bb074a1954a28844b089a2dd46b6c119266d22be5688717036a29840cb90c710de4484b5788248e2f35b499f921b0dfe2b442a48717115e4c248e488a510964b0449e926b15e62d0c0b895b4a393065c2dd91d115b24724225844d274a2dea984c5490dfe4c2238bcd6d0a924cfc37f85bb013e161c0cb93570c9a1c8438b88a702e24e42457cd6d267e486c568968288cb1c8458f88a5115e2b648fd84650b914cfe6b681b515a24fc42a486ff14be4c26863933f10e210cc98453a5a74a2dcab41c54916ca065c863886f10e244848ce882523fa5a0aafec69f05ed35b60da8ad11ada57f4b588a5a8e2f4ac40e98495072a1c5aafecd6d2bfa5ac62c28924ad5f03ec96b5685889a145423d55fd9ada1bfc56881b50aa257f45318925272e175c2b78a590b2a1e0435586c510a22972afec5bb0e5e57f26b6cad1247e1bfc0da8a5f0b76065c6b6854f013e161c9ab864d0e422c7c452843315b2112c24a4d6d8dfe2db45b28435289a157458f839507360e94425864d16862bcc56c95b5013a11bc15a89e906e635b2034c06904d91efe59e92c115bd06d65689269036a2de4a1c926915a206d45bc8b6f032615440bd9435168a1efc56b81af072a0ed40388af521e6058c5b380cf2d251efe3de87bf22424674412968503c95ab61d39450ad5715ec2b786632c7949c6341968b24e21d3ab54c2c307c156161d38f04836b0e9c8638871233a21cc909886f224247f40c981b52b0a2092b53c09d02c546b632991ad24d55a963559358a1c3064c8708824a1e7028433190f328514c2e98583ceac4b1954b1256a380c20092939c6ff2c8a49cc8f356a18a9e1252b4fc1972242202440881f707220f3c07d8263056e0c42b4ec54902c55a6e37f92ccad3310443dac7b503d15a5e3e481e4ad2b0364b49c43521f546568ca91caad23281421a8a08ad1f0a243944437886e139ab46c099030a074ab45c0dd03d15a262a484e8ad0f217c40a471788661c5ab42c0cf2d0703ec0af5309a33a46fc0f48753019e4c22b40c7d103d159fe06b81e890a310d4428847ea8db1bfca3651eda3da07ca8bcd1790d8a14e42c985950a1215ec3c0447f8a2a11fa263d377098d59f60758162acf716142e9567982e2468ab3bc8190fd159d646091e6882b0e8420a5673a4e207a2b38c6c90db159be2a786e0acdb3bc468e82871d8d2c2e08084a1161607a2b35c09f2b96058ab34c3bf24c92146428855caccf0e6c5a2566585b65802afcc86d2bf1598e3138440acc3413c75683431f0d597e38587090c0959761d4920eacb7222c19c48378c9a20dab2cc5830a66174233ec67d0965595e28c90ecab3f1bfcacf53bf84960f128b5c42f22d5470629984570b064efc8e056558c4e187424956538a72594636486daa2f31b1429c93f322f21742b26c5bb2c99593e8f28780ac9b128408088252c9721743eb56498cc61b6ab23c2c51f054a269448b46ac8b0e8439256438d8e0c423f5c87f00aa1faaaeec73d2bba4be2b20c7950fe158fe39e93ccac7b) (q (ReplayFast.packedGroup 6 0x10ac41657478642200c3c99526aac715542ab859f0b42558aba2ce511e260d3477d57438c42111aa97c66b2a5d5d0625e8473087511062428440ae7f16142ec4ec586860d1c762573d8d3e13a2035c06d04da01ac2c0573b869e21daa9ad133049112262449726848f54d4123573981de02f410257378026002c05450499d7a3b9c1388eca9d1b3a347328f81068e3d7a746d0491d1a0d147535049869e0d0c82457358026002c0524ea1ae6a00d401c8ea0ae6b399401b8f76ae671ba4378837cae63074424880acae5f002c15d825cae5b1fcc3fe8267000a0ae2b95d49529e61252b94c5a9041947e61cf91f8ae4f188433257218a9a5a862c185d0ab630874a8555a988024c8aac8c1970e720cb440554b183be0812a2cc21f2a154d9e9b393fe94534ab48908a28a88b14ecad44b2183ae2c840e9543b9e3a52c477c4e919d220d241a190429d233a7c19e8e90a81f09d41438fa0a743396c1a18ef8a5073e0c754834320951c5e6b18475210d116e9d083bd2b220ee422d96a10436027c38b85872e42033c07394452b6205c40c68015281e5164a23943b154e230c1f39282a8774e841dc945908b6086c04f87172d425c8407380cf288a0ef4ac895b102e2511c2c3818d002a503c1fa9283872a4a149418fb316b61bdc20b943aa8b3086cb9093a12d420ef4ac895b102e25162ad8c09f0b0e56c40ea819b2b9551162c3821b07720ef4a2294e715cd503e136940f2e4d05a60b481e2a7435a8410d809f2206066c0cf93a12b225ca29d0c21b013e074c38b93a088b7086c04f871708b604449d081d288b7086cb50959108b6067c0cd9729ab9651bab25c4a12c955c9e036826d0c86126222dc21b013e161c0ea817108b651bab50c21b013e1c5c2c385f1001e00848a9972707725a840c681d4ad43027c2c396a0ae4f027c2c391032d4315f4b505725934e25948e1891aae471934a525721843651bab8fd14b04be188c24c50d18436027c8685113842e444ab8ecaeb24922b9ab41c211033a100410385a92545428e22896828187076c0eb8061007a030a7d9d0291f6609f413d82712146359c7c3971b807e5c66311825eae2f46c404e84dd05595c562ac818cae270ff4212533b8ec24ceab88c6ed06655c3e0ce8856904b065c412562386e6588ab86c053004e04ac040570b8c1a21fc21d88290fd95c260e580a4a9cf4a7c0c090f89b67539c6d955f3abe60b02b83c217272d5c161b082b0ae07087c37a57018cf60b02908d0491f020cf482f44118e5e0fcc9088410ab9f0d5c16c96eb066a006cae756ff86d257fab7ec2892a015bee032829b01553db67a68f6d04fa3ccab7cce63068e3dc2a73d6f929ce0b4470056f985ae0b4c6ed4db39efa36cca7356f78e7a47bab7ad56b0db15bce2db92e8ac1f583c53856f19d6a41cc1a48f90ab53045cad482170b26165c28596ef8afa081258bcb170ee95bb60ce821304155bae006800b05b20b042fc8334add311d421d56e785ba580ab72c1811b1947b61f7819723d95b8e411924aa7734ee41bc56e182f622eaafbc1232bed5b7e56992f8a97f52fc1e0539d81264e72ad4c2172b51031e2d380c6a5470ffc95156ab8a9e5aaaadbc1472b6d56c62c395b0a9730ceca5c51b58a2a46d2b6ec3ff25461b1c9da87450dba1a5c5695395a72a1e1ab6dc6df09aa1b6238ac35d0dda1c5286dc19721b55b6628f85c903ea21bab6bc69f2dab150427556d38d2e1b826d9c2d51b655b2eb659020ada310c421684ecad9f1cbc3a756cb85a63e0ab64c5590aae0cd2afbc4a92bed5b1e88b815c8fdf1fbc465462b8c5613920fad12103e95a5e1d3839b149544161dd9104ab57197cad5568d808a5992b12c807064557c69cd82b4ab872cc41258b02ab571964302559d895a03329dec555277951f60e182b2a7734ee41ba546b93f2147c5b154518a4e146c4fe53c18bde17fc38952a18d364a829d8c69b0a8213929b7c5570e254c26254850ca5931a9c3b552b98e0a24f291bc5590aae442a8cdc2692b85441605191049dff198c2494d6989524f0208fc11f2be12a4641488848a5712a4295893e945312840808a909157282428f8b8689e713cc42e4777895214bc9d8472989520912298c53d276111b60ab86e08897117444e41b588ae35b2086cad12d7211b490d810d089614c404e81b51686486c57983ad0caa1c148cd929e836b1ddcb5c853108961ca404a810d08c606d423685490d361c1c0c784e90b4e12b422385ed0be2497c0cd833302dd1dde0b8811c8e0f16c4514453195a25ae4236921b089614c45a18705127a5ae4236921b15a2112c5a18707114d14c623696b90a9214c439496a68a6311b42a4844b2d720efc0e9817102c6116e067845888970434b5c846d24362b442dd845b013a48fc57981970caa0e94a28844b089a2dcc29884a92b391ca60678579a592431a22dcad1036a5ae4236921b247e065c08685491ad25b2c5bd8af307f65a9cada8777019e05c4b4b4459982a0792086c46d2d7206d42a4818f0e52027c2c3810d1dfe50a491b866328fa5a9ca46843f087a134445585730af2116422d80c326dd3bfe2c3809f077e4ae4932857d0336125421f818c821b5ae43948587013e06d42368549031e486c56896cd247e25ec0864d698e7a1194b61846b06e2074a610c3bb2d19) (ReplayFast.packedGroup 6 0x1ce4bb347db8fb61614b9f855124111f6e9cb89e7147e25144a387db00e60eccbca817b286a3c145948e5b161a0d8c3b649e7a72e2cac9f89397164628fc3ed8073255647dc92089e6a5575d4c59447db8fb6101cbd947db947e1f6c4f3817b1cb653549aa8d1d25560ce40889584a413279c6ce924116452a4e29c85d88fb71f6c5499209252a15c442b47db8fb616bc904d26916511f6e0c993db165617542eb856f0fb605ec5868e2524122ca298cd68500e24c62998d33126815f5656c884b24b95f4e06c93f4afa35ed488681d2af9f064c88d57cd8b5a51626bcc0d91af15f2e4108a92a7f708dc11a82ae802f005c00e812727f5021e21a8515089a021a8c6c1e7231a07caa31c55928c55f2687892668c9f16c432757c786de530a8fad1f5035d5f1610a8424a6e700f49b957c38436109abe0d133045d5efe1cf97bd832a22babddd1f515ad5ba601696e88d731ae433f56d38cbe5b4abdccfa705123e62697d76f1a5d5ede8ce9266a36b10d48da57b58096110abd9c6f5272d5ec60ca92d0af5f0da41e157ab88024a8c8f885a92701595629e9346a77b007c01181e32779545630f870d2a2717d4332545780f64d3a978c41b264546a6a4f94c30ec9448e20386f4a1c30884a2b5045a35206ca76fc07721c13b6e10e973e9db30fa48224ed5acaa1b82769ca4711762a6a764c4d72651020e310938a805306b401480829d6f18dc32b9513224539361418d10905320a41648ef09a2318dc23a86132a2a21fa414ced71da63b547648ed90c265ebc75b868105860d84bd58e4d054a0a9c68895c31db65ed497888292f61393676f836104b201242ad8e4caf3f06b45154ed39da63b5a414c8851c9a01144144ed3af5e3adc7648ed92f661a0416195c325e20114bcb8edf2746188cbcf4ec99da63b54bd78eb7009a0b0c7648edf2f2e3b5a769d7af1d6e0134161862f04c20d8476b4ec9af5e3adc16191351d925ebc75b804d058618bc13083831da60d5c76b482990525edabd9c36d06de5ecc72657b7805a5ba425a818d00364622764cec9053a5e7abdac2c32f5e3adc34095c325e2011476b97972f67156c76f57b184de0a641538ec91db618dc23a8656af5f0b4c1668ed0af5b018c0e080a4af570b0c31693a32f53570c97857a780822792bd2c0dd01ae26eabd1cf2f1e521c7c7824d99af4636641628d96af470b441638eb6af435e6c770cdab1de20b1c770579f8e3e3b6abcec5f90d515e6e16180f4af2f0dbca0a55c3ab860b541678ed0ab873b741638eeca5e3366c6d382c91b312b0e06782f6881f103c5614415843a0432207c3e9082a29c41d9817b081e47e640f921323f11056bcd8b5325e2282cbcb8b8b218e21e44118871233a49cc5c695c308295e6603a88b4ab870c7418d95c316620f6c8fe9424a5e35e5c5c590c710f2208c438919d033a083cbcd8b532f322c0c1d892f1081d5e6ebcb910117155e6610792932b695e5e93990e317195e561d9928695872b4456151bd81ae546249fc5830a664f2c49f4563918e1f5c39c8563237953b6a7693fea66b0f649e648bb82f60fac45d5319889a128499a90ec98db1bfc98c4c4b98e231b41c18c4aad73089cb5c51b38dfe46caa76c84b255a11fa9cac6cd244348849ca531382f653b23d9c0d914521ecc9895793802603c2bc8c17b03c95e3e1fe82068e970364b2b43f387e607a43a587c89b47118c21a85231b46159478f53f58dfe4fd2bc6c3e70849467e18c919eaf1702640ec5789a2160deabc3c7350dfe217c45f91e69617036428c8b0aaf0b02740ec5783853a0c42bc0c86d27dd5dfe295830b21d5525626b9494aebb0674bae56238c5a588ab74c60d2dd14f3e8a691372246178444753678caa5292288c403024a1e242d285a90a2215f4106455f80fa4d9a234c5b9142e05ec0ca83a7279e2a642d7928d1526491446388c921fe484c42c855f08d206caa54d12f0ce652a2919d233218d5dee382977a954310d4550577d832e07de1fa8101290a07dabbdc6ff1551344e6cd812b1a255076a0e8eb8a83f0b3c79d541d9da20b2c6cd53fb846e08e41884f7d8dfe4fea42dc7d310b53d067a0941f283a3ef27a0cf4f1efa0b247a05779a3ce4bfc9355777a18a035c3ea577583c20812bb9c00d22155dc684e871f21295dbe145827f1e694c3e9878e929ebf5dbc1a0834b1ebd5dbe7b4834520794c3e987905ea69f148c21a934ea7cf1a549f346bb8d7624fa431c089013e0704431564f84265cfa0e7c2a12a8906fe0e781bf0b01540630a82d72a011db639e85af2dee1da43b687090ee6593aaf8c099030a0944af8576d856e0bcab15c3fd084548261eb85af0e7a58ac3b440c3880208440ce94a1041648242b780c2aed7195428d94a4879b1cd41e65029a052105c80857699026231c3ba576787424712bb2d1e702e20cac37b837aaec70f6cb1f52f58426067497a950aaea71cbcba9576185e60db4178575d84261614bae96ecaebf208cbad575d8186081abadc3a124955d661259757856e0bc240bc735102d5d5618586dea207067c04891029d8306547605753873e4712692cad3242d18ae2a2869b0b5e1da43b28d250b4a18aaba8c3b3241d5d3e8ce968aa19315dc2b490c8ae9b1a5c302574b81ca03b401257498a2e1724b79886ea447081c911820c905b))))) (q (q (q (ReplayFast.packedGroup 6 0x50a44b7851b275e244443891bf1c424b9c4c351cd9ea223641f9842d086250a44b791cd12fe15448f189732b1616b4acd898709ce1a0439a80cf2ce61d3a8f1c4b50a2a1544216957921554736216942912de45a628d90caa1871d348df9290a08317042d7873d21c64ef27a8c3f31ea2262c820924912fd410639c8eff1f4725bc094843712e612842db95791ee3430c3a54eff885a10bc77f4f5182520fcc216842f1ea225fc7af84371eca3bfe2c1854b1dfd3d964b980d90a32261c9fa896e886f10b40088431003e16b48738545086e139434f80ee9ebf170439e85af25ce4ef27a8c3f30a3e4fac4c385c910de448467e92e712213d0e39e85c10b624ef2730c4012f8935e67b88e6106820d14b7c46b78d6e3d447a182c71b69268e7af921093430fd41fb89228fdf1fbc922499f87ea5b624cbc2112e25263e9d3960492ef04046bc494b90ba1f5c67e4931894216dc42e88fd0fae4e344734917894216dc468890b10ba1f5cac448fd8326593246fc0df0f463132466c7390e6a26b23efc7cf107e1d2a2b1c3ed10ba158a1f9c3f311fa24c4bdf8976882347e4bad418f8a8a063a1f9c3f313423d944cf87df043a237c2c2842d0022007c4109235131e265c0788a4287e73d944cf87df043a237c82089171f46268c4988977085a10c420883f3063603644a589970a8a16b434f84e48fbf410448b8fa313463d944cf8585126225dc86287df119a473494a89a0a0833d944cf85bd0b0a0674ae68fa39eca267c2c2893112ee3e8c109916924e626827d1c93112ee2b4448b4f65926249344bb495d82e246ca498c93113422574686c1711c49257649889a11a1a245c1fa96e111fa3d944ae83b9004617fc88593b907aa1bfca7b894a9a1b24c44d08f6512ba343447e83b9033a084437f8e2523ce05c445f88bd29ea075c8fd885310da267c2c385c90aba1c84238898e9a1b24c493489a0926324c4ad189a292633e8c4cf94c511fa06541d385af1eca25741eb80230bfe442c00885f70bde00642dc83f702f647cc48b8219251a06244c794130dee0de40888d0d12613e8e7d1924913453e8ead49323122e0f9c8f14f65804617fc19d8335002217dc2f780190e0a4f041cd832d20820444498826d04be3e8c7b2827120093dc67309593067e0d0c7b852f385525c6a923d2470f914b962d0859b0b0144ce2c785912819372e778827d1d9d1a1633486150d0a44cca8346b78d6e0b441658fbe8d6f37741628dca8d6b165cabf45e18d6a178435b52d3847e3d32967c3ad075e28e295fc5ad0ba14ae60ab80f4a54b037406b8a0aa5035d3c438468d8d321a32925c5af0ba1477e40c87fca3a701241b68258a1f7421c2618e048e2b18b438a504585fe108278ec2a52dfd3b4e33595a69b8f04b47224d15894221ac3e4926699df41149ff4b3b825a33ba59bcdd91b620b146e34b2f889a10d4250968525e61402594c43501b205ec87d4b238e72477a589d1d3218d21162db85678a2a113421a879115b2159c41e8831108a4c6254dd2e5257d271e118863911011f2e1fe806b8b860454a3088570f96168c0f085710afe01ac2f9864505820c4a3e5c11528c20c3418a81e125a51f1611c8237022a0ff41864537850a3e82234c2050b4e14da0a1c951028643a40a189510f9611a43e2884d874201ca3e2c395298a0e6c1d389c688d31f2c3ed8469289e531442681950f89213652483f70e72491495288c70caa204c19c884d0222271e51d83d7084d11a63e58073138e11a490789b32ae627ba4e3c073249620748ce926721c6271a3e5c219042601cc1d087cb249620748ce9267138f492c40d91d1248a207c436846914922904b2286f708c91f2e10c807304260e844d98469a4961f2c40e414392a211a4591975308d2254454d8b13165201cc4e382230286161491a8a9501ea55d41d08df707764a045474b2992a22c8ea62912296275f2c4a84a9b92a211a410e822115362a7456ec5af2d6a4bba54dca172ea201ca234c95123ee254423485852529291ea428cfc88d3254452393f101ea36ac23495a3259d11a68aa8468948f01cc523840507d23c72523d6b522d1113e092844e93db09cc80649538b4e13924a8c951148e2c4c56e895315362544523819513da1f6c08687c5874e1f1256ec95312a227b456e82211da601ca56ec953165e2a6a4f6c9ed12a62a6c4a88a47032a0e9c67e83f50fb22c8c9098adc92a7254452389531627494c59b495392a601cc4a88a47074e2c4c40f924a962725449c98a4692a7254452383a7032a08643ed87c58f8a0ce40888f0492a3345454d979500e62ca459b895312a2431c437887323a221b49228b3b25722c4c1dc80c2af2b2ca49268b36aecf5f248604d1596522cbe91f8b3696532ca410e8b2e96532ca41098a9b1a2a5d4e5688072a55716b42c285450ba149062c282131b39345610f8b2f9a2a2c4c597807324822ca62c28b28965f16146ce8b2f0fb6118c1dc85d92fa2154407a843513da03647074d1586765ac44f693f1165e1c4407a87051a2949069268b372413161410e892496575d7c43c4b2993da17542d69241165d2c8e0c98b23224207ca591c86f1646431c59b4b239652069c0f787db1646069cbd94b23880e088a3d9c5190f651f6e9cb87da947f20ec26449e7833a251e08a8204928b) (ReplayFast.packedGroup 6 0x10b447088db0a2e576245dc98f11c120c628c8b1c886f034c2e1819d2b5257320b9c0d30022007c21b821f2e7e4fc49cb855101e220c4069821f2e7e144ca6285850b7a0fcc45d8861289e05ca45dc3f30bfe17bc386842d003e00640f7812712ee236c85888e490c3234c48997d3123d20c606994c513361bfcb3c80d30bfe17bca62870d043e16140088023221649d44ac83b906f6074c59082a92f4510de06983f3002217fc01185ef119e10dc1109447287215448fb870d031222ec41884a10b6e23444c9873510c249fa468c42d0a2a10d40bd8eae917710b447d88f91212145437f8435215110de46780d307e616dc45d843711e623ac47d88f911a2513c250890b0e7210d47b848f39176004400c80a7086e007c07888cf01a623cc47b821911a62ca448948f78022008c0c4842d02f639546c0843501b2236a479c915131a237410c9628919f034c2de83f303de233c110843711e64ef42d788f7123a49a458588e491e723cc47bc8fb16162342479c72d11e61cf447b891da4d2266a47bc5b70942252a479c8f712624f6c4ce48cf91e600440118189272e4fc40f783f3085a007c00c88cf024e029c9fb88d111ba236c21a817b1ca9233e47980d3272e0044011818927e20fcc2ff85ef003215448fb815f02c61c340558111084a5d5488582a906f6233a479c0110046034c0c4939727e217fc00f85f70bde5344078855123ee1c3448e82eb05ca0f5437083350cca04442128d7907ce5b84479491d81a600442fb85ef003258b4211866501561b7c1858160922f506cb2d49118ade578a47bc91711f5233e2db8197119e470c4cd85671325233e2db89590ace255a069c0d311ee0fcc926842d2f7e233c48283a107d2433c68f893711c20c74205881d233a499c0f48999019e035c2a084e90d3e253a467c8cf085a0044011842f003e00642a58821092619344888d1f086e593c4a488e513362c2c48e49498e6a24be37f90c2922317fc2f788210e1a3bfc216801100460e841e2818920d9233e2c38583249a0e84bde8904917710b4008842f0032160c77f854b122111fe107819d08fd211e107819d24c91d2e1f496988b9f2074bad45638fa659d223fc40328a510a61079452831f0654b564173833a5732069c8f707e6034c0b9847f0e9615442de85b71db6173c87485af031e4ef43968429094212c4485856311d510a6214899c8e9716f42e790e90b5e1cf49de45cf8aa23b6c2e7874b117620c6934899b123e203610b94388e9717fc2f7870d085a23ec48481770dfe0f8484e45cf9db616dc25084b12f0e2422258c4350b9d11fe23f84b11ebe12842db880d24ce1f3c41f84350e952036bc388e4896310dc939899b20825efc47d447f8022007c21b80f108fe12c446e899d0e720fb48e5965d241e4654463895907620c6c409892f12925d641e744b1886e12c44a288e68963499c3e487cf23a220fc8e584b10e950ece1d98079101911fe21b847f09421a042db847d10621d2434e81429063233441888e7135a499c79187c89063472c463919d237e499c3a788e488ff25144ce447d89421454b4580dd26f110a6ba888fa82e7034c47b83f302e6236c2db8437131a12849338b0b0f92244c791899321c65efc47c41738aa23b6c47c92691176264c874891281a723dc069924d1321034e1f988f702e6034a208cfeb20420b2484c41738a362cac2e440d381a605ca0c8c403022a0c4a0bbc54901d65cf20b9c99911ee5d6c40d881f23a221b48e589ab0742591437b846527de269a069c3f311ee034c1f984b50aa605cc32688e1108e1454250847f0d56036436d92670d024de20b9c8e10a2a1284226817302ee11f441892ad23a211fc280961323961aac07d891b1356100c6b88c7d062905de28a844d11c2128425a8011003e03c406c92670f924ab4a408de082e7238425a8011003e03c406c8e1081a7034c49b975b222a4b02069c0d315a2246a069c26f0322083c48288470a2a1284467844d085211fc28083b307d25d6c0ca8411103620740b98177101246741c881e900b2549c06996408323211c4c58191033a24141d0911a93171454250844d0a0203ec1058403128a26aa423d75f108d2446052849491ef24444bf83f31ad6236428f8f511256262c86e88f6931735ac46c8f5112560fcc488897f0a3e17244398835253a25bc4368871085a10bc2c392bb259a1934249854112e620f48ce927d0ab61d2a488c9111ea224ac4c5899f042655cc4c38e13874a4fb24cfc98b11ee49a47af8986931735ac46c83f31316267c47b873924d2261c4108fa2933f35ac46c891107e600442ff801f0bde084c2c28d9d252a25cc07889870a3203643868f650dfe152c70949119ad623647a8892b07e624440808edf11ee267c4bf91cd1142262a8e6d041130e20941d297810fb13b7e1da8ede9ad73d448e6897f1ad62444495841511ee0ed40c991e312de208492c8986a3c7105447b892b002217dc2f7801908c6195403e8665015635ca6b5c217125610b400885f70bde00649049707287223dc4b78665015655e432a807d1ad547361f991e323e6145c4b9958b239947ce3f7898aa3c70fcc8f18911239a562c4c78972a3c74b9c8e6d3eb130d3d461f98f5111b2473447b920912fe10b4a14896f0a36172443791e323a249144c551e3885a)) (q (ReplayFast.packedGroup 6 0x3b6e7f88dde966f2cdc76d8f4d058e3cfa76dc2d105963eea6cccd9928393abe37f925c9a8b3514b6e4e59805a5c2a72ac3f52b21392669896c0933300e44cc4e11804e54da35cc7450d713786047919a9b53184cba04da385a25bf26cbc2c92a5d36260a594948d7712bc35d4d8185565cc26bec03f2df535ae1ab96ea9a9f16bc9f940c78b3e031a608c03f1e3919f61748c108197032c33e4d45ab060062698d587003134b61fa969e871f06541c74d2b8a324dc268fc0eb2bf9044e089966a965716bc9e64b21855e072c1584b1da7ca33f258ccf051de20a4458c8c7d1a392c667788f0504f23b3a4f6c52b0d8212a487585b10d36193c275843f087a250c8f5933493432c5406b89a113ed26b601d89429343033c06e8b530d361c1c89795c2933f05ec52b499d807602fca66499b854e5bfa4ccc61b24c208ba4cac04906ce09624c9c6152175264601884c1025e037a4c7c2d305aa365a14bd0011ec20b446f64281963240ea13fc27f05020a5c14982911a610a0613f8d2d1f320a547d3427f84fe0a0413d827d1a9d0a0613f8d3d0506403213fc279050209fc6a2428d851a263c7b6827905023d52146c9912f720a141468f9e93233ccc79882931e6d263e138827713d926362d883e2931719cc07c49779d8a52d473649598472002c00f80c50939255e12d82590bd60b7e00582c084070ff416f82029297293c92d8b52926f362c6c983411b1124c6a2e8a70924f1854a8345fba8ba270a16fc111084908261db842484070b7c10480c5058219cc1818203272e16ceae386d88903147c8de420385be082406282c10ce617e42f985eb07fa51c409085fb2e020c0c89792a3084a1b7436c89270b8612042bb82030b5619941e1854107ae16ca240c5c3040e168c332871d0901249e0ce8665123f161c04d81d484130ff416f85c30412165c2d185a929560c5216fc3d505c20b6416f82c31d9e0ff4a38891f126e249c203827112620d0c1fe947106623be249bce4f1d720d0c1a783491dc63bbc8b88ee4923f3bc4203892704e2247c498cd811cb224b68b39500924f3afc1c483311d75247e138803522ce090248ec6ff1595245637f8ab48a231b34288491388061b34092922083571b340ce8403024a1444106857b03552436075869f0a9205dc36d94ef02b9242e10b85472b5923ee12583bb055923e61dd978491ef1bfc4d348f384964e6a473c5b7089a5f52470d2812c0923762d785d72496236e2c2822291a7153c33248d1874e4bb2430c2132a15159e1ca91fe88fb065456c4429833a10a221bc221288d0fce3688e15025a40c20b9c8790f7204fa069c3e703e5006621b817308fa241421680110862008c00c886111c2034c4cc83f3134e16c49d880a7132201e40c4817b1a1d0fce934890481a711f40b9886111c210dc48280d307e616dc25080d911a2269c2b389ab0e724f84bc848d181b2233e2db873503d24ba43e4486182e611f421b890510c249a44d3486181a610dc0b9847d120a159c4d5886112360fdc10a89050022008c0c4817b07fa394a430c47d02e6034c21b89050ace4f6c4d54567ab524c8c48d83e72dc111f621b80d307e611f42b3958b10c2233c99183e72dc256a448a932b242a5812467d58b10c249244ce85172c0a55f4437896b22420f5c67e8923119b0854b15486191f6568c48587392e9117de25085b710b9159e92993eb121111f6069856708fa568c4304567886e034c1f9851f0b9221bc89092490ace242c9f589092b5233f447545678a3e432a21bc567086e034c1f988cd0bee347c4678923132a33f428d924e919f1ce490089130a3626848ee48cdad06086c68f85ff0046442c46688cf121a0cb41cd94311dea3bcca44891e919f33f427d912112ae21bca7448cd843620c61dc95968acf034c21b821b02e60fccb8785671356568cacb83b92e49159eb87891b032e0fd468f8991043616dc4188567133120c6ac595af134d10de2fb8173106210dc4cc88e107e6007c00c81271236040446688a1135523362ff85ef1e86269c38686ff1c9120c621b83f3106217dc46783e711a24c8c1fa88cc91a32684467c51f0b9221bc0fa8915119a3d0c5aa8922919b4fac48f45f781a60844bd5819d0b8600442fb85ef0032265c1de83b904be5734136858703a219944459275124d20c6069843711ba20c446982112f56218692488e6906307bc90088e71e8611f69f588e4886f05cc1f98437131e2c2c470443788fa161c0b983f31062234c470843711ca1cd4ba4483190c211f42c38011003e12d407881730bfe17bc418891b01b210dc38689a70dfe36a2418c83107e522ee20094a090c30fcc0b980d30422246c418d7c92c0911f625a817301a60fcc00f80190aa611f410881271062234c489891b01b234aa418c011003e12d407888bb0a32040406c8d7c88fb12d40b9855307e610b400f801908fa07bc093883111c2236c28b922c88fb12d40b9855307e6233c23e891301b2368a23ec86107e6034c00885f70bde006421b83fd2c565c4c56a94a107b20ef40e893c104c2165c2d4866504da1d8c4458681125a11f419c486181a605cc1f988d1096a154c4678519094216dc43088cd033a2174421944901a60fcc07d8501132e11341ca83b9132649b44ab48d187e612d42a988cf0a32568cbd58860919f) (q (ReplayFast.packedGroup 6 0xf2e1e582c701660ceca8685dd0fc21f8c5cc9137100212e415c4617810a015c01883c907960b1c059833b046e1a4c64c8ccb173632ac1b28ccd0c3209243f087e3226e20043338d970572331c338861719891a4e0428057060e059401883cb058e02cc119833b173a328c65d836519d2186412487e10fc644dc400830517ca0ae42f2878b00a2073c66e861785120b1c25cc66f22ba5b8c2c6408580ae08f41e4832b058e02cc19d8557072a0a144e3837506f61f843f19137100254b40428c4d09720c1c67186250eba1c3225cc2371996331c322838d8aae155498f408581660b1ca96838318c23154042812d06162f6a042c2c70645015e02b838d010a0e0c6114085871a2fb40178057072a0cac1bd83c918660b1c0598307188654b43fc87fb0f3a1ea425c8ba3026e0a440d6808501be118c25a84351e0630da25cc02f058e02cca9687fb0f52302411b86f7079230cc5cb8c2f07960adc06785a30b3e15542ac8065060a03345ec8025025a010406f8c37096a130c25c84bf187e217c61c875d117e05643a8969123d2026c4e0438d80ae0e3430b83c90d2633ac16380b3056e08cc0678ba700a201941838bfb175e3d140178165052238443cd9137101e1e2a349c38d0c2e0f243498309060a332a349c3c917ca0c1c5f1466797c60c24665461780ae0e0c632439f9bc200921c6c05707920b1c059866d2a5a1ff43cb838d0706237c6298c55181a10641cf8c5f0c221e343438fa718ad0e7e173884c871b02cc163952d0ff61aac1e4838d04ae09541cf8643197e0b9c596439f846a02cc15b8233019e168c2cf85570aaa156430295630d260b9cb3e8bf9195632c4017816508561e54028906d00490e361c680b3058e54b43fd87f90cda0e5415b8339226a0a4c14886172aaa2eb45d8836f073e2ee230bc0b304662ffc65a8cd1005e05941b7861719bd0e3614e824b0536432416380b32a5a44dc3ff83a10dea199c60d405787920f2c16380b304660e3402b88190cda54b43fc87fb0ffa1e5c3728bf7192e3264017816506de304c652841917ea0a741258c9d00e647143c74bf58c2e326c9cf9135096a0b9c64f86110d0d1b963d482c701660adc11980cf06c20da414c8bf9197a00bc0b2861719624e7c89a84b505e6037c26a813b1965185e372842b0c2e1e5443e863109dd20661e4881906c232ac1838cba90330f2464c83071945203e2f282b880af0e341e483cb00ad1e3e336952d0c661ff440c86b080af30b46178c33082e2e5c13182c701660c1c1828c4317b254b409687fb0f5e1e3c20281ef0206041c02b84fd10be203c1c8478f81660b1c621952d226e1ffc3fe88190ff61ebc096866d0ede53f419286b104de465c31884ef02050e361e482c70166312c6118c2d185e2fb46198417071a310c336952d0c721fec3fe87af103230245fa9160871b059401783c918662e5c1e582c701661e3c3fd87a90f5e0e341858bd9025a016408280df0206592c0f94bf583de08045fa8bd88f1f0b1c0598c4d2b4e30fc2f2878f0fda3bcc3678c3a9de709f4a8d8ef28f1f00bc05982330f1e0164779c30b17b13b4e13e8c3a9897329c1b08cbe97eb04b402c810297532ea41b08bac974f08dc2d1859f0aaa1564322830904da03349bf49c780620a1412048df98a6318c1b78c228ccf0a4c190439f873e199c14e8c7506ae312a333c39f0c46199c46f82e718e9199e1cf8667073e271c0679760938f188c46fc25d0092199e2ad8bf2873f2fd43118ba7073e199c46f825d00921e8a46fc0cf2ec21e8e2ad8ba08ccf033c63582c7026e199cbb087a30ab630023d1c2c7006602cc26188de8ccf097419c80490522156c5fb439f974e31ac1638bf5006602cc311824b1de604dc1cf8c9f09863b4c3d180de873f2fd42ad8c6b0c460a741258ef304de185c019842b046a155c2aa89c70c7a1814333839f17e21374629439f826e0b1c05980552b4e53ec3fc879d073e01fa779c55b174213745d64ba797ea185c21582350ce241042ad89c7853a09bc63582c70166271c1b68c0317423bcc5f849c7853a09bc63582c7016632ec336952d0ffa42a45d08ba506b6271c3728ba6a1530b1c0598ef318a5410663582c717ea156c8548c9717ea31ac2ad82c7215242c48208338a1630a445d650a986da0b9c5fb8ba105220ce2836c3050199410605982350ce20b0c30b842b0466155c2aa8bf919760d6c3368c8705721b943fc887d0c621a325facbf50ab6325c5fc835b190e31f4818c38318a52fd61b683572062156c5fa503198fa156c5fb838317e140362ab862d06de1c4a7f8c03f054a5c227ded39f2daa44e2548ca910cad3e9e25a939e9f470a9cb8c4f9f8ab2599a7ccc0412cf93dc630782770c6e195a77fc3651dfd19c631e86709cb311d472c4eff8aae3bfa7b6c137064519c62ab85550c3a19c27b2c053026202027afc0432e293d462ac803d1ea13d5601d85550ab202ecb514f51838606227a2cbfb035a2eba2b5c5690ad53d0e31c9527267e1aca6dbd01b1bb60b3c7de4dad9b5a0b4416a82c71e8936b66d68db7058a37426d6c2c905a636b279bc2d105aa30fa799c40f16e13cc62c985088a0b16fc2b985050b55399698794c91cca0d2c7534f1d886a2d9a77fc61f0e253bce3369533227e0ae2772c0270272020276fc16b0311) (ReplayFast.packedGroup 6 0x16441b2859f079613b4124804101be0aa4aaa82c3196e2fe465d8cb10c260e0401784c3112220ac0bd855b0876305c5188cbd010a118c0e58c87192e555c321903081bf033c1b283cb0492010406f43eb826e1e5cb1240df996e2eb45fc8cbb19620b5409b80270c26130c1c0889111261e743d480df000a05ec03f43658c46015c635838d05ba196c1abc25d0016586a124c05718d609bc124827904f60d5c1b282dd07d50d96124827118910d5e124827b04e209e42218bed06ae30b45d194ef186e156c6228365185d110e124827d04f609e402b8c6b019e2ea42438bf9192e32d41b483cb088632f2243c2d906c2555464e43eba99e2ea2124c24918c90e0633484c30d0d0926137804100ae31ac124838107d60bec32183591e6e121c142828718fa0cec5cf8bb5016204b443b87e10fc61eac40084ef0206465c19244878c860d6479b82fb18862f6409685dd1126201461f8669064a12fc61b94ef07d20be424344bf897e1556309868686b308e42ab855506b1177609680b1005e08e42ab85550f52177461b84bf0ab6037c6228f370c4a19cc30244bf897e130c61c86d5187d17763d787a9025a02c411c85570aaa53bc3108ba30c0a014c33981051e6e13e406f8c39096a11021f5c3810bba0fac137860b050a0a2464e85df1835182e2ee826f187630241498c2d0bbf10740e583c487d70e041f58643185e0a2465a45dd8bba0a241438bb28bbb2e8c14a8c3a87d70e04137826d00ca0fac617448798660a1c5d743eb850e2eb21c0c26f0702317402b8c6b04de0fac2438bad17720b6489a87a31761121e1f5805718d60e041c6824904de0a4414a848705b20d8489a80b2890f033c65e8cb50796110e2ad8cb087d70dbc1b48bad0522325a1e5c59f0b224e7c89c848509d50e3611c85570aaa19cc31486048703190c1c08291052a32741b08cb48713156c66843818c860e045d9829317510e062f4826f00ae31ac11c85550ab200fc032954f04b9092619d805718d60924020826f07022e841488bf706c22fe21c0c239019e168c2d0859f0aaa15642ba85770b2200fc032802505f60be415d972f0f1208345fd91350c5230042f284ed05aa2a541fc8b30849308e42ab855500622fb41688289050e2ffc5d082fb0c8653bc5eb8bfd016204b430d82490fce1ea406f85e506b319cc96d404180ae31ac2ef804117da0d64138838086b3177c018804117da0b441ac8bd706760f2c120438185fa2fc21acc057060631aa020c05718d60c0c020435784e23b4a1a8c27d2a3501062ef803106b2015c635833b07020b0c0208231071a0d445ec8c2f06ae30a4058812d00b20b840b28c3f071209ec13e8ba3187653bc61b842b09861e9a1c4c12d0162450402c8231229a1e2c2f1952486a30b0c19d827104821f8c40083eb17c20d445ee83890c310fae0968322871b0b0c6168bdf04e202c4096805904821f843f187ab1002040c8cb915c80830e0416185df00620d6402b8c6b0bba0b84305836505fa308c6318bdb18be02c4096973b0fc21f9c3f187ab0f521e7c40080df132212d42618c5918ae0e340208ba506020a1c029915d18aa0fac081438da652110c62d8463090e0a247b28ba48703015c635838d0701182e17e8c50871b177c018835900ae31ac653838d04e209ec13e8c2f18762e8c1b294ef0cce31121c6c67904720cec1c68693185e182c5f046938676155c2aa836517d2182c6228c3b0c7a181431086678ab630da305c059025a02c4168824106721f8408887ab00e6465c081438d867618dc305835106ca0e345ec82d12a7e044403983e90c330c045f1438d871a18dca9287ed0fc6368c6148389060230ca305cc2f17c20b44120916f2a49177e02b8c6b0602177c1b0835300ae31ac17e8c8719560e2462945df80ae31ac1ac85570bbe326464b95cf05fa32141c48c508bbf015c1808c6a86b3015c635830100ae31ac1ac83810aae0e0c1c28cab2b9e32222eec2fd18a50e0617e8c6486b30e542ac95b3072a155c2ac978900ae31ac2ef830305860e5433c823906760d642ee860b051a0e045ec8c231876185e0969142870331ac11c86790bba0c0c4e387e1229a185c1c08c4f2a3632321c0c38307020c0462a461797ba0e0c5ed460b80ae0bf463545e59802130c5fe45df872a015c6358679047248dc1bd82fd0bba0e5425c8f370aae1554312956a8bbb155c2aa93a889730abc1468338879704b48be435786ae0d446164031806200bc5f64057a46e015a1c6c60f0c16311202bc057192502ce652855b193502161ae83571979015e16380b306760f2402b8031010a2fe45fd838d06ca301430c82490fc244dca968c03060e2fc413885dd06162f5a1c6c08500ae08f419582c701660cec5fb837b138e1f8489b952d18060e0c5f882370c8a0e346268c00810b015c01882c7016608cc19d8165010a0f2ca9687f90ff61f94120824904de0a2413885df0c321e5402885e509723144aa28c9c89730d9425c45e598a6551465a44b999be073c63143cb810a059402b803107920b1c05982330676185c1e58ca31976332c630841704e254342ee87e117ca44dcad385e5183a1e2c1008055176e072c0a6822287970f241e58ccf06162fa21e5c031058e0cec1e5828904e2316c6288c531dfe318c30c82490fc244dc6cb86cf18bd)))) (q (q (ReplayFast.packedGroup 6 0xb4470d4a9587ee56ba4ecc5e926a1271e1b494c2926b1d0c37487889267006ca6f47a7926a1e9c90e917312651e9e3d389359df63bd419e8341067e3c4c75e96231ca124ce77d8ebd0692394240bc5b125911e9e40b9745066e00343d34817809242f42f6825e816b40a47c380b506960d2485391731d5919bea50859710c118d61dc8111015902e610d809503a5016e02d93eb1511016e91f8933126a0fd439a81970b761bfc71291e72186205c0bf8175116e22fc19791211022582456c8853104a0f3c33780b900b618d42ae860d265926461ea95da92cf086c04e9717055a188c15948fd82f643d456b48df81ae467a45dc3bd2946074a0b9c1730b91224e29285c9030221c48ce927c90ef36b47ab8fc5059637923dac7d124cd0e3e909838f02e23b02205c7b50815217e8e3967e909b37c47b382cb1fa9206619e83411f21203e1968ae68ff7062c76f83768fdb106499147eba1b258723f3d0bf23111ebe9268b108f530eecbc547a786ba57fa3d2c613006610ea3d1c3a7074228b23cdc60f051e42ea3c7c2830f1d1e562d884ea8f1f009c3f5477b9052369c76e82cb1d851d16239899885cf18a417384dc8dcb0b240988d97227a0c8a30dc39b2c6d12fe6aa8d39079235220b7c3c9295902d68148f87067a413a027d67323cd00be01780b5289e100430d87430e7a16a436391f128c20ccc2bf818b297e05bc21083e3009e07de11b8239061d013e3a286c70b52244c00c81f723e21c6c2bf874325ee03f434684bf0dba56acae986210aa602b4076804e83ef08d425f862325ed02d630d802f03ee02d2349c0cf2ead07de0c581f68ccf00e420941f78e7a1654a5f871124ea07dc50c83a70dfe05ec74e41f7a4d2199c91d8a7f22f2065c4da8a4d03ee2942333d3eb14a512fe25f92f68c3702d401785a91176186c39e923f2ef64bf230dc595005e516493a89650b5222ec5538961016a1d0c3a2873d0e5a0ffc36392f707ea1c4437f907907c61a6436c95ab2ba62d2457383a522ea34b445246198e46479a305cf73067e3d9a017c73d016a00bc30595d125be4bf45a1460b816a00bc305930324d2292a305d1790b2a161443095b1246a4c0c59f8b4113e217965858a9e83530f7c0d4435987320d622efc8812e591776366893e8aab41ac20e907a89df0e6c82144bf8d321b62221c18b0e2252fc1cc81790e0a3a7205ad27501690e26a399042816b00bc39e8b45016a0e2455484430e7a27d42d494a114aa513c5ad8195097e0e9c99585c724262d2c43990c10b922d4428f852b16ad12fe3bd93b488871cf40178b450b520e24a308aa8871302d439e802f168a16941c48b4b088612fc52a819307ea13bc5ad957b0a362d5c29886c50a6715ec3c344ef84421306a5f8424897f1cf40178b4507122d2c4b3859528b22d6c0cb83f52af6144c2908d4516a1110e39e8389169600bc5a2859513ea110ca2c8b5b274e225a243c00d0151110e39e8a55032627d41c48b4b03de02d40178b4508862d6c11285c7072a1092221c73d07122d2c52a89f50326110c5ab94852c15110e39e802f168a110c5a894c70ade4eb2221c73d13ea0e245a58b2914a90e2639e802f168a1cb42ca838921ce160cb90945916a217444fa8a5511fa14cc5ab43898e7a48fc5ad40b58e7a00bc1ff8b44805f1cf493a802f016a100c5688aa8816b1cf420383df016900be39e840707be0e2401744418e5a4eea1c4c403016b0fa483d402f87d2110405a873d080e0f7c3a1833320963304396802f232e47b486983830fae3ec48ce83051b8e07a205ac73d080e0f7c93a8cc107121cb42ca80b50b0a56c44e49179246a2a9468a8aa2816b49d41f489d9154d00be8cb91ed21a646441ce87d7233a46fc42e81e90e9e02d425d802f05aa1e92220c73d080e0f7c83d43898e7a101c1ef83a107110fae19f8ea887130f048304381ad7a4a0a1b7c19d0426081a1b2c24f05da0bbc35280f086c314b4254936b26350d66196903c86af062c90542498c2a54d434342418c2a540c43b40578e6a5a1c1e74041840205441144031997e0d5c1b0804100ae31ac1b7803105c233ac603833b010a338436f91ab08c60924b31898b048109262ab869709aa1a6c386824199ae156c67640858cb60d62018c04106760924042803106ae0d8412087e310021fa43cb8ce706ca185419d8ce119d646ac334838108c6541466b84b5221a3db45dd436f86760924042803106ae0d8412087e90f2e010402b8c6b06720b8436c836599d6339c30a866907021a1c66b84b5098218842208cd886c302146244357810a0b44624423d80b2590206fc12d105d02ce16a8cb6810b32fc042804100ae31ac2b9857506de0d8405980df071a51e411e40df81be336a11ec2d90c520d5a06fcce50e3e327a059c0cf0b3e16443408fbd05aa02141b783610aae015c63595cf05b2092402080df0166130c6688cd50e3e326a059c339047a02cc1b28ce919be3354648863326b611d45dc829b0706237a1b2c71f0711037e5ff8c050e3e2fda042c2490082015c63580cf0b3e155c2bb85910ad20d941e584ed010a0b64ae7836f06c255540ec80df05aa0ce414e844318062e845fe85e50cd20fac2aa44438886322c64d838318ad110e2618a410ab602cc0d68bb881bf033c1e58c0119a6156c6724085819e) (q (ReplayFast.packedGroup 6 0x3e1c0b7833d0aa913be27786491785182e748860b1cd91ece838833d20a1192632482d3191e0cf4650464998e60cf463744efaaba13bc62082d5184d13be19e82d7191d0e5e0c58d78866f2a741968f62828310741ec83d7174a0cb4277404b8fda0f641eb89db0282012c58a8aeb12d20c6455589f70436295c0c9817b251e1f3490981af05224b62025c14113b61fb420e83d900960e5c3248a3902f20cdc110811d160d0cde51c817906720cdc1cc8e631b160b4c07a869b1d351926108821b151a0cdc1d6d3ab03d10e5e025814113b61fb420c83970422086c1d68319047e275c0c083f51ccd0eb61cb82110096276c3f6841907b22a741fa8bf08757503433243978096276c3f6841d07b21d241cb8143167229245ed934c872f060411f8e6c809705044ed87ed083a0f641eb804b0c920eb40c5821b038623141cb83ab13de08fc16a92a50d363dba324c9db0fda0f5c0c5896b25c5012e025821b09db0f5c0c5404b87ae2fdc0a089db0fda10741ec804b019e0cdc1d589ef254a08fc16a869b16960a447b743ab826e34a41428d52866f278c06b833880970f5c5fb814113b61fb420e8337072e278c0258b030316224ca628b06809710740a0833707ae2fdc1cb83d90672263434d8dad225e13b4025818c872f0e5c6d8828719f10e5e142829119e10cde1eb949c828b1924a06828c8283276c3f6841d07b20f5c0a083ab0f660e5c4f180d7028a231419b8171008607b40c3896b8f9208448908cfd15190cde4b583370302397c73f834b1d0d25ae4b589ed1cfe0d0c7fe49ed86920cf473e496b9e9a3d2c72f48c5803600340774397883a0f643d9841d047e0e5c7a647b386723d6ca5c901116ae45cc5fa43ab8436088410a83ab0f662a721d5c3ab118a28e40c992cf25150eae5138a8d07564b4a462c23f259e3d323d9cb3914920ce40c988c4828b36bc6ec833d06960d246eb8de722e6361a0a0c9db0fda10741ec83d7162a2bac4b48aab0f66531410d8b5d13ee035c0f487cf233a1edc4388897169a050407a8b531b5e3764292828b028905064b581410a3e2e6c5ac496b81f604048758b588f67276c1eb87ed07b22c544b48aab15d6107452b896b0b5e08844fb80770f66439c05683a31a791ece52b8aeb13ee01dc58a80d701ea2d4c67b87b3015a59645ac496b87ae276c3f683d9162a25a4555923f16b925a64b4896b042a08644fb8b5d237a144c28f85250a4e2d645a989ed16992a0620c8c3518660f646da86b717f62f624edc41913b60fdc7c349dba8ba10741ec83d70e92276c0a183391622480454782111476431c43983b510da5a3c80849dba8ba1ce420c83d715c21d843ae8ae5165a276c54083f917960b1463c902718f61f9c741844920452f2e06783cf2d022052596cae115ca45dc3ac8761083a0f645968285058a0a1c6338c6b183634da596cae115ca2edc1458c830eb21d8420c83d907ee31e460d8d4095cb2b843ac8761083a0f645728b2d166e0a145dacfc9059637a2596cb2d1763320464194a8965b0a141688bcb179252a2572d45d0e7210641eb89db15020fe435b82b717ad276e10a821913b62b9c8de85250d362b8a570d45d083a0f641eb8c03165a0fe45f28ae117622a0410a821913b62b9c8de85130a4a147c5718ae5131a4c6a5d8c285172f40dc16b8de895c31074a2e8c03165a2f941fc83d907ae2e5c570828b1762054c6a34bb1965a0f641eb80f5252e1cfc3a0917b2b922ec4077801b066a3a2c1e48fc89763010c01d80471a12156c6a14ae19502085410c80f513b62b9c8de92970a3e149c2d28ae50e562b825cbc2851502085410c80f513b62b9c8de8b970a3e2b92596c41d08320f641eb8bb1165a4a5c5da8c0d01ea086c0a99203180a0b4c1428d652f3e3aaa602cd411d060a2cbcf4bb597b20b5c8124b2d88320f643a08c0505a22ed459680bf2e01301681282d7059a30348bd8fbe980751743f6841907b20f5c3af875718060fdc6028c0718260a141458c79204a350416b8c0d1837054c9544c139502304c110920115cd304e540977713b530365968ddc980f084410a82192e3a0a14139828b204a3e746a082d700ca029401d8ddc976b0b4c5da4c0599920b4c63d4297852e4002601c41d17c92ffe0058e8e97fb02fc8c44bb99b763d6c1638f488fcf1d641ec91590fce2ee48b64bb7883a0f646538f73202232a41628bb71fba2fee3b0875929512fde0e1803d030d2fd61a5828520752fc62aa8ead06923e1a5f4c2d518e12e8615b82c517412f965db901097c70d2c1a68e5f17de360ca5482c71cb92f7e1a48e8705a20b4c1628d931d6245dc73c4bddade22f6e5ed834b069a39b25edce9f069e3dca5ecc2d105aa3e125ebd30b19f90a5e7b0829705a60b1482691771f9d137631184dc9777106485385550682413a5dcd4bb042a05a25dbd07105a63dca5dac2c51fd92ece31693a29763402c83382d31ed52ebea5c8fdd058a0b241638f7320e206c46fb4ba9853a48a25d3c03f04b12e9619983310bf2006c1604ba38b1e166c3b14ba1973e0d2473882cd1d092e7e8078fba973b39dc73882d31cb92e6e34d8b969733011cba14b978d924f1a5abce8929720d241a68f5b225a40ea5a8c0d729cd2d2e5a582d305aa33c25a5cd2705a23402596ce0705a636d256bd4b305a6) (ReplayFast.packedGroup 6 0x109c17c80850daa056413f82b30672124612e94e2810b1eb446884210602109cb0d801b00260324a3081a5018a007c0059177225e1a24ad185c5080e05749a386df2aaa021431f86e903120dfc60e4085aaaa1a2411c84910156021432d84610dea1624aac858089235554ad584910906155c2c08c27aab21bd2611c2c122ee106c009800b018a02ac0ad4c1d880e52fc21382c122ee1bd4005960329c5306e36e83031eba057a60ac4070842108ca7088579b661bd23d6c7ad10ae1d92596c04b11a2080c17c8b2d2e25304e0888664981b0c042104a51817e0b02069c19324de5afc1ca884b0842448406948d187b21a7435a946111a20f6452883e7084652fc1ec869d0eca4f9c3848369284a055c60386dc94a323441ca83d90d3a1d9437b811107864f9c38483691a3e301c36e86d90a2615442a7853d0c9a46645284c0784722f8a602c64d18072f8c36c48d187b21a7421084270442085418086dd02ae15242a7853d11a12f4e27d8a2291a30f6434e876508420c0436c94250c9a1b7428995a307ce1bdc4688a5111cf17244378873224221b467e95a511cd29465288bd314e6021c5364a5195fa299caa38ab892831ce45eb48d187b21934ad1869d0eca1bdc12588d1032e065451188e79646289a468c8d11282293c52888e7149925068af894097f73da47eb82c520112fd636e863d0dc12fc60ab846d0c7a1b725f2cf95058a3e6a49dc42f169200621c0c23b070224ea5f1c6c9003255aa5efc19317b75eecbc84bd98e7221aa5e9d6bf109644849288ac5157e021c55c4bd1a03e380c1638fe8979f2f3c13e827b19fd2f3e67982951b810a0e67b8dbf0506378a5e5c15925e61b825e1c15d06061b725ddc2c71c092ede63b8c69058e2f3a5d0cdb717422edc1638e00976f3f9c5d0c2d5059237225a7c1b1169e580a5cec01b001a03da0a0cb9d1742050472f4b378eba21da1c4c481166e0b0c6bc8bb72d922f8c1c44bb786962f7a5dad66d06712ec61a283471cd92e7e19c8ef11d9e2e6c13e92291e512e6eb348ef0951f2c4458a9201151d2d5e8928259169f00fc0ad48d5818a0c0cb0d88d505812d2e0af815b0a9e02ac009806505821af418a4b498a7a142a596c11100d52686ad1971328ba29ec4768acc931f003c010818c92d3153c95947d583024a7c2bcd0f729350e261c48f5882df05bc4c74337809615e48fb8969066e0f641eb87d514322a9c60a968b03d22a8c0678b2c8fab012c2bc91f712d20cdc1ec83d71342294c3ea91f7019e03745968b4e934348044d04b2d8a921cc434d96a7245213022bcc96913420cdc02583d7169215e44e4920113e515e606b97770af22a9a3eac7d516592d262d794c527e64fc450c89b514a22c2c5274b2d99fa2a9a4d0d5a3066e012c1ec83d7155633f43eb89a1258d127603a849c931f2e7c7a640b984b2474c05c48bba29a54ca43bc829117621dc7764969834e215e1eb94bf10ad256e01d80f691ab1b7436c854f2b8d22ee4148edc90ef0b14761485780965612260c4c1131e3b0c1688da689833ae49d28d9a866f0ff419b83d7009613023f6c03b135a5ce2327c04b1b3112066d68876866f0ff40ce94c500960f5c1058555066e258442b812511aa12044ad4555824a006219bc19d0096082c8c59471298a56a41eb833716ba215c03a924513e6231c46480d7233a21b40f581711176247cb8e92c116910cde0ce804b041656a41eb924910ae04944fb848116b1012e1eb83d90fda25a410883370aaa086ca62804b25362cb44e48aa701ae546428f8525154a193c5514b2d87ae0f643f6896904220cdc2aa821b19fa1f5c8ce91552cfe27da2aacb1522aa2a3a19bc96904220f641eb804b0fea1fb420c855528ba0cda2aacb2d07b20f5c02587f508320cb48008bbb1766155416a8dec965b0f641eb87ed24ea1eca572c3f7066d1ece1fb87b3162925a64b483f715ca0f5c0c5841d08322cb40bd8e94965b0e9c572cae512d20f6420386f507ae106439c83f7214a20565eb83cf1432205410a87d12cfe26d2572d45d12d31fb41eb83d9080e1bd493a8a570f6625a4b708aaa95c30b1c73e8e87068239fa540ca811cea3f6c1a38fca95032a0473c833f1fa52a061a683411ce527b673882d51b091ade7e38dd305aa3fda324c649058e0b3c74246499b0e0b246c84555809610641ec875d0aaa505c755833f2099012e3f683d907ae1d24025864902862c549248b108c9319244f686b7019e012c3f683d715c225a41d68aaa8d6f2a0416886b695c327b420c83d70e723fbc15b9769079d1ade4f6841907b21adc5e88c0d17a62fea4f6c3d70fda012c1fb87b293b70b141648f8e92d70b141688dd48fcf2ed47ad4649990225ac324875d0ec2320c7ad8fc9059637a43f38449050125ae32487590ec20f645d8487790ee25ac16b941e92d736bc1668dc48c9319247ad8fc9059a40da324c3d90c920f5c5d284192979224e34d80f482df3f640b747b392d25082324c04b0fda10641ec83d7176e15541fb8b148097012c1eb916507ae012c20e971117b90e266dc82c71e8d05be79f82c91edd05065ce82c91cd1012e0258141083a1064305816f1d16324c64a884d0ec21f9a025c141009609bc20e841907b2101c3a494b902de3d9c1c48fd50696414c3ae87b30cd618548a8416f82de))) (q (ReplayFast.packedGroup 6 0x18b420386f50e26155c5db85aa8cf326843168359046a021c0428407076e532c38484270dea2e84344878f17c619e23c7c78f219926861ac80870e621d944d0804d13ca4a6c2a780a1256a0edcb5b815c93431d944d0961f06ce109c042840717361bd24d0c3590222021420384270dea24ee5e88b2d2b4240523c7c42f0862006429e940a8cff10c449d4359a3524f9c12e803f001244d40438085080e04a41ac826d0c6219fc81089a1058e3f9469c878f1fc1268667d8dfb1bfe1e3e23a860d052a195c8b183268cff101c37a94eb08450d6604391a927ce097401f9135080e0d6419c86f51b963ca21acc08502522cb46f490151a7e3e6c80c80c188ea1e3a043c085010e0d64aaa89a11476030413f841b02ba2e845a7954a81832d2c0438359134208d49ea80851752558402281492b1a196c14e91eb239e03dc060867f0eca1b3c188467f846a47acb2f87090d122f8c33f4ba9947602145cdcb2d20412d3e14e894096970d6451d93d5010a2ea49d1902117761fd47eb8f9507063f32596cbbb1fd528ee043835922462686aaa842704fe058a4a0c64300d1239e5f1830e91a33f748088e3b1f520ca49e787fe9147228c1458c7d0a6e40441388fa88a6f09cc29b48a39ee63d6c14882791a52215e63e8f3886b302142038359084e0e5c37a481585163dcc7ad82911a510a2e1458d53050a351a145c28b24f116267f182c5202d0d66042839706b112463218c7d00d205821cbcfeb2c8e40821acc40702220ce437a8b9b18fa59b216fc42f0862142400c4087810a1b54043815702aa109c13f82df1e822ed216fc08702ae109c0a586d3010a0a84188427f854e5582043c6d50eca153c0428ba1010e109c13f82a72f5d09fe21393d50222304c19c86431735021e36a80851742448a042c27f00960d6446884070dea021423686d9184636ca042c08506b209fc4688c33257240fc36e408584fe012c9ea864d11a2101c37a83590eca1bdc1108815010a30cc6d995551786153c29e8c2d05be17cc6098397074e29b4539808714cd0e5e8048df305aa417213fc35911a209fc1cb83d727ce0edc3b2870911aa301c36e86d90a9e16221cbd4bf04ff47dc4688085084e0f5c13f41a587ae06921acc08511a230cc344849106b247dc5a582c107ae03e400596e7174a0e5c0d243598922234434495a30d2a205404282390096088410a842107ce45dc160800b0036062418082f906b256cc12e86790daa0aa4b634491a97e0edc1eb917711a22d2c20386f50d2a586c0058490902b10bc21880190a7a4e123d9c0bf22ee5c043b4474187ea0fdc56646efa2aa2ce233cc6df02b20aca1acc2b7174a19e41ac8bd28cf32a9c4a08b5c84ff26840d2c3371621021613f81a507ae23445d2804b010a30cc0c586790dde109417f8741169e227c36c92f302b51d061eb8397066e1d02377c1a507ae52fa13fc8d1034a012c13f8679860219e4212427f834a1d741eb86d90c3e50640d2875d0db2187c32681a500961d7460d854f0a261bdc1eb818b18262cb421283e72b46239a0d2c8d1080e06943b2827f0dde153c3d986d927aa506460984270dea055c6d98c2d0e251ece13f8c0c8ddf234420386dd060640fc0ae815f1796215a13fc1a50eca1c249f3808511a230cc60386d90dba144c2a7827f0846109c17f81110b13571c1608a510026002c61a427f880e085437a85c910de21c4890919d2d1633f450f41a584fe164c2c8858f010a17144688c330d2a2d2c3ad95a3042a586c009800b003603140d281890dde307412e811121e60de42c4910b114616042fa965508c11bbe20386f5056e2e941308e8d14ae1ecc39c881484ff09fc3b491770ddd1d063058a3a8ddf09fc3b48b4b042a234434a87670472101c897961b0026002c00d801f019206942b587410a9e14f436a81590dde305412e94e30de9305613582b105660da4b01474191a244bc3b4961b019215ac5a582150026006c0d280c5003e002c3b38239080e5b1c9a387410142521c377c6890d2a1034b2f84610aae098461386ee8e831da434a825d01561d042068557184e16aa3a0c6c30cb21b7a13fc8d104721cfc3a097010026002c00d801f017e3054206827f0daa56ac32d80ab2d8d09fe60a8b4b11a208e4b80873f0d2a301c00f840d0eaa16a4a30801b221602fc0058741010a1b7c2898159186e106c17c82b304fe2a6c4ab89a3145530deaf9826b04ba1724437912119fa538c50b4c1591a25c0405f801f0b5251843a0873f0e7a02143b28c370db20c0460a4c3785be36cc5249201142d30d6211842702be056c180854f01560aac36c495b817e256a619c5490d3644bc36e903f0e0d0b7e3b2862d0472181432d82df04b930b62fc870905be5052611c76518461c24606d4bf1819308e3b2862d180d2d2e211842711a21a248bb82c1018a057c2a7811118451eb62608b9e8cf3044433c83031eba0b040058b4a810b23443d68689010a0f5c025917b2c36004c00580c52c06056c0af854f0daa02ac088962f0849021646887ad0d2a101c8bb961b001603140428c2d02be1bd40888490985b021446887ad2c36002c009854f185a04440554c2d8f5a1b4404288d12c36031400591770d121a540ad841b2be6307414c825c983b101c37a917729c502163d688d12c36002c8bb86950842) (q (ReplayFast.packedGroup 6 0x56a277c31307d60cdc10d8ad507b20e2491487570ebe187c32295c509de571c3f54645882e571c33286432be50c4e1c495c722f50506035821b15aa0f641c49229010a0fac2df8337010e1b4c2408e8b0296050420b83128b7f2e94b88828309010fae10d8ad507b20e2491494c507d6105c991970f151e116c19984918bda544a22dcae52cc1021e035838907b2021410d8ad5298a1b845fa8c1b245219942f6861f08b6105c99184910666021c19c8fb308db5c3c5728a8e88b72b541ec922907d60ccc19b81411d150fae45183388713086c1de91b0818f16c433297270c3e51ea042c06b043651bc04280eb15aa153cb6993a318661a6c3988663092221dc5cf40878b7e0cda042c06b0436116c4b4406b80d60f640429411046a1a7417980e70eca021c0ab8bf102921b7433f80c72bfe1af4b2f40c780d60f6404294110d3a0bcc04387650292039c236899b0c9a085437b80eb0586101c094826f0496198c14e97110316234406395a312961c8458f8d4d114a2a846c7899e818f0fac825408780d60f6404294110d3a1d9417980e72b1e0444b7f406b810a01ac1eb804b23ee021c063864507123b1c77c971122ca3cbc1a78e5a8c8b0f5c0d292492b462c521c4c04b295e0cac025841728750b2e40c8f73068a41ca0b7c16f07120b2c5dc438997720d141628de682df2ee41a28dd305a20d147e340c780d6021c042864f018e01ac19b808707ae0e24141816f0d36480c0888d7882df01ac1eb83890506031c19b8087010a3e347458341022205ba1c4c06b010e012c0428b36818f01ac19b808707ae02141c4875d2e223a2c06383c3028305bc19f8140871301ac1eb818b00d60cdc04383d7010a0e2414183c31af116fe7c68bb11d150a0e1418332871312043b0875907860e22276c0190cfe16fc08b93bc89933cf47e9834f1ce50a0e198873f0036003494c80f6818f13b4035408780d6012c1eb8085080e04a494d87f5010e031cbe3922904b2527c5ab91d3007e1b641848b9f066e00ce14180330d6e13243228fb9068e39c2264cbcf1b890a0e32484c90f1e0b2467b8dbf1bbe378c1418d108f1f38641a38dee89930b1c1679003068e40d2063c111018d00ce2648fc1006619147e28fc31a6a3e4c30984751475191616a8ff51f2e2ed469d44c99ba2373c67a8dbd1a223732063c06b07ae4a6c043804b010a1094063803f0092058cb4e815b09921b5418282b28993012c3c78e5b1e5636ac68e8f051e42130c0d68a40818f01ac1eb929b2852021c025808502520984b0186230db21b840638d7d029e012c264878f0c8a3ca23c7c04b2f51191671391431d9d13260258ef0818f056c1849390810f01ac1eb804b008a44949d181b10c461b64370815502221094183939080d7021c063806b008a19149f3825d076e109c0ab815309911916b0194150ec9132637086df03620edcab294ca896719f41db81b080d71e3c0358087018e12cc39884c915f21b7c542864511152be60ab8eb8899302143c7806b1e76021c06384b313423d0434a868129ba033c3988a851a422be4289854f0a7a055c0a5938b084e108c7148f53072a0f9c30684751d6e132257cc06b0f1e021c06384b313422a1469080851e821a5434094dd019e1cc436f8b4b1d7208843648449092e2be457e940715f52a160a98eb893cb09f433c406b810a021c39880c709662684a6e8f410d2a1e3c4f2840702522c046918295176a3cd403581571d7901ae36f830708924c8c0358f75092e2a125dac2950f8e21fa580d4dd080e04a40a98155028e108c36f8e2b060e3cd4a69867893cb118c9c58f7708e211d47bc81551a451e3e0428087018e12cc4d08f410d2a5374398878f058a2794231938b1fc211c423a8fe302aa34e24f2c087018e12cc4d0878f058a0214a6e8f4113ca153c36f8b0117ca0c1c21181530892125a580c2890c1e04a47b88883229a546c71881471a7200ac51d49e5810e021406384b3134253743c78289058a183c7a086950e6204a49c58fe10072279436f8b0117ca28ec7b88d391106051c8a6951b1c612c06183932300d63f7c542cb0107f62a124f2c1571dad1e3e0438085018e12cc4d094dd0c1e3d0434a8681019e1cc4094878f13ca34fc0158bb50a26153c29e81572716109c211839507ce405423a8a3b09932bec5178af909420654264883b10120e425dac085010e031c25989a113ca34fc01594dd0f1e183c7a086950e6204a436f8b4b14762f94322c64504da2ea6004801301ed2d2e231847708ea4e2c8154a3b80aa18dca3249e5810a53743c78f410d2a1cc40a98155028e108c36f830717ca3b443078e330b123adc2318471271640523c7c277051e1e3c5f249a1867226844f2903304ee0a3c7d0878f8f1e351a4f2c289050e09c46b9878f1f6926867c58f5b052a09f46948f390f1f054c0aa8423060e1b7a33cc7c72a3512ce0438111096516665ce83348967109c2cc842085170a2c7c58d29052a3d6a063c085018e506c04384b28b330abc15a83072a7112ce20386f5084e044419c8ec71e520a2477840c7810a101c0638ba10dea021c06389a10db218b433c8261007e108c1acc30b02b5031e1ac962d010e1cc44d0862d0cf20984005803f0d12031c3ad8755001a021410a81e30f1d031e2cc84b30a7a1b7c063815c8f1f) (ReplayFast.packedGroup 6 0x45c33f816f034a025c05c87c100d608541e04097846a06c404b815c8173069408b816f00d608543e080850cfe14f4a2281c1046e025c0ae82b50d9e198c6b494032866039c05c82f9072e1eba0e0c2af055a19340388097230623c20c3c18717ee010c0ae41bb8d82112a0d2c06b02de1b2408b853d0b86500c286910f113a1b7c0ff859f0ada18741d5416f8a7a1b2436e40c7847608d474640b994962cfc5a196b3167902d60b0803b02bd021e33f809702c1021604283dd07be1b2434e853d0db9021610a806b8d92045c29e850d113a169cb774033837601ac10d8033016a02e436a80c702c645dcbe183bd010a1a54332869d15aa527c0438395298a0e5c19c816f280a06920ddc06b043602d405c86d5018e058c01997c3077a021434a86650bea1a740438ad50b3105be34a9418818f02e403580332f860ef404280b50d2a199432085f52622086c56a81c103a244cc9729360817302d434e806b00665f0c1de821b15aa527c05c80c702de387481d8f912a7e42d20b7c033016a1a740b7806b2f860ef410d8ad5298a02141ca808706721c140d2cb11161e2c34290936682df031c05a869d00d600ccbe183bd04362b54a4f94e2828b3e0480f82d11c05031e05a869d00d600ccbe183bd04362b54a4f9177018d02e605a806b04362b5434a9419017201ac10d8ad5010a00ccbe180b50d3a1a541de949f2b461b44364814482db16247bc414582de0ef410d84232eaa0c040af8161134202240e081d1186211849b78580817302d43aa875b0d3a01ac01997c3077a086c56a949f0d121a5404386df0a7a006405c823922ee0b040658605002603242ab826d2ab616aa05cc6df00d600ccbe180b50d3a0ef410d8ad5293e02e4034826d0112056c063c397134102e6188814b029e245a05ac06b00665f0c10d84230eca02d437086d90a7a02e40a2858f0b2205b40d280c706b106963bf816f8dd21c720b6c0330eca01ac10d8ad52f8651dc21180b50db20ef4b1c816d13420c04a08416d858629447a0414580d6086c56a803308465f0c05a86e10a7a02e436c8765077a1da4afa85a10b361cfc38e830b018e056cb1c80b50db201ac10d803308461b8429e87692f8602e4afa830b0b42166c39f871d018e056c18083bd1e8250444d040c783a2218a05cc6c30db102d6019876500d65f0c1de821b010a2b549ea94190cc9021e03580332f860ef404285490e621a6c5fa80c68067021403580330a921cc434d8bf5010e1a6c1de80c6810f0f6401987310d3601ac10d854917ea1b74042842502da031a019c03307b20214035821b15aa1d2404380b50172051443b8bfd098102e6035821b016a1094043803307b22b5426e80b90db205b61838966828b086c21281a7080e04a40a2826f013a259c15a8661231e05b47c48f8f1eb634a43098329005a200c400879d10f601fc86b80531e920bfc716416d82da0ca440187e5045e35bc49390ae82db40dc6a38615124e1a143f490390f2e0bf486b8fc8828b086c21283e70672205404a808903760724b8a816d02de40a46418537028a09b20b7c16d102a0a1413882891f5231f4837416d902a3dcc7ad829304f2215c7c540b580660f64035821b15aa531420b83bd038e4c8c8e9916502da0ce4b878a8f15ca359c05a82871f0d05b6035821b00660f641de91d3038e021c0b69189017e21da0b6c15b11aa1202043c03307b201ac10d8ad50d1203e4b0f8bff058246248b28087066e05bc426408780d6086c01983d915aa02145ff9189010e071c0b186d522ca105c99183bd2c3e05c4a62816d06725704b878ae4810f1a241ec80f900d6021410d8ad50066587c0b894c5010e05b48b2814082db0f640d28b0f08722c320a0c2cb20863d9c1a59052810f01ac10d8ad500660f64b0f868917fe0b048c48d98806700cc34d80850d120f6407c806b0712086c56a949f028245ec141816d06720fac18980871af105b61ec838904362b54a4f833712ee0e24a4f821b099205b41628e7d069e40120b6d49f1d75050601986890d360f6407c806b0712086c56a949f02820cdc0b68d79082e4c8c11f838904365c3c4bb829707ee3bdc546423f87b201ac1c4821b15aa00cca4f8141066e1a2434d80f902da08fc25c846d17da30a41a38c44897330ac5f78347188d11b60a083d900d60e2410d8ad50066527c22dc6890eb21d843f58d9882db050401983d900d60e2410d8ad5293e2e946cc414180661d843ac83d900d60e2410d8ad5293e1a2434d80f9010a0ce41f5831317ba050420b96c906661bc419885f5002a006c0cd816d04da222c61281d10b02218c99d85052b7d0c4e1ec869b2cc62c3c8568b0c828301ac1ec80330712086c56a949f0c16021e20b93232e1e116a019c06b07120f6410d8ad502821b640198f5d12ae0bf43d6403382821b64043854900d60e241ec821b15aa0c4c20b803302962ea4aa6830c806701ac10d8ad507b2021c0a086d90626105c991853d0712531420381290972056c184846d066e120494d94c30fea00ca236c3391f66222c3fa846c8973070404a81d1029e09641058481151e116cb6483332e221bc42fa8ba310c50c4e1c4821b017210940e9830702aa120425c414180d6086c56a83d9071248a404386d3010a0fac19b85bf02820c4c2778d79082e571c46a95f318fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28d41e7824b056e114c53c83db2821173e568924d0b9e0c6c53d92e7144513f627e8a728b9f493418d927314f1131e29c88dc8817151446e431b95a2251418d43b3a156159470a43a9a21a5ed4042431b8636173c2a8924b0ade4be418d85cf23ee0874874840a8637173c1d9874b0b0a438c18d83a91392173c92585130b5e1d244109179246a5d8c4e689d1139e050c21a84a12d160374263431b8766173c3a485af07521d2c871882122f2161491a87bf2ec6050c18d957501ea37a23dfcaa511e21efc55147df8636217a3a5c5cf0e7a101c8ec8adc8767173c1d9874b21c6275a3a5c74b07651556b7685552eb91d2e2e78585104248d4871924b081e2af429c80d9086a2b243ef81e887670eccbdf89c28767173c3a483b302861cee06b831b0e950ece2e783a910421cec5a68a57133e0eca39dc5cf07b62084ac0862b0dee103c39d91e913851cee98980d912ee29aa265c55b0995173e1d0920f0b9d19de13588e68ac31bfc2b045cf95a219dc93985cf2412161450989d522f248d40ce8213141a2184b278a09272e165c28984a1140a5a4410280fb22622a84421807121fe5b14042467795a249cc39d86771032085c2018115284d19de93988d50b9f2b4433b927317962f3c2c292351582173c9334bcf8e762f2e97a84032eb65efc40e919d276a499c2b7923514dd2eee14b84e48cef20642c28677159e084c34980d91b3a103a33bc8190dfe2eec8f3804f117e033c06b80d910a619dc54e4bbb8b0a084c6ce840f2f6e229cb224677881e15742a2869f0ced2066939881887530ea4705471d8e3a2182359c6390d652ede16f94328f87252c3e14a85841e2a123b8c20f0ee12ed63048c3c945305244a149ad8a3228a24a5c42f12951e6e015879a8f4b130c3d2498b828e26b2170c2e113152ec60168da897470884a1c4b9f8c1e368a5ccc0471d911aee29a86ba96af0eecaf84b4b874e4aba59dc51527e92cde6828d1302622cea597c69f0db12c3e38c8f2c961b100c2834809824a1b2429c94028f7f1f7c93341ff893e07fa3bcc739101220448e88391079e1efc3bc494b8bde17fc4a54b0188061b1c08a87ac83231b1c0c844538e6a07a41e784530e9d1efe13182b70f7d2bf68f58b2a95f707745ae4af981ae3812087d45d14a501ae087806a93cf083c4f34ae5809a125a56dced916b5142e285801895b308dc11c830c95ab12a42574a3f886628fa550c515165d1dc62c28770847f05dc983823e8ee315443b885d2902b56d40c183bb013a308440a934302c22a3e00c9116950b0eec04e93989223589c4884a47ade622da51fc49f09c927cea58806a9343165c2d49542933714d435d94f12cbd228e451837692ef49744b3d0f703d1102ebdf8a26873b2c1c1f4839d0815252e5f1843127a6006243ec0dd140d115616b8d9e83331bdca3d4007800e21f40cc845510b1220635686af11010c5e59c8317160d251ea2e89f2922f0be41564911886a421a47cd76d079d23c65508aa2835f06bc09c979091ab5efc4e048d189d213ac21e936486c316b41b048a3a58a0dd2296c52d1dd5218e0ee89c481cb03940768e5701f9215e1168f14909b51745ad4819af7e29f240ac237046a0ab23fad1a127fd15869fe85608fd716e48628197223d1bb68ce88130dd91a96352951e8d4315bc2bf88f88d1f16c439e86a10ed21d9c3478b351a491ea622685151e49102683d840920c114460c287a88417100c105947100321272105c4030a2204942bf820a86f715bc2b8837a8d23485c3488ad28f830a743d7c40306291eb63c387850afe5ca22ccc5190b311dfe01d973701e11d7e60b84cd899a13642d5437b8f0616a410340218476003c010823503120dea39dd7bf14491b36366801923c91bb68df86ec8e630cbc373471d8b2e081202dc05b16091c3e02d8a8a8de30fa437645478a8e4afa1b7c8610b2e0dba376c3cd2eca079a360c6990cc21b82349c1e90b9f46742e74689896a53ca18ec31d1dcd19fe41b82b48cdf086cb5841dba9220bba0cfc19f03b5193e34686dc8c8b0ff433746419bd235fc09a8e148c171a6432f86e08b7f02eca2a81268b370024bc9459981b212845148a3e8b1f17642b8978e8b13484cbd845378d32512a282c3fd084113be06b8daa89bb0de495b82f28993491cb3f44b9922248d2257c6e109ca2e64275448187ee0ff483d446d832e291a230c3fd083d114e3408692889715046a243aba18e43c4b3f434b8a9203ac10783ab02c6071c1a543eb8e764cb40cc845315b10d2e34f854902ee083c599834a87571a7c0ce854902ee03ac107926506970d2c0b1815f29de44aa1c0c02f25450d661ec962a869744e41784313a3d6473a165c5490f850a5e345974c850b03b4af342838a82592211fd1391a3d07fe8fe870683e31504b6941c181c646920ddce052e6a4a9a0d2c2170d9615442cb85d90ae2251a0c3c101032616ec226885903e105be86f920681732b6c9e193c4812f1cd493840858b0a084c0ce81d480d714f408b867f010a1f04035821502de06940c380970172070436481ba83a338ac1a78e1e8377045c29e81bb0cfe143425781d10c0a07fc376928283ff0f0473241d18bda18940e4c3351d19070611c80c70382054ca0d82ed07010706007853d291a05743678d690e1e1a7407b40b98a7a) (ReplayFast.packedGroup 6 0x60423cc04b1cb50f961f285df08f2077452a447983161c4423c43e587ca531440f8a19066e1f7a40fc3e5298a16bc0c58181103e48ec16197a501ea365240fd4c506ae012c9f843e587ca177ebe685de8e035f4470745df85860f8c161866f0bbe03d457c440bafa223ba1f2c40b07ca1c440c5939708f229545278a4d268a184697f8eae88f306043828eb48817086450c930314490f969f88219143246ec512432d82fa043c23c832d081616bc01c86112b620f92308c2c301ea1a841ee8e04881707bc1968039081648241f2d27514950cb6196841505860f9430880f50d423812308d2ab065b00e41968a4a88f3043c23c85850c221c0494a47d5967e10d459e46a180721a82380c0390426087454f8b5113951846161803907ca574438886111e251a8606b80dd13f5184601c8213153e4c0c55a431785860f720bec10f062e4d5c350861102f91bc634191068c23087c2c292750cde27dc91a861082fb295c0be86a0862f043c93a8b5d14ae2aac01c8b47058653141f18b5f033a087c33789f701ae1c4437f8e251c0605c43f6808482fb060494f88550faa1f4c53881eb1746035c4e1410f821e05f418b86f10e022c440ee81428de323b458a4317821e05f49ed831702fa49d493486f116bd0c5e087817d062e064c01c92890e0305e440f431782fa043c01c88ed168d05f60be8701062d1cee41990608e031cec0be810f10860fd438083d9106521364a38a109087516c38083d907364182380c3f526ae208c380884c906751d483d482395f62d6a40fcd8f0f92079a39dc17d007227a20bec10f02fa1d240a1873b298a207c8aa8a56903f0f64a628356903b0fec86d47f596162bc239dc0390e76065c944473ba8ba1a8601c84fb168d05f60be9155021d177e388866f1efa42720bec10f02fa49d42ef8a568c232d4c5858a9316b1177e10f8b5f0e22510a0bec17d00722d140ee8b4682fb177c0be86a08bbf00e48e18b7c865b00e4530817d87f61c02087c10f02fa0cb439d8611154e2d7458883d9034e52fc2ef419183223ec2308c10f02fa0cb439d8611062d1cee3a481430de30f64342c1a70de118460d383d906ad0cb6087832d00722eac5a3432d865a043a1acc32f13ba01f44fc432f80f201dc576432d834e0f040bc8399065a1cea0bec10f06b21a140be8aa7065e069ca5f432f96ba2d6c19785df87fa0fdc1d39054865f2d74397895f12c60fdc92288c7102646fc1e683cf23261d3c19786110cd64914464921907ee06541d3925b072240a431b827d0bbd1cee74f9165208505f608783590d0a05f44268b948de3062c0bd8ea88d0b1a143788aa926be2aaa378c68502fa51745674685a4ea49a45af81a7297e0e9c10c83fd07ee3bf2322c219272d0d6608781a700720f040c595d10e2205ec1d38e9c821f1914342810f0de21cec1088359062d1bc632286850de1043e322810f0d0b1d240a187f5298a438c342481b947a5bd23fac47907b21a4c3efc2191e290c5e18b8b388c8b1914124473b954e5174566424984922a5442646f180722d0ca2e8b7a8c8b06a4378873b0c8a49d454a8aa88e771914567930315551bc63788a9528ba2952378d27514ad1a8601c945d168906a601c95d103511a1601c8684821f043c53d4693944e517450c4685956e517454f44798072292c207d45d14c50c769798d62863703645774039af7e00e20c8c2711f0500e6926894515a21a1418e803903220c6c56689d3081e11e497c92630d425aac55f81710fea2ae223cc31b00721a142078acd063a274c48d89190d8e4be493192cb0ee6512c55f8ac50dba1934289854f15724c4421a844d0e1611e4ac088332e9e2a62342cad100720c6c1d093ed15950c76568831c85e31a7c178431d8d0a00e418d8407025208a40c883a107d249cc56587df15320f6c77d83bb063a2a22342cad1081f0c6c01c9275154d00e64a28038873f061448f4317a8ba2c4201cd24d0072064418b839f25ce0c6c23f9273141d0e7e39d803886671bfc0274317863626a44d5873b14220ccc18b839d93ce077c08a820f033a476c5428c210ada0e7a18bc31b0e7628444d489ab05860c5c1ce80dd0596103a199c31b049349d45ae4039a49a1a4c0c8847f063600e493992e7141d00e6973803924e6254201cd75b03220ccc20181ab1036207440f8811233a46fc436883524ce0e8441183bb049609bc19d831b07d21bc47b58b8f17121b1c34f90690506419c3428b810cd214742268249007211ea411d267063638845828b8925824aec5c0864d0d8e206634f930086675d6c20192e7005e1e0c20383df06361c641998adb103e21b41d093ee8d27064418d89ab1352067440c8a11041e476c4f3811503be497c0ad80cf0d25206618d83e916725d6c40d881d103e20448ce886d24ce103c93a8b5d10320f6c35385b12c8a07a437b80cf0ed61cb447c481986360e849f68b948f7f01543a5c63904ce4cfc35845cf81ae21f227ec24b1641114e0e2947c8763152434d86da8323493418d84070322089c229810d144506464a2924d08a60ec418d840714f60fa408a840325ce1b1c0c88a7907c241dc15b912f195a38f49a484fd00ad114e926831b0762291439d89be87630ec48638879104622a42e743b18b9e0c6cb2e873923960fb49078a53118e0ec48ce8813237e)) (q (ReplayFast.packedGroup 6 0x6f423185410cae227c4348feb08222b120dec0452042425413e90990c1218dc0de8e45128628fc16182db096a2a8a0dec27d090a28f2093cd632132182481080391f060b4c015879b0672104c3f482f7026221a472286571b121c5a001d021213200e418e89cf0006358c233863d0da612248489087097a0c8c72281c7213240844e786d3212218f424490870f422afc979803f046a0ce4b0881bd0772109c2109045024e0bca0dec4830da6424484c863d0912421c25e8cc3197e00e4579892b13ba2bbc28f82751e2a2bc4ab381bd0d8a4274374863e8f430ce484c8f8305ee1e8423195b688cf426481089cf067200e436e909b091e5d1c72289d12b6e00fc17b4003939e0ce402a888921361b4c848813d0652200c3ff87e50f3a44dc4938f83157e118c23380811c0a000c16d8c4d1fd5273e16182d505a63814ab08f82863b4084138827b04f20c747c18d6320c20d9c01f862318223aa484e89cf17ea12242ad9086939f330c65f848f0cca273c588cd812f5a5032016c02d147521fe8a2887e824f02ec03095b729e60804bbf812692a7165c4a94afb8b2a455a57cc59526f92b6e0c08a4a894b165c2524ac9833a0832189c9631e2909d618991cf0b6217b4a1185a5177509ce1398d2f1f4909ce13982752ede3da2139cd2304e6352a562c66b2e5916062c0907f08ee355a2c0c47108e6356a00fc011003d073614d8299159104ce0998e32803f007c69880f0837b07340de858095232b145484ad19cae0832527c66b0c12293a564d56508412b1609e81371bf92afe31e86230cc92af67158e370686387a319c6331ab204d46834ab98de6442a296c52d0ada531a38ec2130e392a9e0188bcc954b3ebc7d5855b1cdd2a4667d813b1ae1224665e8cb10ab62fe2444d145239120ae1699092891b019401d815509191e963d28d23052a3dea3d2c289050e356a39bd7c1230d140e23a85028c6704f40988e3e8bcf05242134485896a135c72c908688cf118c415879d0f4a3b948438485212110ee3198d63096a138484387170c1a2a44b74440998fa358a1f8c88929c5071e0a68f14814b262c722405da132425425a84d700ba10ec3049021096a02947d8827d0c6e20bc7f582db038e0a9419c41c785b60c0420440a580ca0a6caa6405da10e426484a90211982426c0528fb1087609f411886330cd210ac304935d176a119c4468797229a219c2f3880704ce1ac439b832107e2017458b40a582aa00fc84c902100ca0a6c05480a508c6071c21dc2c3133a10420e3c60926ba2ed4149889120c220ac0e3843a93a301844e84aa39fd620be335936d2e590c8e09a882f0646453c2ed400184e20b4c30a8c3d111a22448a687e52a4600044c94aa1860241ea4ccc06505462662549cc3d23922ed43098fb1212a421c321829d090a5c9a204d021081210840394a8589ae421c30984b5187a2234448914d226e20ac8e496e91f62425414e956105b63fac6cb8b4f1c89258e0e5822c911345dc1cb4885890a44ea441c3091c891f8e30786371ee2220c442914d0fc6099c00090ba910f54b400190ba8d67358c84387170a0700b43068f65111254aa21dc43b006e3aa2278c26f007632fc66181552cca3fac278909504fa0a4c7d8906100ca1236bd680a9091a58ca278c66b02aa123c4cc85532b6e019436984f11c8a3ec484d8d9723be1aca079d021007642640aa94ff210e184cb328feb0822140c231848f01e642547228d971d6e1fe489b8fb1110e1ffc0328f152a560c847f8909b060e1022281c1552132154c27885031c8a59c415489990da601944b1499980760554aa447a1897a2662041d13b0106421c01687a1176103ce84c90950c12011405d814b01e60b6c7f5866b149e3ec4529c3090db1293e31b865710d25cb251fc14b291d28f602286e52cca3faa4f4c303213527460a780a88a0700fc0308503055202a24e7c1591e29267e313938a810711dc23990950106421a4bbc1571e29258e84d8fb10cd23d0a31dd29b210d017e31d805f04cd257e87f925c92b31a0ca36494796da10d45b247ad88061b1c3d6494580765842497c3030db123e62cb8595080623e248fc717212923e69c087828e3b067438e489da6920464364889d0b2615b497748f1936e296403d8a2c863b09f4138827b212a0c747c148ef937e01ec53348e7874e1cea391c6ff0e450fb679983f907da2aba46aca6f27b62b02454c0d701ba2822275d12f09ca13ac02384470bd645ea43ec72f125d21e64ac961a90bf043455a484daa822aba421d0f924d516369a08a3f0b1920ce2c2881e904700e40278b7c903f067497d46858072272c06c8aae890320a478744559dce367c1688ebc86af3c3c22a8ebc865b00ec9a580ee82fb043c342817c821f043c161832d06ae0cdc1ee4443874e37da196c17d08860cb223cc27b1e710d5e1ab810e888705e40d3818b08f2069c221435785860f8a196c317021d05f61ab9275065a05f4529970f0901177e161833707c512060199275065a208c55343e587f61cea124c5ed2f3905f6124832d02fa043cbbb884c849309241ab832d02fa043c93a8aa7066e1202124c32d04910d5e1968039168651740be432d82fa043c161832d07ca16bca628357066e177c52780dd1c0a03d4b9089111499177e1ab83370c550d5ea62818b06ae) (q (ReplayFast.packedGroup 6 0x424409e86791c8a040c18941c784f600e400186cf0daa426c0e390908627456c133410386060e5c0818b2c8103000c77280811c0a00ac33e8f8286170b0c6b18e0529c65c3489a8716838f04f40e34307824a154a151c305084504e62c08138814b0294290851716c5078e1d38a5e82cf23140f14139a112356423a907c825b04e40968166853f00e44bd428f834252c2144c42f0862142a09cc1391af508c61ff95f2845f08e417f949682cf38cc09790168273376c09a8dfc8027004c9f1412d827604b471f413385d202ec9b14127954e31d2081c1b1276e19f2079cd8d1bf6156c70140df952234fc6ed8139202d02965b2851516e501763b99216805b1a8c3484003800600b417e805d0006029414e86d8814b000c01682fd0006017401690992042426c01c86d90dba0bec4e78c7d1c8a358c0988325100620043c9887b152612d444f888521f50176016800305fa4264810805d04de3e0c169803900061b641518d6322ce249a02ecf8321324084169802d0006017419c82f72132408430a82d305fa00e4052405d80ba3e0a052c6d90dba0bec5cc89991c8a421c6b181310ccd017606f9020805b000c052805d04de03cc14d82991ac6108401683051c8903ce02e826f014a42647f5803900063e0c1668615204203dc079909a81ef0c8440187ff0fca44dc44340f381e60a7c183842081e709bc6b1802d11050176208902101e602947f580392132000c08182f300ba0bcc81086d90dba03dc4cc90610842358c1828291005a3912081d021213219ac01c9135210e184c08183091c8a365c3c687fd226e38143cb87ff0d0e0c9425a812901e9040e89a908721321b64ab0878d1c0903ce84c8feb00063e0c166902105de0ce406fc287051203ca052c00301be09bc052829d0536358c0168a531c89037e7f580392132000c0529021082201cc17980df00bb0c247228d97226e1ffc1908325026204d46b190910da6017427840df814a00e4208807305e63fac00180df20c203de84d82f30822408484c8cc3197e1b6436e86430c4612346b19545150a234c2cd40f38812425206fd09b008a408484c80030db21b744cc8d6305222a14372897729263912052c0391fd642647c182cd05de01ca041c7a51e9e34fc147901880ff18cc06f8d3e804f002400980ee8007000c13790991f6200e403f90210106029470282d5004e42540938e4501e60c8c1894027a1324084702826f004e391407982a7208903ce84c90211c0a0b5401c892d1f05009e16a8231007233041378059025a02c48ae88030ffe1f943c9879d0f565404a92805f02063e0c2f1819705520a9c6b19061004e38441c1878b035a059c3c840a5a04200e47d8909904de029484a80f31c8a03dc11781bd028e04ca117d0951f6209bc7c182b1055e051c01d83bd0fc6118c9ba40f784de3ec4810909501e6391416182d313163e0c6b182b31c9a0edc31d40f3807219e40938131026a0b0c6b1899d2121029684c902104de08bc72280a51f060e146b182ab208902960de82a70bcd020e81080392132000c1378feb082219ac0418e05228e569a041c4111fd6408401c8fb12132000c13780a5212a18dc3048083024e20bc6b186891c89029605282ef1f624084208807f0072000c13782a9054e358c210802d11123914185909a814b104481080391f62000c13780f3212a020c09380a51ac503ce2088feb20423ec484c80030cd600e41378321045e200c3ff88011c8a1f943c9913710f6262c05d82b91ac6001449382671f06176c02284b501ed01fe01c8fb1213201fc84a902101e6381416a861700e6391449782f28627185c722803902670ca46b140f380fe000c1378133062603cc3704313826601fc84a9099204200e47d8800304de3e0c15782d3024e39140a38312826701fc84a902100723ec4001826f1ac60ac404181bd025219e44978e448107408401c841110fd00b6810803921323fac208866b005901fe01c9099000609bc81080831c0a0b5403982f70552358c09b807f10060c7a03fc03920423ec484c80831c0a0b54001826f00e60bdc1548d631112426c013813700aa0bcc3ce807f034e1b4c78a8bc30459020e0018fb108260aa46b19099204208bc722826f0cc6020c0de830302961b72041c055204200e484c841111120c8484d880310021b4c3c9887b2122099c09e81330105104e84c8fb1204208bc722803904de3e0c169807305de0e146b194f3096a0c0c000909a870b0b4c01c8329911227a2117c03904de08bc7c182a9054e358c83086e502623fac19388030f26472484d8385154108be01c82d30c2a0c8440188010fca1e4c43d9507045e54946b190870bb612d4a724323854a411218ec6690e9509d672082c91c61071e3e391c8837b02fc16d93d8826712d42ed40df8266405a001c0031f6100b6098950e8007408484c8003212a1b8436c863704fa00b40de80f31c0a0b5419c82f30606037c72240f380ba03ca0ded02104fa426401c8f8305a60ce417783031c8a049e8a28350805b4084001909504fa426430486370dc2358c09381bd025259bc2a4913b210e1c5c01641bd800642543708637204209f40938d6300aa144c84c8609198200e40de8e05026e009c16a89df14760ca423788030b921e74437847d00fd06f6810909504fa426430486370dc2) (ReplayFast.packedGroup 6 0x38221b6c19902520f5407a817b1b2a0dc41b683631c3a36ec6fb8de90e3e0b1456b8e171baa18749d945818e5e1bfc3a688bf10a63abc07c86f50fb503e60cc80db01f107b60e685c503da06642c08b8d24d229c22c0c58103de06640ee88d48b0307340cc85c502fa160450f9269158116060cc83d504322a5409483ed81ea13bc0a141cd839a04a40cc803907da2dc42c090e3156e2c2c2638b768b032df437f819916e2036441143ed87da14a22a3d275167d14a62e2817c87db07341f6803903320f6c03990e30a521ed4465953b24850fb60cc81cd007216045b787392b5e179c1f640f98d06387470d960d01f1073601c854714c6066452d873924ce1f248e88d8f2486286c1f396f30399119e2338f328a8f00e42a38bab03322dc4594882116d1151e01c854724d22df22a3c5470b03491c933454780720664296d26916dd10ee2dd8197223e33f20ccd2ab27be06642a3856d2872085c11090e70072286c52c85bb2642065c67e942f14b9054634d8150873300e45ba41f580722ad20e3cb3d032a0e648ea4199833206de364852c833306dc0cc81f50876568c0fa81b70332071c21dc43b07f30fe44e0443b8b8a07b21fcc9c30dfe469c1fc93f1043226ba0fac1b7003206640fa863b031610ec3a485808877178ca5f871114aa57ac21d81811d3918ee0cc81f500320f5c2c0463794d229d4bbe8a2483eb17140878199036e0f5c1ea83af03ea1bfc20393f10dea183e06b804e83eb29f453a8143144a0c9406b81f524ed0ebe10c93f0836f06640bd81b70e920f640a18337075e50020dbc199036e183ca2790e724d2283450289d50b6e11340c9885b251d183e0e387490bc70f640a18b51066d071e9f88019038d16069f881c7883a10642d690e7246a15142b781c6895f064c2c041b7833217140db81ed87ae043a0dbc1b703da49a450641ed836e066487393f1080e171410c84af00f207b406b86f507aa043a0f6c17b03da178c3e68193109e49fc56341b7833206dc9f885a5843216949348a128b4b05ec2b0846e836f06dc0cc44af8b8a086425741b7880e439c2e293f10a8a08640bd84af0c1e01e428e8433036e1f340f680cf01ae13a434f86f4836f05ec41a9213109e4bac0db871f2d7d12be087817b080e0f5437a80d703da1f243e69121109e49fcaf68aba838f1e0c3c385a50e8600bc35f84af00420a5a0ccc1c70b5a439c34d854515aa071c2a292350ade1a6c2d690e70072066447a89b714ba16dc93a8a4b07b639240398a632cfe1ce43e4886b093e12ba0ccd4670331183e22680790a3a4cc20ccc69b26825afc2198198838f071c9f892352932088a0e3c039038e2df49348a62838f00e430781c681ff03fc9a9406780ce444230bd24516e1184639c83ce838f15142d681c714c1183e39a923d116e22fc8e8885324fe491453145e7a47a22fc45e885310da49ac0b88833072a4fba2f1c17b23ea07b22c6c1950b010c2e37f830a8b034a3c0bd91f485470a8c5004529955e5ddc5b8450ba2aa272a278c39527d9127601c8970891b00e44e5448980722ab2242c03913f110ee1d3843a890749a45244477a7b62aea237d3db13a9119e9ed8aae88770e6c52a4413821a2a0a010c5f10c021c3401040f781ee29c2204c3a714c10e16391923c865301f4677432587f22892191c3f513990c7eae8871103163a72189d3ab2cfd0c2eaca927e860b51c424e42a383ba280a0a8c151251d07364048a5c838f05ec2dc83e10d3e1ce40f381518f9a1f4c427858c820b4d7c9ed8ab48207077450d40b1821a217c5568aaf0e5e02c207bca6b14921844a1540b18c2248f2029c3a50f4500ae1da80d717bd000e0818d630072000c81081cd00560a1c14a8f83212a19f432186cf0daa381484d909101be014c72282fb1fd62cb433687f729f1014e314803900a602c427c81050f621eac42487ff064a0374294808188c61992015c1cd2042040c6b18039000600ac7228309213602040948137027a381484884db0cfa03d436a8f8305860b8c84a860f01ee3faa040c2a30612426c4a086df02a20bec4ef85130b9221c48ce90211fd653f40f4402b839a40846b18039000604c4182909b038e0c9c40187ff0fca1e743d58081212a1accb6d83131f0600ac3cd8f6506520c2a189c2dd2269020602980030c3a1b5484884f90102041423184730162421c70284e127150c1609880530072000c36886cf2122425423b80810f3e201419341cda042358c01c800304de0734189909b060a04a409b813d1c0a424426d8d8901ea1b5484382c305c60ba484a860d1fd603dc7c14305820607346b1831f060a4252189c1cd0612040a0e6c26f2042040c6b18039000639140988313212a073484d86df0d66135419388030fca1e741918f8300562e7c7b28e050653118c4cf432389aa4e7a0e6ce45204204c40e6831384de000c36783132135071e81080031fd6071ca7e867d1c090c16810829500720bec18283270842200c14c87e51f060e5c3cd41cda042425414a803905fa07341cb8f83112a1e6a18fc10305420c142104313853a0a8421082f9038f408401c8feb072e5482081cfb11ac600e4001902104f6071c84a810321361b7c8e48889229a0b0c3ff8327026e381478a843b2571040e7d88d632042071c84a863704f6015401c80030da2)))) (q (q (ReplayFast.packedGroup 6 0xeac01080d703d21f3441a83ff002e240448281430a0e29cc0f88a67253a28d41db95968043005c480890501ae107420c81e90042050c28387cd14ce29cc34b8835253a28d4330944a82c70eac53640f981f2058c0cc83ff24d2238c472850703e2050c9f58a0d22d228120ccc01724d2283a0b1c01714124fac50340f981f2035c0bd845882871b142998776804307c4010850681f303e400b814302c62e0403c858c82c7005c4d2844a8287035c99c40f981ae005c99c8b88816337dc80882d520e1005e0588017005e4a8c00b80f902c602c40d38199028649d40d24163a1c60f7a07cc1990162005c01c80f900e6058c0c580db005e00e41e09697063e16bc410869d0ec61bdc7818e97086a071c52c4163802e06640a1c0390a8d005e00b837b01f2005c1ea81430162066437f8163039a087c1dc87db2fa250da0e6c1430dfe00e437a87db1d5e213c45e91e682c747a42338a40802f02c40b1803901f201cc1ed81990646069c1d68579241245e400b840b16c627f40e68eae881700e42508b0b13f258241f0c84b1d5d005e0588163007203e403983db03320c8c9048016875b00e40cc80b122f22dac1d6846d16c10eb601c920901f201cc1ed8016864745e401c8323075a298452e86ff09421cd4b0482ea875b45e400c80392dc248bc258926907ce0ed44c18b670a0e2bd42a586c0864700e45b78317a4d2296a0b1c199007203e403983db016245e418b816324120c8c0fa8ab10d0a233a0b1c317007203e403983db016245e40b18a6114ba1bfc2db84a10e6a3c8c175c7c9109622dc2ae8751098607a20b1c317007203e403983db016245e40b181f5156249fc2db84a11e46212a0b1c17b007203e403983db016245e41d685510d96085c49297070b2a15bc3c086ab07c249fc42a8799074e06545a581b30c9a01c437082eb02c50f8601c839929da2d9a1d6c03901f201cc1ed803923d21bfc2778a00862f00e40cc8aaf062e0c8c52d4317833200e407c807307b614b207cc0b101f200bc95180f9062d06968bc8039034a292c90489f081f30eb41eb840b01620dec9ef83e108ce513c8bc847701ba142c37f857b137a299429180f88af72cec58589b88a1718dc4e043e1a7be513c06e917908ce28845128b3b14390dee1eb837b272d0eb60cc82c307c202c4285840b01ba0eb441080dd22f200e42bd90e324122ac4426848d2cae4ddcb3f457ba5ce286a2bcd17900720e645308b0b24122802285c40b058600e405881a707c2208456e90e909de03dc4fc44ef832a0e9c47e4477a4761654951440b881649a423b84838dfe53da23bc4770162513c0cc8467143d11de20587492d51102e205819907ae02c423393df14dd119e10f8830881702c48bc803903322dbc5b5882116c2113420586f723d210ec52d90e3155d102e0cc80b122f2006424e873d0b5e1d8c91586952dbd0fb63ae9036802f07bc00b437b94fe1654058854b0b0645e400c821f083a106401087830a0e15ec32f8ed4802f29fc2ca854b016245e400c92a30d8e0f84796871b0e32005c327436d880623e41bd85d4864b10d428a8f1e86474bd405841eda546165453f41cda1ee499a0d2c0390bca2d02082d1092cc61b82081c3a32c7503e606e86f081b700e40bd8ada816300e406d81990b8a05f4058874907ae16bc1ed814301f2280c79995b12e42298c07b8b6881f317140be80b107b61d240a183d701b6066407c810301ba16bcb9095b10072041452c843521d215441d9889d0a2a2972082c0dd02f643a4b4993db0911040e2d795b10072296c874846681f30f6c3a4814307ae00e40cc89fb01ea1a844108485086a03dc70789b70752142a07bc435020902c62e2817d033203e4058810307aa069421b9269241203da0d2c43702862e145c68435020a482453e410582f615e49a04103816203e401c8b7d24d2482453140b181f202c4110810311721bfc1ca83248207066407c80b10b8a05f41ea9209028610dc2a8923b0b26165c08180dd020a06945348435076614549a48a74834b03740bd969308ed0416110858e8207069446a40b181f20664082872f0072158491e817b117e214c081821d0bce511c05841038072296c7578a592e0e040a082c0f90072482453081a5020903e62e2817d01b6066407c83d5039a284c4f78097141507360cc80db0b8a05f407c81cd07aa07b4397856111721bfc91e817102f60e548d388bf0fa2214c92e836d0b0a087c40f939706450db6b4589b283db06642e2817d01f20f540a188a901ea036c0f6821f07724e5cb48870083db036c2e2817d01f20f540a18199115203d44e0817b08de16946ca83632e250736504836d24d226ea07cc03901b6066450189fb00722804397923d0dfe22dc45f91d110a64d6492e86ab13f224fcb7989fc81b7171408781990252036c0e683d501ea0ee40f686ff043e53141f680d901f21f6c231840a87db04a407a821f06da13bc598436d87721bfc10f8325af1a469a0f6c1cd01b61714087821f025206641ea83ec81b707340f683250e920f640a1833701b6539a192c1ed01b2073409481990b8a05f41ea80f5064a0db437f80f909050db62e2817d07aa29f41b68142864b066409481cd0b8a05f41ea80f503da03642038581033204a40e685c502fa0f5407a814306da36ac10c8419064a) (q (ReplayFast.packedGroup 6 0xc4c01083d707b601cc00b8163045206b41ea83710d420eac0f487c9224233f4bb38aae86e3008439e846508d60dc427f92f887ab00840b1831307ae0f6c03990c710e24674b3f848d2402280a0d6c02107ae058c1ed807324a606b20b1c31300420f5c1ed807307aa48fc0b18aae87ab0c4c01083d70b6a1a6c863886f10e244848ce90ff03d2033c3839689093e10cc435855d0e721bdc2328cfd156d0eae01083d707b601cc35081e9233a21c41d588d711b227eca8c88e10a2627f491386c50d761c643b995ab0dad0eae1d585c9218214844fc43ab93f6225c5b04313862600841eb83db00e6431c438919d2cfe0c8e92492e714050c4e01083d7062604ac10783db00e6431c4388873233a21b4b4581e903ce033c0b895b506462d849608aee864716c434d85492d1213ac89a877a8627494c924802107ae4b9c53141ad875626da0d2c5130a3625d43e1406d88520f9c4b68b690f861ce41914021802e11ec18981a508f6005c0108313172a0f544a8806d141e06b420582112eee2b2a205c017062611ec9ef8a78835b005c23d831307aa01b40108b9512a2269c4d281ad14f2102c220d1551595102e1dc83fd033a0c148c58185081611020d6c01708f60c4c0108b9506c6005c23d831307aa01b44a88a0f01ae269c4d28021172a0ff4182800b07ee3ba46d0831926d24a9c5828e531a320edc0d68efc80db005c189847b07aa00845ca82b9159601b410d81cda7b629e2036c31308f6005c0108b9507aa0ae456585b9134e26942218a79077207345c0806d032e4314a178b8e88870c4c23d801700422e541ea82b906c74f6c56541cd839a25a2189c0390042492423d8443159e2df41ea895106c60c4c50943638042492423d8443159e2df41ea925314fa086c036819707ea2e4c8c6957b02e2146c1b14443a49211ec010844306f512ee5928b928887492423d802107aa25442218a132cfe467443885c92182147c5c6844f172511060e9803f088111ee01c93eb002e008454a8b7b07aa2ce423d8a95002e00849f58b7b09760f5459c821b00da2e442618b8b12d2037459d8b828987008400b93eb152a2dec1ea84bb043601b45c884c3159a065c1dc85bb135226ac37f8549039a20545c18b07089a1eec8ba44c3952a008400b93eb16f60f5459c844308f711ec50844bba7d6005c0108a95094f49a453d44838d3e03ac2a484a480db4d0c9a48d6d02321b2404e912f00da0c4223dc0d70665119e1dc899688b30fdc3979245118e467440991bf24ce07a430891930e9e03448934451807225fa055c53d1ada04649a180b508be02aa225c039156d110e1ea82b888830b0c6cc961b098110ee56b8b97296510663f3896b1771102e0ce87ed26d2074a178d245118e467440991bf0c220bc4b6743ad99fa2b321c5c03915650dee01c8b7c86c743445c243238a264772178c2cf03d10ae63e583b707fa5f12118ce85205a156c81a41f187ea2f5a095cb3306c6211a06ac7350dfe46e49f6923d218605c41ca83a5117e074c4ee91fb10a6028c2e4951d0ab90086010801701aa08c409581a580722de2095c0d50462008491f81f481ab00e401080d5002e2de437f85630042035400b81a516f21bfc8d1817502fe100c191842913fe06ac5b9897912fa07a406886ff0b6e1cd491e90c3116e22fc45e88530aba1834398800681ab00840d28073080616d49f5837b033a06ac21483991402147c2e4886f10e221cc8ce886d03ce07a493380cf16de03540ce8983130e1c8496687250c9a2bd41ca824b055e0ad41348099116a0bec17840d582ea156c37d870301aa03440678835255a26044c18985130e01cc20180070b161cb41f587830c62114438c86a50a0203ec095820d08f607c42524007902221ac25380070ff20ae41e883cf0716428c42c437b80424fac9ef8a608647008400b926914bd0c7e9c391e6846300e40108231218e21c48df886f2242479c67e89148463005c01081c7156507c62a08b66834b0084b5440c383de5ae2010c3d5004206944a881c707aa0ee400b93eb129a253c0618a9883b33c147788b1905263ca20e3c6ff163906960e38021077207640d2968303e22754b3f919d10e2225c2e48abb0a4a147c5608729158d07c667e819707ea1f5cabd919d0a265a2cb3f8097141107660e380210772005c4d289a701862b2c18981a5141d07362c3946f013e440cb6681c0838f00841dc81a500425a0c9f5802109060ee41ea801713a6565c00b891912361cd420c967f0a0e1f4c2f588c10d8e4ed42b7857f123a468c3a881710d020764a258c7d04620c3a0d2c21b2b2d00861ea8017004206949ef81c7142e39841db87ca838f48fc52241a580424f7c0d281c7160228920e3c01714f20ffc2da92a30286065c3968a7507ea33f4abd87d709e610ea0d2d3df0042069422092a2834b005c2418b01144506664148f2a828704649ca409787fe351436381f680430f5400b8021096a03d404b895102862914bb389b28287050c2da90c710de21c48ce91bf0e6a07a43a784bb10d5050e00b89eb01b236ac20e8442812f050c0108017012e29e44e085251a365a2a0a1c1430041058e94090c682875a2c9c987cc80430f5400b802112a2050c9f58a4482870f5401080f9a4d22542010c01701f200844e093eb137d008607c801702c6) (ReplayFast.packedGroup 6 0x1ac599884706d6030c0b880b5007238940b189830d36475c4f3406b816a025c01c811700d60d2c1eb83dd047617c411a860112aa263c3898e8c80d7025c23f8117012e083c03580b5007210a403681a50a360f9caf78b55168d045e05a80970072030c08b823b0be2003c11a896d088e10e40ef846912e205c499e86f706f9077eb6181de887300e418384f11305077e2a4803913ce26242cb85a707ee56bc272869b1305045e04b847f07ae025c0ce820f23b602d401c89e70b2e169c2d481df09da497c08b8171269201b421c851a822f025c05a89e70b4e00e4061820f2b6a074c9588395022e146c2e28039014a1724438883d233a4fe437b853d1342475c039868129360374265451b96c22dac5b8851b0fdd045e08b8b488a7b00e49f68b6715ea5dac5ba44bb931e1f0a234c96d087225c21ebc163012d001e1eb800681ab035450042b98072440415c4173816a00e42348b13007205cc23344698f9246748e8887108ce430430b41db83b60bda233d2451405103e08b8468816b02d4b418096816b14f41ca8467016a169488090c7081e21c4439919d10da59fc392927b0975169688090c710e621b4233853d072a1c9492486ff16bd14f64cb809688cf119c04b453787fa0c1228fc03f0b010c1e11d85f1046a18043868376816b5c3c04bc097060e02d42e2822d0a660f047824307a4a60c1a25dd2491629128e1cb87b329c5103e92489f6860f025c1c08307016a103c2fd97671262128c863887110e64674436967f127a292437b83d906a9128ea2e8306881f0c1ca18945d14f90c1e04b84a32b524fac52a40b5a4ea02d401c809724a6292a05ac0970702025c05a8307246600e4207430780720ae69248b46816b494c04b8215060e0ff408a87c5016a153c2a48181057210e4498406b8a7a12ec2be81a100d512ee08b91db13e50c1e04b830714ad0d563538764860f08543e283fd022a02d428987ee85732934a2e8a6a83770df49df837882e749f430b4097a4a605cc9738039012e4fac5304173a4a600e404b924914c5025e0618097076e1412072d0d50b01025e06185c503760ff423285e3012e1414264869d2b021ad4384836b06d20d54a129411266608e415e80e517c65bd4b2f86dd0c8656ac1838314812f06ec2f1846507fa4fac0618173249210841ca82b9032a171c04b8b0912722bfc586865f0a6d025e86e93c90a26147c25d8913012e22aa25dc4bb17090ae650985a50d8e1a640ca86dd0a264cba0b9c1bb0bc64fac0618a371382492453e82b90d8e095c34c87ad05ee512c36e80fb019e197c2898a6900f605ca2f1c0c31199169650988e511c6141a15cca7d120e242420095e48377030c01c85e30572030c2e285a5099240840dd800305a2554c7c145a585724fac0619253146e16944e045e38dea58aa2efd77120c117562008420837706ec00145bb8dfa1be444045a5863240822c7c25106fd163639a8775118e467440991bf01ed059e37b817106fd02f605e816684ef09dc3f1458b8186536a2c0c0c32b6515ee061876c8af3005c830456381862a6a2a3c3a7262914ce1d096968267052c09945038186177a087c0c3021d0a5614a85028a431824a95450b85a6461a280c0170fbd1056337841489ff030cb0b423f802e08fa279c017084d13be06194ca89d7051c4a244dd81862632264c0c327cd130e061973288f7005c315446b802e2caa1bec0c306f90de6061837886ff030c1bf437781860dda1bac0c306e90f8e06183e287bb030c1ee43df81860f7a232c6031295110e0618f5e8817005cb7b43eb818644921edc0c3195d0f5e2db83ea87ab0b0c5d743cdada223421c7c0c3071d0eae06188f2870f005c57e42cb8186228a010c02127710a260108b5684ab030cab741ff80424e6a0f1c0212ad906b630f8c1282c7252c165415186761e9a03ac125003201d2095c0c304aa0dfc02182ec8207506cb0d8db2816b0a2405a88c281ef1cbc06183cd23265b3c1e7832b0dee1a0415b84dc8187058c01083db07ae005c01c8073018627fcb3f87c9224203dc5bd92e7035903de0b1803900420f5c00b80c307b601cc26489fe818700841eb803902c6005c06183db00e603dc5b680dd2d161f243e79121107e0544081812b035b33f45594151a5964d245bd849f0b722f62081cb7316da251c1c340f780420f5c01c8163002e030c14f84510596498c5598b7b0b761ce4aef8d8f118e1f240ff885c818700e400b802107ae058c52f80c325ce078c9178ab2818700841eb8163002e00e41ed807316f616e439c80c301ee2db4b4587c910d65bcc24f872b16e503de061854100420f5c0b1801700722dec39c85b914be16c40a840c3807200841eb8163002e2dec52f8b65018627fc07b810327b62aca07bc01702c600841eb803914be2d941ed807301ee2db2081c01702c600841eb803914be01e42dc844f16e611340ca920d240d030e01c802107ae058c00b8b7b0206030c5594103802e058c01083d70072297c1ed8073022a040c5b6968b0f920fdc0ca81e30ef1040e08a802107ae058c00b80390e72297c14f845103c60fdc0ca8779101622943de832b240e3b04081807102e22bcc9f49333038209a40d64387814a43b20b1c03902c50dc61c392548627308410541ada40e01c41d38195263a575c326970482c7))) (q (ReplayFast.packedGroup 6 0x5c44825413f87b21a743b286f7072a172a07dc0690222026402d8a3504220ee4bd5817c80ef05f49788f1480d309bc03483d900ee03ec34e846b104207b423d84c92b021cfc31a834b06d200441c396f50c860bd207dc077077201a41ec83950d3a07b426495810d6a1bdc1b48709284a504404c80cf003e301c36e86d92b4610a4a1e85b90c9a144c04c83b90dee0e544df87390e4e229445388ad224221ac3db90c5093e288c07d88ef0a82266c53685f714e503ee09f80fb07fa0c5410681a3039d10a6a1e8a7a883702640be407780d201dc0be83d90d3a1d9437b8875218d09ae003817c80ef568c034c077085201a413583b908360ee421c836b248a2324465886d0fba4b048628a690c8a289221cca7d032a4b443de912119fa1404567441b9426270492d93db0caa27543228a0484d701a4214852880ef10a403483950a5209ac280841b00ee2c9a20dc3b9002e0e541618459081f05d4513426b80d210a429483b9002e0e54280826b083610e421e840f135d10f600b83f520f510e61dc9269138509ae00b842307ce5ef4135440f87ee49140ca925b081e404a214c069002e09bc1ff8423043e06b41e141ed803a003c11a82392c3203c434f82ee835b005c1ff917903da4a8c36395e300321d0c0fb94970ade1c6c3468257246a1b6417b81db035a010c0068ab906f9103e46483d784fa4b72034c09900d205f41dc84f107132e545078a7906d749142c488c880d30e041dc83ff018609bc95186c708464ed42d4874303ee08942bf871b041a1194586812100d21a3412b82f5262e0bda189c3f70e750bd618982f5281e11e21a5d6ff03b50c8e6bb8d6f0ab6343a189c2f51a5209c469942f59a8e503c7ad42b9947231b451b42859362517c4e2426b938631b44e041dfa4ea2b9a0d7c335134505d61fa873a81a30b5480b4099a18e4e9c04b95a30132431c43890ff000e4a7c0ba409981a2431c4379121012e04a400385c52b4602641f393270992431c439886d10e2467400392491242248cb3f8a9d2b021a7437b87091035026606184210132108a0d4c2f705e6095c8c241a5802a121a0bad2491555025e8808007218e21bc890809702ea33f45544175a47e025c8638871237e001cbbd91e6812f48fc86380970772030c43791d1000e4fac92295db159d05ce0bd87d70fb2467490981ae812f48fc04b409987720892036c251013219fc0364117847608d416540d587725f0a068d23f01aa001c068803324ea2722068c0d5000e03440b99303022e27220b9d2751551045e00385c51c4a05c408b40d5a47e035208ec0c31e29035600380d5006604740b995a313ad05ce1dc80c308420f9c591411d8066001c92989ae81ab030c003809707725f0c06a40d181a204740198007144a50d4554411d800e494c9818a18822f4fb41c483a50e1d03569f589d4812f001c9f5809681a3001c4e49435135d025e9298a2480db06142c7406ba9da55dc3d4400780d602d401c8007003a003c11a823911ae4fac8639101130621c44aa919d018659fc039869d05ea03c492496c31311001e00380b503524b9c15c4007800e034406a92e7218e21cc4368871107a21bc8e8809700da01ac05a819d007205cc30b817101b214948828b2524922bdc5bb92cd0ab643b206ac039016a03448638871233a59fc039887310da43fc00380c300da025c0ce96c301aa033c0f28171220a492457b92cd25761bdc326938f102e206421e873f17c503562a0869d25422bec219937b102d0346003806b016a00e41914007822e431c438919d2cfe21cc436886f00da02d404b819d0b6a00e4bb3811d03d2077c0b8817502fe4fac068910501aa26044c28af50e524b3495d8b750df61c0c3288006822f01ac05a803927d62802036c039016a01b415c910127d64b9c5a2406d80d602d404b803900da08ec11a88d712da225c438887321fe21b416583bb258224a2036c06b016a01b408b81a52ece02d497381de834b030c01c848513f624440d241df80724fac5b741a5807212144fd930d1401045e03680b5007201ac863886f23a2185cbb3846680db02d401c80c300d6025c0ce90c710e221cc8ce886d00da5b0c9f5898716ce2804293967f258201cc57a869f0776092c17b816305de033c459817107561604157801505f20bec45a406d816a00e403690c710e2467443791d100d6119cb3f80730d3e00e405a806b218e21bc8e88467022e149c04b81df249206920efc0b5007201ac863886f23a2119c9f580d5022e149c2328871233a59fc039887310da030c04b924925822bdc12582f705de033c15e88b302e20dfcb2f826b0cb62c8206ac03924922df2036c0b50072030c035806d2d8603549f58b670a4e02d401c80c32d864fac04b85c910e621b4960831315e9035605a809700720352036c44f00d9045e01c924916d101b601c80b508ca01ac04b806d0b9221bc43891d1233a119c8de80730d3e058c18283e716462da40d29293022d06961ca83bb294a195457b416381860a1208bc5c910e620d443680c303a601c408b83e716462da45bb92c125d62bdc3269630822f0c14a38851e80db5144a35406b812e01ac2a78b330976025c0358847072a0674107840f013e2ccc2c3854f23b602d401c96cd030a01b4add916b0be225d44b891530a2e5c8c24b406d812e) (q (ReplayFast.packedGroup 6 0x1f2c1b589ea81f304740d6819f01f229120d6c039013201ca0cfc11d033e06b401c8073013208444a7894d184214da0d6c11d007201cc04c8a990dde00e403981ad2b4625420d6c11d007201cc04c83b901861cd491e88b723a24914aed8b38833f0ce41d2803900e60ee40619060823b00e40cf811c83470f8c213419fae0601ca0c8c03916d905d6003897a82cf00e44aa413f807224a2095c0e3095a1e5208bc0391505043e01e8033112503ee9528e0280b7130402d887680d336cc8bf8f4080b702fc9b4403d807a00cc07d809900b6073c5ca810f0bc6110202dc099021e030c07d803d00d2178c0e7874100b6163456683a702e9016e01e803301f6043c04c81cf0bc61d040348191007a086c07d8033021e178c68695b51c26016a087c099039e05f207dc03d00d203de11084f280fb43fc8ce97912d5e4d0203bc119151d01b604c89aa807b00f41ec806901f610841f3807d043201b403b80f7021e00f41ec88e6821f289c47588e9248a1a4c464886d0d3a11ac26495810e7e20dcb7a40fb80fa01b401e83d900d2141411240f780da00f4ad1803d07b201a407b842107ce239c01e83d901f61a7423588210eca1cb440e86f707b229ac67e810f0fae257c538410f89f6295c35390e70eca29ac385977d06c229da07dd155138503de0f7822500f901b603e803d07b201a4a628211013203dcad18acd0e8205f49228739118e23248ce881321fe21b40368a892bc24b32036c24b00da0b2c19583d3056e13fc17780cf0d4e079407881710036160207bc09900fa084401e95a3298a1d0499387d910da1f5c87f95a3298a01a493a945b022e1a7426495810dee1c24602872081730264508407d80d2563c01e4077ab4600f609580b9018601a407d80f700fa02e412580c300ee01a4a84810f007a0d7c165884b10aa44843cc932b19fa289207bc069017203dc095c07d017201dc034812b2b32542411283e7013210040d18a78825701f405c807700d25664a84821107ce0264565819719fa1f5c3ec90ff2432092c03482cb06560e4c13184fd11f6070c1d540f7843e566205cc12b01ee005c03b80690172295492b80fb155102e627d80170842109c1f38219144a05e40ca80b8825703dc034821f09e503de03b9275012e2d6a03bc07d00ee005c034842101ee3434087403d84961fec095803d122d043e125858103c60eac00d800d2c5e0d9207dc21908c103de03b85c502fa043c03b40b58126581a047c08f033d01de03b8099027e03dc03e80b5049601a416180fb039904fe07b8077018604fa07dd3dd02ce0c7a07bc09900fa01dc1258069039e1d04376858d0fae0eb205ac0c300d2084423040ab86fe05ac1bb407d80fa02ac05a8099160a0864545810f22aa2c2205ac07d015602d410f8219002e06b408780f701f60f9c16196e108b22a3205ac0ab00fa076493480b483b301f402d410f802e043a05ac211016a28d20e7c06913220e0203ec07d0186106c03e80c3070106b6034842080fb01f41d1806920c101f603e810f0156086410f83a50626103a03ec07d016a02ac10881ad071206b403e80b50156084416181cd076a4a1a0e6c9bf08b229ea0d6c13f00fb0264087817d00d201f45668acb07ee163203ec3a5032e0fd4810807d03e504fe03485d4821f01a4aed40fb93c2218c4f140f787ce01a451b8a390ca6231c8ce8813237e517407b8a2a815702ac034813f035a026407d810e835b04fc034805b08021092087c10f083d068e1c7848b1729064653d858d14f104fe03481d881f70ff402d40ab80d213ca03ec7d910da48641c8827d257501a6088806880ef02641c0817c80d301a4019839500d201dc03e80ab0442005c21b842307ce517c2a881ad07fa2a2a055c033072a02ac09f83b9034502ae21b8221289e50e40558191077228bc50a8197108a45e451940ab946249d41dc8ae280fb01a403b80fb0066088400b8395015605ec5d18551272e108c1f3945f035a065403e832907fa2aea03ecb7f158201f4a2281b3170e49543de41ad82f649fc18588550d021f4c37086dd03d62afc56141059582157c55d40ab8772088400b8395174615449cb8423020a0f9c1ff81ad14de29a419280ab14e906b637f8c6d2c1e29ac84286552a2a41fa0c8c66f078503ee03b83c30cde01a203bc069006601a404c807701f6016c0a1c5e302f9016e04c805a81f701dc03480fb0286178c20d414381322e545658143077207320a1c099072a39545ad40fb80ee01a416180fb0bc601dc20d40fb8132106c06183b9072a03ec0ca8175159a0fdc92d924511920f5c81040fb91fe240c5118a7b07ea065c8d78d8f2bbe1bf437c88b7118e232446596cf102648643ee86110722209433582652292223a03bc09900ee2c140ef83b924d228d203bc0690702030c1ff84230006050c810814d00322b6428385e904ae31740c84069822203ec03b81ad298a005c0348395039e06540f683f70a02517c0ca8285287a23f437b8355150d07b64f192ed11fa1bdc1aa8b02839f531400b87df14721ce440e8a14835b01dc034839501f614a41dc97bd034728e41fb82b8827f49d409f83f715d504fe93a8ae92b5e2baa07dc077035a01dc00b83c3043e50b203bc077032a0e54457407780d203ec1ec869d0eca04fc0d183b700ed068e51a83b9101e) (ReplayFast.packedGroup 6 0xb0ca0b42f7858644d2179c2c3225d0ba61748072849b0934039426185860982172c2e500e50b6e16d807285c70b8c03940ed81da01ca16ec2dd00e50b6616c8072857b0af403942bb857601ca125c24b00e50976161825c84b30b0c12c42ed8d3e01ca168c2c30d510b0616182c085730bdc039424f849e01ca136c69900e5095e12b807284cb0bb4039425b85860f8a122c2c307b90386070807281cf039c0394231902e01ca112c6a700e508462dc8195241a48c2075c0eb00e500460088072840757cc187408f833a0eec28881d7011e060c03a81a9aeea009205ec05b007a02f4316825d0016557c03981a92c362e6a0d4c05b007a02f4316825d0016557caa981cd2e021da42d78002817b00f489a805b00e606a4314867d04ba002c02480bc8353016c3b240bdac3624ea02dc0c30096080c01981a90096030c01e8073044a016c6058c091d7602f422d84c0817b012c6048c0b007a01cc19b80f5017a084426e8e4b1d8a1d743ab961d10ed089601e8073174a0cc44628d9880b7012c01e8073066e0894771834506863bbc727875d00b5089601e8073066e06a402582d12742012c01e807300b61d643b082111b322f045df94a88423012c02d8759007a01cc07a80bd088645dc607916c80b700f402d8072840700f4039949f2982255cbd441ed81d20bca07ac03d006603d20d4c203009606a40f6803d0186031c1d68043008e53043ae82b88407012c0d481ed007a030ca60821083db030c063803d22f602fc1d687cb0be64da4004826d040506a601e8073066e030c0d49135293e096c12c92d52986255c2f6800d066a07b41188245044a1e3c1a382c70d6d06a602581a9007a01cc260803d07fa21e20d4c04b04c903ceade80f305aa3a94840855b212d050e8458f7905a6405a06acf0f1d7a0b4c7734097813204140d48143012e03549348a22812f06a40ee8096835305f42f180d5020a29e41b18096802300440d4411f8022047a1dec0112e950eb60088536860b0044182422f802208ba02ec01100b90e8e0088ad0873b00441ce439380222c321c3c011070d0e460089798871f0044347402d802200b20e0c01103810a5e008829681fb004407e43898022141a1bbc0110d190dae008840c86cb0044b2f435f8022395a1aac0110af50d2e00895aa867b004459a433980225772194c0112ba50c9600895ca8627004433a42f38022230a177c01123d50b7e0088ad28437004490241df802222d20d1c0110c0900960088024812f068c08280971729068e04c80d5094e041611091f701ee068c082811101aa28dc5848395007a5aec3e58a8a820b068c07b80d51746041453781110442005c06a8423288e29a40ef8a25032e211453a853b21c217642c9856d2815077e01e87ca820b2e8c0d180f7072a088400b817b0846511c1f3945f07fa04120d1c0f7072a035401e807303462e8c0ef817b12b229c20efc3952509068e0ef80f681ab086c06a83bd006600f40d141df872a22e206ac2df077219bc01980d5012e077a16fc033007a0f8cbe142cf9ef620ac80c42c5807a294206ac2cf0186035215cc2c505710b5e01e94e300e50b3e077826f007a0b3c4ab8148859f09bc10d8423007a01cc1cb82cf05fe4b5a167c03d00e60e5ca7180bf22ee0b0418085b281df00cc077428580722aba132c03d05090826540820904c90b1601e807305020b147c88f890ab639b2166ce1d1c1e156c6ca42b99ff639ec2ad8ff2850b36640394209869a0d1c104426595c224da0f6c2650d6e07b42ad89ec84cb0b241678eda84c7340c16a8d46848b400c6f782c71fa108963248e76842321dc03942099bd63ff20f9c01723dd07b67e08dcc82cf1a7403940c78072031c0b3910112a907aea08807282cf031c11a823b02ce0a7c00b898f03d63a320ecc239046a5864a0d807282830bbc7a08072818f031c0a0841703b200f40398337047208d47f781ed03e63d6c7e48345059a0fb481d41f3847208d41e494a683db08e411a823b1ece3f54162900682830764063803d00e60cdc11a823b02821d7411c83d529723a2c19e89db296d076606380ef807a0f8a063c239046a00f40398f4101de07643009483018d07ae30085f10e25031e4c780c683b30764077c03301dd076601e80730bfa08e411a85f101de3d043548ba301322582077c03d00e608e411a800f003a03bca0d41cf8b2a51fa0cfc01104724f5a0c6c10d153d0526a4f8259008a0732036c21b004700e45a1401f8b16158cbb9825c803300f45cd80728023052400f801908620044011819f0072261c4b986ff267a1cac4b7402388a2004601e8073003e025c4d388f70bfe17bc3868011004601b4061818d12ca098494f8181109e39ac42188bd05ae1d4a036c01f012e23dc2ff85ef0e1a427200fc0390292119400f95690292119400f806d0132455448d4149803214e40a4401fab4600e400c842d086210bc6988531048a25cc00f81cf148625ba0e7c03911b107365d082f300e506b6202953d1dd1067e00c852f02931b2416f411d85c64c1207cc14901764da49ec837c80ef01dc0ad407381f206b40be80f9005e00e4951807281f30474061803900e6067c0d68a45074e03e40e68a992b460f9459c41cd81f204740d6819f007201cc37a81cd07fa08220e6c03900e656a459c8a450672))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc274440f82261c4405695d106b23542183c307018d0fb626e82f30bd655c21f5c017078a014c5fd435986b223c21d8c3010db50e1e82b905f0ab63a4a1b0cc2f196e0b4c63a433f878e044c06d8e9c855b18a4a7142778ba2236c2eb424d849a0ae20ffcc6d0ace46b2034c5390d9201a413141bf87820ad20d6cd5d1a7e0b4c691412395da148c577406982460cfc08c80c50862005c6d980692f36011c9614123857a0cfc09282fb02321b2429c8239037e048c1f5845d0cb653c432585930ade0fb42e94123824a06fc19f82fb05fe046409186c9047217b42fa838707620d8401e91792a7a14e4207973f035a3c647668ebf03fe0ab4b2982b123823c6cbd3827708e23c5a156c6630556442468c8f17027a11cc24241ff855a0abc0ff866326a9103e01e8223098211e41dd81c303fd0d862f682ed0a560d821f6c03d1642088a1f5c3770346198436d41bf8d9214e40df86dc87bf442c1be41bf876200f419f812505f60bfc08c86c90a7216f40b382ed04da45dc1ef893f09224c44332951508ba53c42c585930b3e0f140df93f287bf00f48bc953d0a72005c1ef83eb07da222c0e5904887db00e45778df913b90fae01e828d20aa0e8457a84a715ed0f7e01e83c5051a1e8c7b58df520ca402c8318b9f027645f21d8d1790a510cfe06286c90a721b7421882dc85e309841eb84e284c7143c286856d279502c6058839b004508166f8833f1b2902c610280c3089e105c01f840f01620a641538263206e0ec4061844f082e00fc207820501620a641538263081a40cc178902e8763030c2278417007e103c10280b105320a9c6a382638762098c6ba43b1818610341d88e1b026e3edc85980c1215d0ec616a8e171c1e0b54186ce4d1b850bc67268fa0857737541648e1a848b36ac79582d51de102c6061844f040a02c210acbc917d2327a102c75d04b507861528460838314548554177800e27fa07fc7e51325019e6bc833b17fd018603080ff014d01860308066825750c401140eb8de61d1a071c03d02ce0f7a043c03915e5018e061843c8047021c00b80c300c6008a043d23f010d01ae25084c50d0201aa043c00700c6030c01c8a9e80c7140c01e40158a92045400a82ed01d60574031801505da03ac0bb914b0186073415d81150a920054075842d05da030c0e684ad090608d418083a280c70aa43704015822a152400a869b00c60574b44851105ed018e00a82350a921a6c08a84ad00ae018c31780870e7e0bbc32d8be30761021e00a80630a921a6c08a84ad00ae134411a812b06be16c427e939d2271018e2a480150d3604542568057046a04ac1af808702a616c401984e5039e12ac03182450ed5018e11a844f06d20d9432d84ff0761015e2d882f704ba0fac0e795d4802b04542a48235002a0854147815f02c2018c0434015901a00e40038b7907da1b2400380390a920454b54801501c60adc180890b16f62dcc1fb85b91c7a41d427a805681c7152411a800700720454256801501c620345bd81c107460f9c17841c1846a152408a84ad01c60d7c04385970b4e16a40fe84fd03820c32043c549022a12b411a8087040a0bdc2828952838309a417b850509c9038e07181e12b39018e03181c087db152408a84ad046a145c043821507d9021e2a4815f01c6021a1f6c549022a12b41f68516895b011401f815c87db001c01c8549022a005426984ad01c643f40ae815f056e0eb414d82170db62dec5bc86810d161cbc3a783ed116e0f9caf445178a0a0974271c6230db5134e00380390a9208d408a825b2612021c10b8b731c8a424427c909a810f0a3c04340158a92045428b80150d8e1b6c3e08362802b03a407181150a9208d42e1862909c61414269851b0d7e1b341c4821b0aae13f42d5801503fa021a28dc2350a0a0d7c2a4851b0a3e0ca436f451f822a152411a84fd002a022c0378da5010d146e2a4829d0dbd145e08a854902ba00fc1d686c70f5e1b6c14d85048a23028489c45078072001c5bc45058c52097417644ff8cb658d227ec5c328c608d401281c1009a139a1a9c36706a64cca279cdf11b2a0d1c70e44f186521b62161c15f2aa20572101c2c3040513b616189c689bb0b0c528401f8586007a124c2c3049103e616180f882930b0c0a444cb85865302081c2c3020501a6161806880e75b5c03943bd877a01ca0b1c16300e5076e0ed8072898323ec039403d807a01ca0ddc1bb00e512ee161938289470b0c25144a78b1a01ca241c48300e50cb6161832c893f0b0c4ad40278586009a245c2c32aa5121e161955e88ff0b0c9b4447989fa01ca235c81900e50e1e1c3807288d32cbc039423f847e01ca016c02d00e5119e305807288cb51a4039446185862e9a22dc2c3173911661618ba884ff0b0c13f445185861eca227c2c31765111e16193d888870b0c4c544418586231221ec2c3174910e616194a8886f0b0c51444318586586a1d5c3ab00e510be1618994885b2434039437786ee01ca214c2c323a51096161922882ef05dc039441785865e5a207c2c32f8d1036161929a88030b0c9d143fd85865c021f6c2c32be50f9668f807287c70b0ca0a43dd88d601ca1ecd63f00e50f5e161960287ab0b0cb0f43c985865802192c32500e50f0eac08072875b0b0caaa4363858655821a2c2c312850cde161949e8663) (ReplayFast.packedGroup 6 0x74a036c06d0702106c03640798292034a036c039038e00e4036801f167e036403c85390d9224fc59e87d50a460eca03cc039168201e401c801f167e01b428c80230a962c2c54f964f0316036c751407980722d0400f8b3f00462cf403c8097153e084c09287d51e11025e226806d032e34aa03cc039167a2d04036801f167e03645258079236901b601c8097021a2d0c03681b3000e0632086c06d0366025c01c91f7168a57440868a9f0ee20c7c525406d8366025c01c81d103822d0c036821700722a7c52593db168e00bc1ee95d11161070604b80390381074601c80970366074400f821d167e292c06e81950a662f6a0e8c039012e071e5a181c1800e48fc54f409783660e040198096837f00f42288100825b17cc09641b3807227c41c0817d007202644f841638ece058c3b2412d8bf204b2036c21d00d904ce0228132831f0b0401e417f85562c420b7c0c3071d0496b31939f0aca0402030c539024a01820b6c4350381058e39f836a825b0dac1778768820336cc15c40f982e20cac1be401186ee0042069d41b04c902be0ff83e72649029e2f882350bfa0b447a040618d92098a00fc061014e4d7c05780a70072018400f847b14020ebc23740af80c2029c9ed80a700c216b491d85b9007211ec0578ab502f6444ca228417073211341d3819508fa063c3de884b036611d49a040af814e4d7c03040a7814e007c05785ad08f6284c91d837a814f00e4030801f015e005c053803d140608fc1f282170896064c4768b4704962bdc1da9258814f00e4030801f015e005c0538a03075e1bfc06989d6814f01841d380af0b5a48ec07c80a7089503e60308017002a05ec18588430d02033c6d940a7a45e0186053803900c1029e00f80af0b5a11ec5d1945907f1018600f80af0a8a11ec2e28061248226dc5318a6111ea085c00a8d9d02fa15c437f85611172469c0b8839507ce095410381ed094901860308a1b08f6298405781dd14c5018600f80af08f6486c151848c80a30774500401f88f602bc08083af248200e400f8a61152a298a00fc039003e4c1c2a2847b015e04041d7924100a2105c9af8b6880a34c1c094801700f23c2c68b851d00c20e649af8b76805700e45b1401f82c605b4873801f02020ebc92081290a8a005c09682db00fe00ac19d937300a2029c09a8f4f1d020d3c1a48343203e402488e8ffe814f3de4751834f06920d0c8479059223a411a028ce2b157a074470f83491c86447471c402b82020ebc92090e701f204a400b8545003e01fc053805100ca00ac137816d02c604b416d82ed096a05fc0df8e2f1c5605bc72041bf826a422c7bc8fad04861f843f4914d0f2e176ca92417f80a2019417684b5002e3d3c80d8f9b02df090c3f087e9229a1e5c2ed8266805704a4015416382da0bb4873801f02020ebc92081290a8a005c0a08163049600ae056802b0c6634fa0b1c0af04d6040207cc101248205b400b82ed02c603e41c3416da1ce007c08092410a8a005c094812d065a01fa081cc6b01d731d41648cb6803f04041d79241002e007c17680eb04de040c231866305060c24181814104960f04299905d1fae416c5278fa4820704041d792410252005c00f82ed01d603e49ba85450dba1b84181814104963e8c2998d4b201204f482c40f981da0932075c101075e49041e280530af1037e11c85f30bf219cc1e6402b825200e41ac401f8252040400f83452482151400b80df21ce4dd200fc545002e05bc08081fb040205fc00f800f002e04a4005802b036e0a5c2ab868b08f602bc1d792410a8a16f4a0d816d088645b407586eb01f206fc36784bf061e04f41508533201100ae08081fb040205fc00f800f001611ec05792410252151400b85bd005606dc34582970aae05bc081916d01d61bac07c416f808a05ba0dbc1cd088e050200fc10108f60ebc920800f036e00ac00b83eb008a007a0dbc5f50bd219da00fc9d90bea17a40db83c5003d06de128941a82ff05fc0058017036e10fc89c8102836f05fc2d6854505e6139a0bfc5ad0a8a011c8bb82f309c905be01f80de820306dc0804061895216b4030410182de071c080416f815e16b40b79459089600e455885c508f604040be890f096a05fc397923d10fa22dc32691d12d4a11a20bfc6ff0e5e035c43e923d1086469c45c88b7117e22f40b8817f072a474442993590aba1abc356860d06e220b437186e7065600820b7c1010b5a151400b9269144229fc848851d1439040605785ad08f604045c98ac7073251641ea8a7500f205ba080c47b04220f540fa821107aa02bc23d837b0202228220bc03916cd0f5605785ad08f6516453f8b8515764f6c5344211815e11ec226977d159e0f54512817b04210f562d6847b28b207d219fc1cd07aa506a057c4b9015e48d42b785450b5a47c413b406f80de0092057c47b0b5a29fc91a856f0b0a48ec3658039067e29840578ab4867f45e49348a5d14b211b450d40af815e5b82015c3870b5a11ec00b833f17464fc453f821903161c4458d80ad0056105c0bd89b51456293437f807b1ac1105e37f8ea680572aa45748a55005627d219fc47b067d103e00b818b1cc90cfe388818b0072574419f4387807a0f1c00b838707ca11ec8738039081d0e1e2a280172296105c17684e92c72062c01e83c702260e1a20bd14b0996)) (q (ReplayFast.packedGroup 6 0x1349cf85590ae615a422484d500f231ac1c6865d0936028c0c440318082030c63a8041018600c41b38c97006e0a4c1488279196a314c63e8bac806f02ac0208037049600f40188373018600e404640ab8b42010401880c3006e0dcc2c881670ed50236ab38cbc80970e841d29566806f00dc01880410186012c05e806f1799012e2ba8569008200c41b3804b0ae6124c24c80c3006e01e4635835b053602ac03780f7071901be0598c74809700c402486230cc6097201bc03100920104061804b046a15cc2b4803702065a3405f808d029605540378499016f0a741b140378062012c2b98569006e12642498f5102aa5a34bd040378062198c05e4031806204940204031808203bc1b4835d0186118c11a803101c631ac0668f55016e03ac2478bf919622f8465b8cb3006e184c6cb84bd257a1fe2075c0b7046a3d540758cb5192e2f8465b82931b2e44dc3ff8039064102de11a8f5504660ba433e83ad05362fe46588cb5190e2f8462980370856059405b823d06a1038e071804081ef1b443254031808200c4071c0e300cd00c602080ef0ad215cc24a8499006218b40618235179a03dc08184870ce204ccbc140f7818600c45e6862d046a0ba407b4125818631d2077c04101862242046c2350ab215cc2b4849509260eb404640e38096227a046c08d0649033602080678186049a020c0ef1f3e038c01f804107c60f5c0f08067004603ca033c215025604945de834d17a9010611a80ef01c600fc2b9856925e6124c0a482d9029e403400b803d1f3e168c2cf85590aee05ac0488025019a019c02083910451053e2d1859f0ab202340a780cd004905ae01e822d00cd05262ab94091f3e2242071c5690ae6126431185570e263e7c44885690ae612643118495046a052407182d901ed0526331842482570854600834d19c9049634082d5042a2fcc1a68c7e81ef1b4c07ac6592ac503be02585730ad203bc01e84cb0802188c24c80a12f3503be02285730ad203bc24c86632e3d03be0d8804b08c608d42ab85730ad24bcc7aa849302aa5a34635979b05ca03bc127829b0e2616842c8876b18ea03d401c95d081eb3354672861301e903be2b9856925e6124c0aa804b008a5e6c172968d18d608d47aa846304be17a463a8c5d05ca011412f860701de2f8207acbe701df314c65a827d1d6d03062d185770602536420f40ab97922f1c1c18bc480f32f341638c7480cf306460f855b17d5012e2a0804a80b708b460b404b8b3e15cc2c8856909ca139c24a8493075a0ba2019c1370181006601e80ab0032049400b85cf00b6012c09588a8803303bc00c803d01ea019c019806d0492520c0698079067e2f4431482610222003419a8208803303d403380c3003102ae02d80f5024a10746fb80ab007a03dc09280c304c2003402d804b04920b9c01180f5066a0812092c03d01ea019c5cd40f78c5202ae03380f5083200f2033c0130ce6016c07a803d0156012c168862900cd02ae05580f51c0a00f404c85ce815719cc02d80f501ee18a4055804b05ad02ae33980f70c5203d405540f7807a00cc16840ab807a019e12d94e280c70414055816b134601b202dc03d00b6096c07b8673007a016c168862901ea115202dc0f70ce6063c031805b00161a5408780f505ad016e088805a80c703dc339818f001600f421380c300460b84b73806300cd03de01e80f701ea2e6a087c03d04c20edc12e40f7807a5e84019825a81eb00f407b979b02a6127c07a842709660e5a07bc03d2f3603d408780f70005043e01e810f024a03d4259862505a219cc1cb4125896603d40a48043023a04920a4c10f007a092425980f508b60f7c0e4806c828b0df4746806c824b0e5c01e40f581ea096c071410586fe399403640fb8c2a3b2c78882471c4501be2bb85730ab201ba065d79b007902f6314804904b9004e00b8013084e02f4064c477020902f628080cb002603249cb801f002e108c09283e7017a0ffc07d40bd807a044400b85af017a128a07dc03d2f360e5407d8a0513aa5a4450488a92f9e38344e083b91ef903ee37f8c6d01f5032e00f803d02525e6c00980c902224e5c00b80cb077201b43828125028a10bc19b80f28197004c9cb8129022202b400f803d2f36005c211818d05fe2cda064c013003e04b401e8017019258340658141058a0d5a065c2492bf5032600f803d002e47dcbcd80d3252a353c2d7801f002e032c0df81490eaa03242b54013803e00f400b82212f36004c0d9812d29c506ce110801f007a5e6c009818d002e538c01e8017273e044405e842f01e619cc31482d0831b007c00b80d3025a034c01e939f022210bc49d412d807a044427640138442007c01e979b002e2e6c00b812d0442007c01e979b055a005c210812d0292087c110803d003e01a40658301031a152c00982f90daa0acc005979b04ba538a0c6c0c90036002c339801f0dbe535c30e82d1031a1d5455c837900da0bc4207418d8b5e15ac925412d802e1084110801f007a5e6c0e6812d06021b62096c01f0432088401e979b002e073403480cb020210840ec821f0b7a4e7c311830107fe1b742e6812d031e002c06494d704ba0984079865b06ca1c34b0a9238825b005c08081cd03b216f415f867b025a583407994d5009205a499b8024829319cc0c7410d89b65e6a04bc03b0086) (q (ReplayFast.packedGroup 6 0x1b1c0a08027057a00f408080f7009200443b781d10db60004114822d08061e2438c82df0c0e187c31080b50b16258c0e280f5028a24cc32384b5154a032c80e8f7f2106357c84682710e89032e33486390d0e22643584001804604040a080bf0ede074406590b9096a3c447738ebd1e1600042858ecb111a0bec4338e2309f21782065c023007a031c0a08101017e074406a80092a8a025a063c0230195025e01181010076011c0a080970e660efc3c4833b05fe412406340d5804600f407884b51e223af4728866904820cec1df8150804f008c0808141017e0124008836107fa4a8c0b2802708060352013c6c7017e0ff42e083150f1215bc2bf80272c65059601186c70282059417d82ff264658341014049804600440bb86c70282081417d82ff264601240b28935040e1984386420788860ac2024c02302820bfc17d80f70d8e00f415e804905620abc103803b12c6082a024c66106520122103c02302820bec05f86c70db60ac4a88852f287d081601181410d8e09bc3b781d1040a0be402c40ff81fe226a02cc023213639147d880590639081601180f70d8e13c43c2420180462e642a98f832136421c25a873683e31854a81824282ff008c10040178d8e1b72008c023002e0044a2591d925ea03dc19480b3804602ca008c02322f2007ca2580f7002208141c486230b7e0402008c0230d8e1b742a581d1213619a481080f72896005c00f8e45040e0adc0088fb118fa0be46b1878502621cb40f8848c8023008c81086c7213632fc2e0876f00b21d2c137827b04e209e42488d631f0641843bf83ad007e4bcc0bf8010840f008c0a081cd0622166c14e9544840b008c17f85bf039908062d795f483e700e402841ed80460114181814083c3135c02384ba83a7011c1a241d1804642620e3c0230b5e57d439e81f3038e5b0c350979b03b25b941aa806c8393008ca714139804604e20e3c0230662538c0e3802306620e5a0e3c67309b907060118cbe837f008c84841b380460e5a0d8c02304ea38ca0d7c0230821067e011814082cb008c0b2814081ab008c11480d482cb008c0bb80bf08fe05142208164831f008c3b2418d80463c520bbc023020105ae01180d482cb442c2fc82c0829f008c019414b82a606620a4c281064604dc1664023a4ea008a099c19d264a083417d8b208223135c02383c8814b00e4052403380664082084c1110209041ea9e8039000e0fdc5bd40a78472029a07dc2a50915031e7878ebd1d4203ea002c107000a042205cc37d018d026605c959f0132283a096c007160904ae01f83d6824f1a6c00c412586060b0a061c00714bd02c604e943e80df0114311826080930b7c3c4403395ae00cc15d8e1b1c0a030c01180b1081a387409381251c1e09842f686232b9e385c6f883411bee078414c830d1a0500ce16a82c721323fe401180b1216e00cc0248d6b00dd00ce16a90990186103485780b1216e008c1638ff904c209642f686232b9e42cc828834120e2078414c8d7500663eda092c02300920492093c0230186096421481259ad613ca091c31b13b9047e93a8b44822f3c247888d171e1a3b9c14a8e2282232f74011410f88ca089457c40f7846a08e40a040f586fa130c88540ef8e92038a01bc05113fe280c020803680a3280c02089cb00a201044e58a030fd620844fc844d098e27f2020c17700821614109929501c50106020817701c6438c077404180822eac50140ef808203bc4ff817710ca272c38184f681df0104075c8410815038e500873501d603bc71293ed247a05c41ca88b71066448407140f3ade60baa077ca0124d20102075c9ff02ee48fc4e540e399fa272a06fc03f15c9033611580cb878a014c77d40c9823e2eda060c61b06ea01b205ac3bf00c502ce1e2805320c1018e03181af00d902ae10d86b905be1e02049c12313b9015e0228056811b08a4039c00715e501be82883471d65019e08b83ef13ba0fbca8b401780ce00f40468111085e007c9cf812d00de005c0798067011a007c03780790bd6032c00b822100e600f2046c01f00de005c08080c9019501e6022810e80e71374240406f803e0062033c0172bb5016e1c98a82809b405469f90191cb23e6a025c039130501060208099002626fa020c039136d00de900848c806300c49cf803701861034172859f0b2201ca01bc0310c5e155c01b8041009a012c386404d80de00c2025c031273e16842324041806e01e4018939f046a167c2ac85730ad2019c24d808d008200f41128795077a02d40488053192d01062b98569093601e4018804d273e18bc11a85570ab215d42c882f70082024c14d80a30096067c0de80df0346192c95f80c100b5023601b80310c5e155c3864067806e02341b98031273e135c033408d806218bc9b740798aae538201bc031006e023415382f7009a18bc7d1836700f2019c22482350aae2f8c07a408d806201343178037021e4e7c2b98569011a103417b83bb054a010424d8c170a7e08b2046c0310c5e4e7c11a855717c611aa03cc2db05ba0f2a037c66305ed012e6358103089201e201bd237006d01062b985690a8658f201bcc97006e00c49cf85a1046200f465e8c87068201b4125804a806f00c4026939f046a15642b482f7006e040c0378c97190e2f3426b80bf004a02d414e9030806f00c4206837905ee) (ReplayFast.packedGroup 6 0x24e001803901262bc402d882115da062c4ee832f003e2bbc09191b48127000c01c818b1042024c02d81a7015a277419785391ae1024e001801f0125016e0018039031627745168585003e2bbc02d8af50b5e174443085390fea2a0a02dc0030072016c0898003007228b40578aed003e2bbc02d813f033a084c2c281ff289a0f9c1ca8554815f000c01c8a2d0b0a016c410854b15ea08e4b3d8597047a2a0c0ce80ae847b077402d4239800600e402d882115ea28b410981128317000c01c818b0b5e08e4ad88a2c8473000c01c805b04724f6c5414239a1d2062e00f80030072016c577818b000600e457a872f0b72559c209944504722bc211dc053250d08e60018039096e5bcc453884b0e4a4974b5f839515da211c516418b8006016c01c8af5042e044e0ee8a8280b7000c01c805b15da007c5778af7027e45e4578811306aa2bd40c581231675062e001803915ee016c576801f15de45e45788515241228b40bcc17b00d5044e001803900b62bb400f8aef15ee45e4578851515be08e49048551145a0f1c089817903163a6211cc00300722bdc0178239038e0f7211cc0030072007c0918af722f22bc402d8aed15de2cec57a405b8006007c01c805b15be4e5c11c812329cd08e60018039043a085c51688ed1505016e0018039003e2bbc57b813f04722bd42d7840b02fe5964b90870b0d022bc44ee859900b508e600180390472000c01c87492ace007c11d9779009e05c40918b33082508ee00180390e92559c00f821d0246013a11cd269145908ce36a80b8839f045c07a8473038906e601d803f02ed05a60018506818f000c06340638b16018a099c2f9026504de004813701a102e60e7800d08e606fa046c0030119029e11a8239017100f60218013801200f40b440038026000a019c0330371008e01180a681ef008c07b40638046018a118c02306c10136011804c821f008c087422b804657d2110c02308a9040e011810280ff008c03f41ad804606b20dbc023036d058e0118162843f008c22842198046247a0a1c0230285085601183d883d7008c0f5421180460b3a0ecc02303b1082601185de840f008c5cd41cd80460732102c0230671080e01195588403008c65c41f380464f52069c02301a507c60118dfe83b7008c6fd41cf8046421a0e5c0231fc1071601190148373008c84541ab804642320d2c023203905a60118f8282cb008c7bb4151804631da0a2c0231d4505060118ffe826b008c80c412d8046417a093c0231f35045e0119016820b008c7d64101804637f207fc02319f503f6011905881eb008c69f40ed80463f8a072c0231fc9038e0118d3881a3008c70240cd80464252060c023213902660118e4480f30b540e8403d85a6074201ac0231fae0b248044033804603446fe401980460302001c0190006008c01e96cb03a1000e0118019007a104401984dd0bd606f403c842702a6000a00cc023024e0064340803d019a00d48bb843129c6002c062862907ae097427783e706020ffc36f85490132035601190211b8e381201ac023019a006401e8b9b072e19f402284db2c5a10dc00190211c8a4254848829b00690336011803d0d9e03545cd83970cfa0114b16829d01990356011803d22ee538c1d68002806b008c2038034819b10dc18840cb80464222063c00716c902e634d819e816b008c7854097847602e2046c02310ad020e011907a80b3008c77d40518046305a024c039000e2d0a021c02307e100d67d8813513c9009e3a18b0e8023004c0f9802702fe00e402080110da22372013c0390026038a008c01300a2235c02e817e801b008c6b1400980464082000c023009200443b781d10d8e03dc0808141004e0004021800900b2003427582f500ce00d47bf8d230cd21efa01ac0830046357c68586690c7200d407f86b08107008c49387e1229a54cc84d406780463ec202cc0230ede40847c18fb104e20162006c02303a2004407b8101028202fc01380010092010c004873d0e861cb415e803d0d8e019c08280c10dee2ae400680d5010602d41144083804609cc146834b0349019e01186c703a2009c0248009007a1dbc1df833b00ce3c4475e90491d9619a431c86b12cee090a033c023004e00f436381410092074400880f7020200040048743057a072c033809701da020c1a59743039e0bd410040838046020c01c808c812f008c36381410022009c0008743057a025a05ac08721de04b204bc02301ee1b7436c834b0aa5019e013803d002206ac1144009800200bc011814105f20bec0e88011009203dc08080270002010c01e8009019a0f1407240098046050417d80010b520be456486c703a2004402480f70202009c02180bf004600f411480d50012011c01d9545022d010e01185a9007a02fc3638043012e0be417d83a3005e02d40c18025217208a403295f71dce3af47838e231a2e0a1c03340b5804600f406640978d8e010c2d4803d005e42e419d84b5012e08a411681b90806060c07e409780463c4475e90490cd207c2000c0230282009c01e8101017e03dc00885c10002025c85c80430196082c0b4875e812f008c3638141012e0be43c240978046040401380010d8e050401e80bf009200440e880b503b6032c04b80c68197476411440b5807a170407680d50452100c3d7878903f615d426640018046)))) (q (q (ReplayFast.packedGroup 6 0xac16982c901ca04220d4c5410055065e094979a82f3150410c802a81df03d4077813481cb03940de80e281cb06f40728475039505061c1814082cb0bfc069415b82b62cdc0084109835a084423a816481df11d40e240c18466086202ed0e702de042458585dd02f1016614781a880831c440604037815a014c02c40118022010401c8036808300e40dc8215008208d407781b5032e0172020c039008109362c1802a83475a84015413b807204fa097c641034604bc09d8e3483470fcc72340698072068a00cc0690031092612480618dfe0182124c16f165204e2042c0852d9a06140124061963e353421a817b027d00660308019033d041e36d83030399000e00181068167000c05940a58006029208fc003023d030e00180c28083000c0204037800600da077c00301dd012e001804a848f000c1bd40538006014a121c00305090906001838a847f000c14f4191800606420ddc003037508f6001844a8477000c1cc41f5800607d211cc0032a7908d6001848c8463000c48a422d80063cca115c0032ba108a600183da844f000c1144223800625f210dc00312f1085600188d6840b000c4bd42038006089a100c003044507fe0018b7083ef000c5b541f380062aba0e3c00316d9070600189708373000c4ff41b5800628020d1c00316ed06860018a5c8317000c558418980062dca0bcc00316e905d60018b7882df000c5b7413f8006296a09cc00314c104960018a5e8247000c531411980062d0a089c003131104260018ab481e3000c54f40c98006286a056c0030789028e0018b4680d7000c5bd4061a7a2006429c801f0d9201a40e68061221e115c2c181b52e55018603486c9046a0184188829d0159018600f801900d207343648539046a0114064801b023203c200cc06127a200643678539127e00ac00f9663017100669e886cf0a72164c284845f0b5e028c49f8263029a01ac00c81c326a9006615482ab00320422035c53927a21b3c131801f29e6028c0a685930a12117c49f80a9007e01aa00cc2ab0552446400c410fa13e11cc8504061800614e42e8856d00c235b413b40a38bb2175c2b68f3080d701a4069403180d600aa00ac03109c200542d4859d0b46165c21c8206806300c40a7408d80061012018c4d70dba1af426e81ae802b04e400a808d0006103401883db099d023600a810f0245005609c804302721354089810f003e023400a80a32db60aa4103815d018a0ff2051c003024a081a046c40d0272189c26a8113021e007c89c80a307760232051c663046a1b7c09f820705fa0acc051869b003e1a2cb0a8003045a5e8a09fc77d071104e6087814e8227043c17b811309aa05da089c10f05ee044c091c20308760704267411385ee043c0218afa821f043c27081af017e0ff2087c4e1021e08c4018c0312271043e27084d109be16ac00183db081a080206dc00302e9031e001800716f502be04f802a81571bac3798378812f04e424b802a812718a412e800b0862081a041c5f1046a1804386809680d73ca479384711e41018e983802a805b059c3639217040a512c013871b0b2607cc0d182bd015500860019179003e000401580210022018c0358b6b005a03641cc89671d5d01aebbe801080c7000c8bc801f00c500860019179003e0004015920900422ac44268a1b0b6e11349a0847d109500860019209003e020c010849d14b623b403683550a5900860018551241201ac0bd80db11ea00841aa8a608043145422686ff004101ae28a806a8107000c8bc801f16d612c452e4063955e1a14558802d16762ad2024c0d9135a10d441d9656804346dc54b885080030084000802b22f2012497a800300c649a452e406380061cd400f83172de60f82024c003000245e400f802125ce00ac5b783990a2a01240bc8a608093000c9738001003e00845b78f1d04260ea4790402187d2100c0414001a5ce05a439a802b0002016c32a83a50709000600192e7000201241cd926d02d1000620180010042000c36383bb244616a43c240218afe4ed2000c0010afa15fc0d0819d0d8e07dc3c487430652442ca3c821b04a6018c15a80190c4a06e40c44001a5ce000401093ed02d1008600183a10125000697380af27f6043c14486c7073a082c49a80c7004257ec000410fa5ce02bc10440c78306114c1348390815f0c1c3308388815b571c24886430c46068a049c3a7018501f6001932b14b500ae01c802a805b000c2d781c7042900ae001802b091200b48aa8b68805700ac04990e3000600b45b49245000600b45b480ad13f2296403e88c6815b000c0158093015a43a455640ad81261054056402d8006024c01585af12da102c11586250726122467e84fb0fae2cf48ce816f067a2d84b45802c8057000c0158aad012602bc109836d00062d9c54a8b688057000c5b3802b03ba2da2015c003015a024c8bc801f082a00ac5b08b0b13f1024e0018093018e48fc244405d8d8e4c8c02e83e7002e144cabd407d800643fc8ce87390b7249a403e8b672f2259fc9a08b61019e10cc08740ad800602b452c93db16d203ac057c00314b249a45b340ad8006296404980c7243e1222049c00300722d92000c715000100ae001802a810f000c11640738006102202dc0390006016c0398087218e21bc8908cfd1505016e001805b0072024c57a81a70475) (q (ReplayFast.packedGroup 6 0xac0e385f70311008604d8021056e033c1e980f903c9028e00583bb04960b2cb10809a813305f401c8007218e21c487f929f01e24804051400580720014092923f0185021e0ee8000800b069c002800701c9017e010800080132c8c016823c800b02cc01c80870012039c12080b9013209bc07480010436088c3d68327018e200c3ff88070e5e1e4c3d5800501da1dd48d388c90b7648649c4805f0a8d03b605c87ad0005021e0d38087031902ce0d380b281d300e4073824125ce2eac06340e7834e07bc072c203031900ce00f803281c7060c0cd81d681c300f40d140df8172032a04ac089012a067405c8058812304a404840d58252089a043c129010d033609482008023057c00840cb82c20042057c0af002103160ab8010817b154400840bb82b2004205cc115002102de10b80108117022c00840ab828e0042054c10b0021029607080108143039c008409f82a60042044c089002102761078010812b0254008404580160112016c00b0059024e04980f48137002c0f540978036063a011c00b0045024e00582248123118c054402b8a6a00aa03cc663005501de048802a80e7026c015405d8072068202bc0390245014601c8112809b05ec09d404b80561534008403d8a9600aa01ac09d002100c600583dc805353540f1402182ee006e0b3800b801600a400d821f035d006e0a7800b8016004400d80210ce60b0406280d48043081c00dc69b00165e6a009c5f50e12058a005c097001601740e480130c52008400d800c804300ac009862903b2002c10380cd0ce6195402d800d02b204ac07d948706ca082200ac1f90069004e0098177031e18b400a80210a9e041c06f815d01420972010c013012605da00ac01302ee0054005802b227601e4010809300e500862388020802b004c00a968880270174005c031033200c40058013113e05aa009c00d0062004c00580e902aa015c050819900520fb2018c69b001600340aa803b023a06cc314867d01420eb402684450061002e005824480370284245400b8442006c028800b1dc1006e114812b0019002e110862903b200a421c84310eaa002c00d804b00ed00d60fd81fd03bd00ce01c81f6805300d42d8803d273e00cc04b80a5005200ac039847100f3076c03c81c480e704d403c81f0805300cc01e8035012e003403985af014a09140a681cd0a26165c050809f0052080c1d8820c814b00d42d8803d001a01cc44f814a812f00f4049c3ad001901ce01a85b12f36053a01ac5b1007a00cc2d7875b006a0044bcd8073005600449cf851301261b7c1d68663017a0522049c207060604ba039c5270a46064201ac03d0eb616c49cf80330b5e164c04b8093014a01cc0158629040e144c0ae8303045e00d2052c093005616bc2d8803d012e164c0198629040e4e7c289848b2b72057401ad349022a0bfc01a804704860fec11640938b6200f404b939f2852024a04bc03d0eb619f40068073875a0a94104405d82a60032019c03300ba033c0a7405d8066033c3ad800d039218a4025c3ad01f60822019c5b101a25e6c0068155037d00860198159026d000601c802102ea000400f816f003208ec12384a10b721ce47809244804300041238007240207d2000c039000205d48f0800102d233f40fa400180420004008854d0072012c00f92092e0e05bc09c807303ea2f7ca2f80dd07ce119c1c440018042000401c805c804300e40104001812e00e409c819500e6000487388fd02dd025e0008039023e012c109819d073e082a03fc21d0021009e013837680df148cb4a818100da01ec32a9225269e20e437b87b911be0f0a022c1670496196c022836480ab161c015404d854a19f2023c10f1acd01160cf80130579010e15a828b00b500d623180a4805315f42b882f7075a124a006c00d0052112401a8029001a0304015854f012e010a01ac029001a004401a807f0176111c021403580520434006402980aa00a40068013008a013401a80b701de011c0154029805202e400684d72f3501560068013008a013401a80b7005202e400880e503c2135c08881b102620422026c013017200340de8102808b004c05c8011001a08a40a8806f081a039201ac00d0026011401480b92f36111c0de834509b242fc0e8800d0052135c07180b9002206c40988013096a0134037827f006a049c31180f700aa02ac189831080ab0d6c0a0404d801a03940264047801a00a405c85412f3500a605c801103a2003403f80bb0052111c1a281b7035a011c0f6813d038a06945d882fb104e0bd445d8126805303fc231800d0172004403f80bb03a2045c6b8814306320b2423f80ed028a0c0c0d582fb020a01548e487f10fe61e7c43480290a4203f413f80ca81ff003405c801100fe02ec01580ff088e050a07fc0b901fe0044006807f017604f422381ac81ff004403f800d03a6073a061c0c3019103d61779296817304dc00680ff002a02e401e80970055038e07a82c901c5025e04b942906c504de2a480ff801a00f444f81ae801b00340a740678cb200aa006c207001a03fc033854f02f200ac01e913b0181019e894815c801b003409b802b01fe1b540ae82fb0cc60024033827b00b504de0608463002a44ec02140ff802204dc06b80fe82f3135436a8178821307440d682c92d1a038a072c129012e5e6c086854103a2) (ReplayFast.packedGroup 5 0x440038003031a01fc002816d001d005602d80150d02092c01080d3056e017c01c80070006063403f87350e9e22dc45f88110fa2460442983d103ce0cac0b881bb0dee497403e40218892030200ac05b0496001c0c68005007205dc0cf80cf018a028415b9531002a0004027873503d21f2440883cf07ea08c200ac00302fe08e404680468023000c0c6807f0072004400c81a08023000c00c80150021007600f81f6802b00549348000802b03ac0014011800a00e40c593db00d1003e01c81f3095e04ea002c005002a008400e800f0142004400180b701ee0d7c05c80590196022c04a8036803b000c00280b700420072008c00f000602dc05480a5002100860018005017900560018005017a005400d8000802b001400180b7002a02e4ad64015800a000c05b80df0d020f9cacf8005000602dc00a801d8172004200ac7490006001405b80ab051e003c17182e9014202941368015004a08dcb218050802b022c04480ad0051003e00180b7001a001c05e80230172004422c803b00b215c42ec4007803e000a002c0050006007c109800b000e1614047819d02361c741b7812105fe0214a798091007e034a004c0d9009d0016001801f0016002400285af0036004c2648c02800b0014000400b803a003ca9481d880131934001801f0072002404b8249012e000437f807900a602b409640098c9a000c00f86f70c3e0e4c00480010b5e0114070805b00a6515c026944080131934001801f00721d24124807900a64abc54a8056800b1bfc001801f003200e4934873523ce0174523813e8007000c0008005047e25740414005831a008493a806d0006000437f8009000a0354057800d0016431c439886d2d360052005c0210006000437f800a80430014001927500da00e406d818d013a000437f804f23ce035c45e886d259a0056390805b0c9a0052004c18d0012000c00086ff2606001401090c7236621cc0b8886d01061c84036864d0caa005402d40218012000c0009303000a00e410281190042016c00a864d129100561dd824b051211e40218065038600d412a80d5033e005409940218006000437f8655074a1862004c00300021bfc30780030002002437f8005031a0274005cb1d0481002600193eb0001001e0ce811b00aa001cb6681d5030a54a403a815a800f067408d805500e601dca94830500b200940b2835301c5000e001801b01ee00b2001c01b01ee002c863886f2242001c0018cfd0011002e01c806b0e72081404c800b000a000c92288c71192467440990ff10da006c051805b259a4b0495d86f70c9a008412b802b0db659443618189012617dc0e3402b8352))) (q (ReplayFast.packedGroup 4 0xc0078001007a001c00580110dfe002400a822d004e005a004c007000600340078009000100460038005007207cc06c800d0006003c1998000801f16bc070400d801e001c0028003007200340648019003e062c0f9851d01b210d487291b52d2a1bdc03d8171012e004c02d400d8036016c32a80070022000437f94572efa003200dc0110002003c0038003003e006c68680128037000c00f80190276012402e401384960eec1d58255056a05dc0cf80bf01610046001801f000e004c02d806f00b6195404b8039000600441aa81ff0dee0056afc87208027001c001800b0b5e006c04b8013099201146014011814e0702007c007001e2ca4001800f007a000c0038005034e033412680d90006174c2d793390001003e0038005034e03340018039001e018c0f981930006006401e8033016a05cc970400f800e00140018039003e00340c381f2801b000c01c80190039001e001818d00fe001c006804b049a004401c924b00021cd437f926901e604fa006c0070022000c0c6807f000a00540068071013e02ec00780dd0a2a040200ac0210036000400a8003031a01fc003865500720182010c01504de063400180bd0dc22fd436e802302ee027c010402384ae0202010c19f05fa0bd200ac05b0496001c0c6801500e2027c05d81771f32) (q (ReplayFast.packedGroup 1 0x342000c003003e0034001803d00160004002948b045900160028039000207cc0068003001e021a000c00d0006003c00086ff0011002e00680670c9a) (ReplayFast.packedGroup 0 0x400185c5007205f4017803104560102000c003003e0004003819701ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37026 : (runProg 6 (evenMask 217) (s37026,get4 s37026 0) p37026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h42 h60 h64 h78 h87 h88 h91 h93 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u42 Z2245 42) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s37026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z7635 u88 88),(R u1 Z3 1)⟩,⟨Z758,Z4866,Z758,Z758⟩,⟨Z1608,Z6218,Z1608,Z1608⟩,⟨(R u113 Z2519 113),(R Z7005 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z164,Z3774,(R Z7778 u30 30),Z164⟩,⟨Z998,Z5195,Z998,Z998⟩,⟨Z1869,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1869,Z1869⟩,⟨Z2734,(R (R Z7229 u30 30) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z309,Z4102,Z309,Z309⟩,⟨(R u87 Z1189 87),Z5389,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2018,Z6727,Z2018,Z2018⟩,⟨(R u60 Z2959 60),(R Z7356 u16 16),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4581,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u27 Z1361 27),Z5809,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2241 107),(R Z6901 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u128 128),(R Z7459 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u65 Z31 65)⟩,⟨Z823,Z4930,Z823,Z823⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z186,Z3837,(R (R Z7807 u64 64) u128 128),Z186⟩,⟨Z1024,Z5238,Z1024,Z1024⟩,⟨(R u45 Z1892 45),Z6556,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2777,(R Z7258 u30 30),Z2777,Z2777⟩⟩,⟨⟨(R u87 Z343 87),Z4250,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5472,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2060,(R Z6781 u88 88),Z2060,Z2060⟩,⟨(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4668,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5962,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2323 109),(R Z6924 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7695,(R u65 Z65 65)⟩,⟨Z904,Z4958,Z904,Z904⟩,⟨(R Z1778 u106 106),Z6336,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2604 113),(R Z7141 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1093 u93 93),Z5290,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1959,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1959,Z1959⟩,⟨(R u120 Z2819 120),(R Z7301 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4331,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1311,Z5610,Z1311,Z1311⟩,⟨(R u120 Z2087 120),(R Z6821 u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u109 Z3139 109),(R Z7414 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z599,Z4749,Z599,Z599⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z6040 u16 16),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6954,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3434,(R Z7571 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z934,Z5019,Z934,Z934⟩,⟨Z1833,Z6390,Z1833,Z1833⟩,⟨(R u120 Z2667 120),Z7191,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z276,Z4032,Z276,Z276⟩,⟨Z1130,Z5343,Z1130,Z1130⟩,⟨Z1988,(R (R Z6686 u64 64) u128 128),Z1988,Z1988⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z404 u88 88),Z4450,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1344,Z5753,Z1344,Z1344⟩,⟨(R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46),(R Z6854 u30 30),(R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46),(R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46)⟩,⟨Z3204,Z7436,Z3204,Z3204⟩⟩,⟨⟨(R u109 Z659 109),Z4797,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6134 u30 30),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2495 49),(R Z6976 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3488,(R Z7598 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7643 u30 30) u88 88),(R u65 Z19 65)⟩,⟨Z774,Z4881,Z774,Z774⟩,⟨Z1630,(R Z6234 u16 16),Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3799,(R Z7782 u30 30),Z172⟩,⟨Z1002,Z5203,Z1002,Z1002⟩,⟨Z1879,Z6502,Z1879,Z1879⟩,⟨(R u120 Z2762 120),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z325 u23 23),Z4116,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1193 87),Z5417,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2043,(R Z6752 u88 88),Z2043,Z2043⟩,⟨Z2979,(R (R Z7363 u16 16) u30 30),Z2979,Z2979⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4586,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u27 Z1371 27),Z5830,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6906,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3263,(R (R Z7473 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u1 Z37 1)⟩,⟨(R Z827 u78 78),Z4937,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1678,Z6306,Z1678,Z1678⟩,⟨(R u113 Z2555 113),(R Z7070 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z190,Z3860,Z7821,Z190⟩,⟨Z1031,Z5245,Z1031,Z1031⟩,⟨(R u109 Z1918 109),(R (R Z6568 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2785,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨(R Z1227 u56 56),Z5479,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2072 u56 56),(R (R Z6792 u64 64) u128 128),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z567,Z4706,Z567,Z567⟩,⟨(R u60 Z1426 60),Z5990,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2327 109),(R Z6930 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3378,(R (R Z7530 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z7703 u30 30),(R u65 Z69 65)⟩,⟨Z908,Z4965,Z908,Z908⟩,⟨(R Z1782 u106 106),(R (R Z6346 u64 64) u128 128),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,Z5297,Z1099,Z1099⟩,⟨(R Z1967 u46 46),Z6616,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7307 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z381,Z4340,Z381,Z381⟩,⟨Z1321,Z5620,Z1321,Z1321⟩,⟨(R u120 Z2091 120),(R Z6830 u30 30),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3158,(R (R Z7422 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z606,Z4771,Z606,Z606⟩,⟨(R u29 Z1477 29),Z6062,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6962 u30 30),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3451,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7745,(R u65 Z126 65)⟩,⟨(R u87 Z968 87),Z5027,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1841,(R Z6416 u30 30),Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z7198,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z4054,Z286,Z286⟩,⟨Z1140,Z5350,Z1140,Z1140⟩,⟨Z1992,Z6702,Z1992,Z1992⟩,⟨(R u113 Z2921 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4466,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,Z5760,Z1348,Z1348⟩,⟨(R u107 Z2226 107),Z6863,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3208 u128 128),(R Z7444 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4806,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R (R Z6166 u64 64) u128 128),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R Z7603 u30 30),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z23 65)⟩,⟨Z809,Z4897,Z809,Z809⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6248 u16 16) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),Z7022,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3813,(R (R (R Z7786 u30 30) u64 64) u128 128),Z176⟩,⟨Z1006,Z5212,Z1006,Z1006⟩,⟨Z1883,Z6526,Z1883,Z1883⟩,⟨Z2769,(R (R Z7247 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z331,Z4216,Z331,Z331⟩,⟨(R (R u87 Z1197 87) u88 88),Z5438,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2048,(R Z6766 u16 16),Z2048,Z2048⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7367 u16 16) u30 30),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R (R u27 Z1385 27) u59 59),Z5846,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u109 Z2314 109),Z6913,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R (R Z7488 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4944,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6316 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R Z7098 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R (R Z7832 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),Z5270,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1931 109),(R Z6574 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2809 u23 23) u56 56),Z7288,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z359,Z4288,Z359,Z359⟩,⟨(R (R Z1301 u91 91) u93 93),Z5487,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨Z2079,Z6801,Z2079,Z2079⟩,⟨(R u45 Z3111 45),(R Z7399 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4735,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 Z1431 60),Z6002,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),Z6936,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3390,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3712,(R (R Z7729 u64 64) u128 128),Z88⟩,⟨Z923,Z4984,Z923,Z923⟩,⟨(R u43 Z1801 43),Z6362,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u60 Z2637 60),(R (R Z7179 u16 16) u30 30),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z249 14),Z3976,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1107,Z5314,Z1107,Z1107⟩,⟨Z1976,Z6634,Z1976,Z1976⟩,⟨(R u120 Z2869 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z388,Z4362,Z388,Z388⟩,⟨Z1334,Z5630,Z1334,Z1334⟩,⟨(R u120 Z2095 120),Z6846,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7426 u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z611,Z4777,Z611,Z611⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z6070,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R Z2482 u128 128),Z6967,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3456,Z7584,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R Z7765 u64 64) u128 128),Z141⟩,⟨Z990,Z5035,Z990,Z990⟩,⟨Z1849,(R Z6454 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2708 113),(R Z7215 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4070,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),Z5375,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z6716,Z1996,Z1996⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨Z1352,Z5767,Z1352,Z1352⟩,⟨(R u107 Z2230 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3226,Z7451,Z3226,Z3226⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4828,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u27 Z1579 27),Z6178,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2510 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7655 u30 30) u88 88),(R u65 Z27 65)⟩,⟨Z813,Z4924,Z813,Z813⟩,⟨Z1654,(R Z6266 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z7032,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z3820,(R (R (R Z7793 u30 30) u64 64) u128 128),Z181⟩,⟨Z1017,Z5217,Z1017,Z1017⟩,⟨Z1887,Z6538,Z1887,Z1887⟩,⟨(R u120 Z2773 120),Z7251,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4234,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1213,Z5465,Z1213,Z1213⟩,⟨Z2053,(R Z6771 u16 16),Z2053,Z2053⟩,⟨(R u107 Z3037 107),(R Z7371 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4632,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1416 27),Z5899,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2319 109),(R Z6919 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R Z7502 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R (R (R Z7686 u64 64) u88 88) u128 128),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4951,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u42 Z1746 42),Z6326,(R u42 Z1746 42),(R u42 Z1746 42)⟩,⟨(R u49 Z2588 49),(R Z7128 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1065 u23 23),Z5280,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1950,(R Z6588 u30 30),Z1950,Z1950⟩,⟨(R u120 Z2815 120),(R (R Z7295 u16 16) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z366,Z4306,Z366,Z366⟩,⟨(R (R Z1306 u91 91) u93 93),Z5502,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u120 Z2083 120),(R Z6809 u30 30),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7410 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z592,Z4742,Z592,Z592⟩,⟨Z1451,Z6022,Z1451,Z1451⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6944,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3399,(R Z7567 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R Z7735 u30 30),(R u1 Z100 1)⟩,⟨Z930,Z5012,Z930,Z930⟩,⟨(R u107 Z1818 107),Z6378,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2660 120),(R Z7184 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4012,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1126,Z5322,Z1126,Z1126⟩,⟨Z1984,(R (R Z6670 u64 64) u128 128),Z1984,Z1984⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7325 u16 16),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z397,Z4440,Z397,Z397⟩,⟨Z1340,Z5637,Z1340,Z1340⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6850 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3193,(R Z7432 u88 88),Z3193,Z3193⟩⟩,⟨⟨Z615,Z4784,Z615,Z615⟩,⟨Z1560,Z6110,Z1560,Z1560⟩,⟨(R Z2486 u128 128),(R Z6972 u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3463,Z7593,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R Z7774 u30 30),Z159⟩,⟨Z994,Z5049,Z994,Z994⟩,⟨(R Z1858 u44 44),(R Z6462 u88 88),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u113 Z2720 113),Z7225,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4088,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1185 87),Z5382,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2006,Z6721,Z2006,Z2006⟩,⟨(R u60 Z2947 60),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4569,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1356,Z5781,Z1356,Z1356⟩,⟨(R u107 Z2235 107),(R Z6885 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3237 u59 59),(R Z7455 u30 30),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z751,Z4859,Z751,Z751⟩,⟨(R u29 Z1588 29),(R Z6198 u30 30),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2515 113),(R Z7001 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3521,(R (R Z7629 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7639 u88 88),(R u1 Z4 1)⟩,⟨Z761,Z4867,Z761,Z761⟩,⟨(R u87 Z1618 87),Z6222,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2520 113),(R Z7007 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z165,Z3793,(R Z7779 u30 30),Z165⟩,⟨Z999,Z5198,Z999,Z999⟩,⟨Z1873,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1873,Z1873⟩,⟨Z2754,(R Z7230 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z321 u23 23),Z4103,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),Z5396,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,(R (R Z6730 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u60 (R u42 Z2960 42) 60),(R Z7358 u16 16),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨Z488,Z4582,Z488,Z488⟩,⟨(R u27 Z1362 27),Z5810,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2273 107),Z6902,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3260 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7660 u88 88),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),Z4932,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1675 u88 88) u128 128),Z6294,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z187,Z3854,(R (R Z7811 u64 64) u128 128),Z187⟩,⟨Z1025,Z5239,Z1025,Z1025⟩,⟨(R u45 Z1898 45),Z6558,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2778,(R Z7259 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z345 87),Z4252,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5473,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2062,(R Z6784 u30 30),Z2062,Z2062⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7383 u16 16),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4672,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1421 27),Z5970,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2324 109),(R Z6926 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3372,Z7520,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R (R Z7696 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z905,Z4959,Z905,Z905⟩,⟨(R Z1779 u106 106),Z6338,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2605 113),(R Z7143 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z5291,Z1095,Z1095⟩,⟨Z1962,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1962,Z1962⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7303 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4332,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1315,Z5612,Z1315,Z1315⟩,⟨Z2088,(R Z6822 u88 88),Z2088,Z2088⟩,⟨(R u109 Z3143 109),Z7415,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z602,Z4750,Z602,Z602⟩,⟨(R (R Z1463 u91 91) u124 124),Z6044,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3436,(R Z7573 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7742,(R u65 Z116 65)⟩,⟨Z936,Z5020,Z936,Z936⟩,⟨Z1837,Z6394,Z1837,Z1837⟩,⟨(R u120 Z2673 120),Z7192,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z277,Z4042,Z277,Z277⟩,⟨Z1131,Z5344,Z1131,Z1131⟩,⟨Z1989,Z6690,Z1989,Z1989⟩,⟨Z2893,(R (R Z7332 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z405 u88 88),Z4451,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1345,Z5754,Z1345,Z1345⟩,⟨(R u43 Z2221 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3205 u128 128),Z7440,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4798,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1570 u78 78) u93 93),Z6138,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2497 49),(R Z6977 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3489,(R Z7599 u30 30),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z7644 u88 88),(R u65 Z20 65)⟩,⟨Z775,Z4882,Z775,Z775⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6236 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2524 49),Z7016,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3800,(R Z7783 u30 30),Z173⟩,⟨Z1003,Z5206,Z1003,Z1003⟩,⟨Z1880,Z6506,Z1880,Z1880⟩,⟨(R u120 Z2763 120),Z7238,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,⟨(R u87 Z1194 87),Z5433,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2044,(R Z6755 u30 30),Z2044,Z2044⟩,⟨Z2990,(R (R Z7364 u16 16) u30 30),Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4588,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u27 Z1372 27),Z5831,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 Z2309 45),Z6907,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3317,(R (R Z7482 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7667 u88 88),(R u1 Z38 1)⟩,⟨Z828,Z4939,Z828,Z828⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6308,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7073 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z191,Z3861,(R (R Z7822 u64 64) u128 128),Z191⟩,⟨Z1035,Z5246,Z1035,Z1035⟩,⟨(R u109 Z1924 109),(R Z6570 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,Z7268,Z2787,Z2787⟩⟩,⟨⟨Z354,Z4276,Z354,Z354⟩,⟨Z1254,Z5480,Z1254,Z1254⟩,⟨Z2076,(R Z6794 u88 88),Z2076,Z2076⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z573,Z4708,Z573,Z573⟩,⟨Z1427,Z5991,Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R Z7532 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z920,Z4981,Z920,Z920⟩,⟨Z1784,(R Z6354 u88 88),Z1784,Z1784⟩,⟨Z2626,(R Z7173 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z5305,Z1101,Z1101⟩,⟨(R Z1969 u46 46),Z6618,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u87 Z2828 87),(R (R Z7311 u16 16) u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z383,Z4344,Z383,Z383⟩,⟨Z1322,Z5623,Z1322,Z1322⟩,⟨(R u120 Z2092 120),(R Z6839 u30 30),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7423 u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z608,Z4774,Z608,Z608⟩,⟨(R u29 Z1484 29),Z6064,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6963,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3452,Z7578,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R (R Z7747 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u87 Z969 87),Z5028,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1843,(R (R Z6446 u64 64) u128 128),Z1843,Z1843⟩,⟨(R u49 Z2688 49),Z7200,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,⟨Z1141,Z5351,Z1141,Z1141⟩,⟨Z1993,(R (R Z6706 u64 64) u128 128),Z1993,Z1993⟩,⟨(R u113 Z2924 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4468,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5761,Z1349,Z1349⟩,⟨(R u107 Z2227 107),Z6864,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3209,Z7445,Z3209,Z3209⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4808,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u29 Z1575 29),(R Z6170 u16 16),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2507 113),Z6982,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z7652 u30 30) u88 88),(R u65 Z24 65)⟩,⟨Z810,Z4903,Z810,Z810⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6254 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z7025,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3816,(R Z7787 u30 30),Z177⟩,⟨Z1007,Z5213,Z1007,Z1007⟩,⟨Z1884,(R (R Z6530 u64 64) u128 128),Z1884,Z1884⟩,⟨Z2770,(R Z7248 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z332 87),Z4220,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5441,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2049,(R (R Z6767 u16 16) u88 88),Z2049,Z2049⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7368 u16 16) u30 30),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4616,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u27 Z1386 27) u59 59),Z5852,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u109 Z2315 109),Z6915,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,(R Z7489 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R (R (R Z7681 u64 64) u88 88) u128 128),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4945,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z6318,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z7109 u30 30) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R (R Z7845 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1040 u88 88),Z5272,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1939,(R Z6578 u30 30),Z1939,Z1939⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7289 u64 64) u128 128),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z360,Z4293,Z360,Z360⟩,⟨(R (R Z1302 u91 91) u93 93),Z5489,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨Z2080,(R (R Z6805 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u45 Z3113 45),Z7401,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z589 u44 44),Z4736,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1432 60),Z6010,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6937 u30 30),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3392,(R (R Z7545 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R (R Z7732 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z924,Z4986,Z924,Z924⟩,⟨(R u43 Z1802 43),(R Z6366 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u60 Z2642 60),(R Z7180 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u14 Z256 14),Z3984,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1108,Z5317,Z1108,Z1108⟩,⟨Z1979,Z6638,Z1979,Z1979⟩,⟨(R u120 Z2872 120),(R Z7321 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z390,Z4364,Z390,Z390⟩,⟨Z1335,Z5631,Z1335,Z1335⟩,⟨Z2097,(R (R Z6847 u64 64) u128 128),Z2097,Z2097⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7427 u88 88),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z612,Z4779,Z612,Z612⟩,⟨(R u29 (R Z1492 u13 13) 29),Z6072,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨Z2483,Z6969,Z2483,Z2483⟩,⟨Z3458,Z7586,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z148,Z3760,(R (R Z7768 u64 64) u128 128),Z148⟩,⟨Z991,Z5037,Z991,Z991⟩,⟨Z1850,(R Z6456 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7216,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z4072,Z296,Z296⟩,⟨(R Z1145 u88 88),Z5377,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1997,Z6717,Z1997,Z1997⟩,⟨(R u113 Z2937 113),(R Z7343 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u14 Z460 14),Z4560,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1353,Z5769,Z1353,Z1353⟩,⟨(R u107 Z2232 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7452 u64 64) u128 128),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4833,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1582,(R Z6186 u88 88),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z6992 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R (R Z7617 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7656 u30 30) u88 88),(R u65 Z28 65)⟩,⟨Z820,Z4927,Z820,Z820⟩,⟨Z1657,(R Z6274 u16 16),Z1657,Z1657⟩,⟨(R u49 Z2532 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3821,(R (R (R Z7795 u30 30) u64 64) u128 128),Z182⟩,⟨Z1018,Z5220,Z1018,Z1018⟩,⟨Z1888,Z6542,Z1888,Z1888⟩,⟨(R u120 Z2774 120),Z7253,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4236,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,Z5466,Z1215,Z1215⟩,⟨Z2054,(R Z6773 u16 16),Z2054,Z2054⟩,⟨(R u107 Z3042 107),(R Z7372 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4644,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5923,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2320 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R Z7503 u30 30) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4953,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z6330,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1071 87),Z5283,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1953,(R Z6590 u30 30),Z1953,Z1953⟩,⟨(R u120 Z2816 120),(R Z7296 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z369,Z4318,Z369,Z369⟩,⟨Z1307,Z5508,Z1307,Z1307⟩,⟨Z2084,Z6814,Z2084,Z2084⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7411 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z593,Z4743,Z593,Z593⟩,⟨Z1453,(R (R Z6026 u64 64) u128 128),Z1453,Z1453⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3403,(R Z7568 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R Z7736 u30 30),(R u1 Z101 1)⟩,⟨Z931,Z5013,Z931,Z931⟩,⟨(R u107 Z1819 107),Z6382,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2661 120),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z263,Z4016,Z263,Z263⟩,⟨Z1127,Z5325,Z1127,Z1127⟩,⟨Z1985,Z6674,Z1985,Z1985⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7327 u16 16),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4442,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,Z5645,Z1341,Z1341⟩,⟨(R u42 Z2175 42),(R Z6851 u30 30),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z3201,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z616,Z4786,Z616,Z616⟩,⟨Z1563,Z6114,Z1563,Z1563⟩,⟨(R u49 Z2490 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,Z7595,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3765,(R (R (R Z7775 u30 30) u64 64) u128 128),Z160⟩,⟨Z995,Z5050,Z995,Z995⟩,⟨(R Z1859 u44 44),(R Z6464 u88 88),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2725 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,⟨(R u87 Z1186 87),Z5383,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2008,(R Z6722 u30 30),Z2008,Z2008⟩,⟨(R u60 (R u42 Z2949 42) 60),(R (R Z7353 u16 16) u30 30),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4570,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1357,Z5782,Z1357,Z1357⟩,⟨(R u107 Z2238 107),(R Z6892 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3248,(R Z7456 u30 30),Z3248,Z3248⟩⟩,⟨⟨Z752,Z4860,Z752,Z752⟩,⟨(R u27 Z1591 27),Z6202,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2516 113),(R Z7002 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3524,(R (R Z7632 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R Z7641 u88 88),(R u1 Z8 1)⟩,⟨Z772,Z4874,Z772,Z772⟩,⟨(R (R Z1621 u91 91) u93 93),Z6226,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z166,Z3794,(R Z7780 u30 30),Z166⟩,⟨Z1000,Z5199,Z1000,Z1000⟩,⟨Z1875,Z6494,Z1875,Z1875⟩,⟨(R Z2756 u56 56),(R Z7234 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),Z4104,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),Z5410,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2035,(R Z6732 u16 16),Z2035,Z2035⟩,⟨(R u60 (R u42 Z2962 42) 60),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z499,Z4583,Z499,Z499⟩,⟨(R u27 Z1365 27),Z5816,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2275 107),Z6904,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3261 u128 128),Z7464,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7663 u88 88),(R u65 Z34 65)⟩,⟨(R Z825 u78 78),Z4935,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1676 u88 88) u128 128),Z6296,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R Z7062 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z3858,(R (R Z7814 u64 64) u128 128),Z188⟩,⟨Z1029,Z5240,Z1029,Z1029⟩,⟨(R u45 Z1899 45),Z6562,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2779,(R Z7261 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z346 87),Z4254,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1225 u23 23) u56 56),Z5474,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2064,Z6788,Z2064,Z2064⟩,⟨(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R Z7386 u16 16),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4702,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5974,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 Z2325 109),(R Z6927 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R Z7522 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R Z7697 u30 30),(R u65 Z67 65)⟩,⟨Z906,Z4961,Z906,Z906⟩,⟨Z1780,Z6342,Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z5293,Z1096,Z1096⟩,⟨(R Z1964 u46 46),Z6610,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u120 Z2821 120),(R Z7305 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4334,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1316,Z5615,Z1316,Z1316⟩,⟨(R u120 Z2089 120),(R Z6824 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u109 Z3145 109),Z7419,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z603,Z4768,Z603,Z603⟩,⟨(R (R Z1464 u91 91) u124 124),Z6046,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨Z2435,(R Z6959 u88 88),Z2435,Z2435⟩,⟨Z3437,(R Z7574 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7743,(R u65 Z117 65)⟩,⟨(R u27 Z945 27),Z5022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1838,(R (R Z6398 u64 64) u128 128),Z1838,Z1838⟩,⟨(R Z2678 u124 124),(R Z7193 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z283,Z4044,Z283,Z283⟩,⟨Z1138,Z5345,Z1138,Z1138⟩,⟨Z1990,Z6694,Z1990,Z1990⟩,⟨(R u49 Z2902 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4452,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1346,Z5756,Z1346,Z1346⟩,⟨(R u43 Z2223 43),Z6859,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3206 u128 128),Z7442,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4803,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1571 u78 78),Z6158,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2500 49),(R Z6978 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3491,(R Z7600 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7647 u88 88),(R u65 Z21 65)⟩,⟨Z776,Z4887,Z776,Z776⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6238 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2525 49),Z7020,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z3810,(R Z7784 u30 30),Z174⟩,⟨Z1004,Z5207,Z1004,Z1004⟩,⟨Z1881,Z6514,Z1881,Z1881⟩,⟨(R u120 Z2764 120),(R Z7239 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4204,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5434,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2046,Z6759,Z2046,Z2046⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7365 u16 16) u30 30),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4592,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u27 Z1374 27),Z5837,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),(R Z6908 u30 30),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46)⟩,⟨Z3318,Z7484,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7669 u88 88),(R u1 Z39 1)⟩,⟨(R Z829 u78 78),Z4942,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6310,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z192,Z3862,(R (R Z7826 u64 64) u128 128),Z192⟩,⟨(R Z1036 u88 88),Z5268,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1925 109),(R Z6571 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2801,(R (R Z7271 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z356,Z4280,Z356,Z356⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5483,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2077,Z6796,Z2077,Z2077⟩,⟨Z3105,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z579,Z4732,Z579,Z579⟩,⟨(R u60 Z1428 60),(R Z5994 u30 30),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2357 109),Z6933,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3384,(R Z7533 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7708,(R u65 Z71 65)⟩,⟨Z921,Z4982,Z921,Z921⟩,⟨(R u43 Z1789 43),(R Z6356 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R Z7175 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨Z1102,Z5306,Z1102,Z1102⟩,⟨Z1973,Z6622,Z1973,Z1973⟩,⟨(R u87 Z2833 87),(R Z7312 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z384,Z4350,Z384,Z384⟩,⟨Z1323,Z5624,Z1323,Z1323⟩,⟨Z2093,Z6842,Z2093,Z2093⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7424 u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z609,Z4775,Z609,Z609⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R Z6066 u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨Z2476,Z6964,Z2476,Z2476⟩,⟨Z3454,(R Z7579 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R (R Z7753 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z986 u91 91),Z5031,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1844,(R Z6450 u88 88),Z1844,Z1844⟩,⟨(R u49 Z2694 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z292,Z4062,Z292,Z292⟩,⟨(R Z1142 u88 88),Z5373,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R (R Z6710 u64 64) u128 128),Z1994,Z1994⟩,⟨(R u113 Z2928 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4554,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,Z5763,Z1350,Z1350⟩,⟨(R u107 Z2228 107),Z6867,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3210 u128 128),Z7448,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z4811,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1576 29),Z6174,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2508 113),Z6984,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R (R Z7653 u30 30) u88 88),(R u65 Z25 65)⟩,⟨Z811,Z4921,Z811,Z811⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6255 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,Z3817,(R (R (R Z7790 u30 30) u64 64) u128 128),Z178⟩,⟨Z1008,Z5214,Z1008,Z1008⟩,⟨Z1885,(R (R Z6532 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u120 Z2771 120),Z7249,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u87 Z334 87),Z4224,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5442,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2050,(R Z6769 u16 16),Z2050,Z2050⟩,⟨(R Z2997 u106 106),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4620,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1413,Z5868,Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,(R Z7492 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R Z7683 u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4947,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u42 Z1742 42),Z6320,(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u49 Z2578 49),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R (R Z7848 u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R Z1041 u88 88),Z5275,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,(R Z6582 u30 30),Z1943,Z1943⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7292 u64 64) u128 128),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z363,Z4295,Z363,Z363⟩,⟨(R Z1304 u91 91),Z5493,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u120 Z2081 120),(R Z6806 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7402 u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4738,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1433 60),Z6014,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6938,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3394,(R (R Z7560 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7733 u30 30),(R u1 Z91 1)⟩,⟨Z926,Z4989,Z926,Z926⟩,⟨(R u43 Z1804 43),Z6370,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u60 Z2648 60),(R Z7181 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z258 14),Z3998,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1111,Z5318,Z1111,Z1111⟩,⟨Z1981,Z6646,Z1981,Z1981⟩,⟨(R u120 Z2878 120),(R Z7322 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z392,Z4430,Z392,Z392⟩,⟨Z1337,Z5633,Z1337,Z1337⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6848 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3189,(R Z7429 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z613,Z4782,Z613,Z613⟩,⟨Z1556,Z6094,Z1556,Z1556⟩,⟨(R Z2484 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3460,(R (R Z7587 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z154,Z3762,(R Z7770 u30 30),Z154⟩,⟨Z992,Z5040,Z992,Z992⟩,⟨Z1853,(R (R Z6458 u30 30) u88 88),Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z7217,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4082,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1146,Z5380,Z1146,Z1146⟩,⟨Z2000,Z6718,Z2000,Z2000⟩,⟨Z2942,(R (R Z7344 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4562,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1354,Z5772,Z1354,Z1354⟩,⟨(R u107 Z2233 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7453 u30 30),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4836,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z6190,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2512 113),Z6993,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3517,Z7623,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7657 u30 30) u88 88),(R u65 Z29 65)⟩,⟨Z821,Z4928,Z821,Z821⟩,⟨Z1663,(R Z6282 u16 16),Z1663,Z1663⟩,⟨(R u113 Z2549 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z184,Z3825,(R (R (R Z7796 u30 30) u64 64) u128 128),Z184⟩,⟨Z1019,Z5221,Z1019,Z1019⟩,⟨Z1889,Z6550,Z1889,Z1889⟩,⟨(R u120 Z2775 120),Z7255,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z341,Z4246,Z341,Z341⟩,⟨Z1218,Z5468,Z1218,Z1218⟩,⟨Z2056,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2056,Z2056⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4648,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1418 27),Z5943,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2321 109),(R Z6922 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,(R Z7504 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z7688 u30 30),(R u65 Z63 65)⟩,⟨Z883,Z4956,Z883,Z883⟩,⟨Z1769,Z6332,Z1769,Z1769⟩,⟨(R u113 Z2602 113),(R Z7137 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1072 87),Z5284,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,(R Z6594 u30 30),Z1955,Z1955⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7298 u16 16) u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z372,Z4329,Z372,Z372⟩,⟨Z1309,Z5608,Z1309,Z1309⟩,⟨(R u120 Z2085 120),(R Z6819 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u109 Z3134 109),Z7412,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z596,Z4744,Z596,Z596⟩,⟨Z1456,Z6034,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6946,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3432,(R (R Z7569 u30 30) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R Z7737 u30 30),(R u1 Z102 1)⟩,⟨Z932,Z5014,Z932,Z932⟩,⟨(R u107 Z1827 107),Z6384,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,Z7189,Z2664,Z2664⟩⟩,⟨⟨(R u14 Z267 14),Z4020,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1128,Z5326,Z1128,Z1128⟩,⟨Z1986,Z6678,Z1986,Z1986⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7328 u16 16),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),Z4444,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1342,Z5646,Z1342,Z1342⟩,⟨(R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46),(R Z6852 u30 30),(R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46),(R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46)⟩,⟨Z3202,Z7434,Z3202,Z3202⟩⟩,⟨⟨Z617,Z4789,Z617,Z617⟩,⟨(R (R Z1566 u78 78) u93 93),Z6126,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2491 49),(R Z6974 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,(R (R Z7596 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3769,(R Z7776 u30 30),Z161⟩,⟨Z996,Z5056,Z996,Z996⟩,⟨(R Z1862 u44 44),(R Z6476 u88 88),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2726 113),(R Z7227 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z304,Z4096,Z304,Z304⟩,⟨(R u87 Z1187 87),Z5385,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2012,Z6725,Z2012,Z2012⟩,⟨(R u60 Z2957 60),(R Z7354 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u42 Z475 42),Z4571,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1358,Z5788,Z1358,Z1358⟩,⟨(R u107 Z2239 107),Z6895,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3252,(R Z7457 u30 30),Z3252,Z3252⟩⟩,⟨⟨Z753,Z4861,Z753,Z753⟩,⟨(R u87 Z1606 87),Z6206,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2517 113),(R Z7003 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,(R Z7633 u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R (R (R Z7642 u64 64) u88 88) u128 128),(R u1 Z18 1)⟩,⟨Z773,Z4878,Z773,Z773⟩,⟨Z1625,(R (R Z6230 u64 64) u128 128),Z1625,Z1625⟩,⟨Z2522,Z7012,Z2522,Z2522⟩⟩,⟨⟨Z167,Z3795,(R (R (R Z7781 u30 30) u64 64) u128 128),Z167⟩,⟨Z1001,Z5200,Z1001,Z1001⟩,⟨Z1876,(R Z6498 u30 30),Z1876,Z1876⟩,⟨(R Z2757 u56 56),(R Z7236 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z324 u23 23),Z4114,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1192 87),Z5411,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2038,(R Z6739 u30 30),Z2038,Z2038⟩,⟨(R u42 Z2965 42),(R (R Z7362 u16 16) u30 30),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z506 u78 78),Z4584,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1366 27),Z5821,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2277 107),(R Z6905 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3262 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7665 u88 88),(R u1 Z36 1)⟩,⟨(R Z826 u78 78),Z4936,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z6304 u88 88),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2554 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z189,Z3859,(R (R Z7817 u64 64) u128 128),Z189⟩,⟨Z1030,Z5242,Z1030,Z1030⟩,⟨(R u45 Z1904 45),(R (R Z6566 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2780,(R Z7263 u30 30),Z2780,Z2780⟩⟩,⟨⟨Z348,Z4264,Z348,Z348⟩,⟨(R (R Z1226 u23 23) u56 56),Z5476,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2067,Z6789,Z2067,Z2067⟩,⟨(R u60 (R (R Z3076 u44 44) u59 59) 60),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u60 (R (R Z3076 u44 44) u59 59) 60),(R u60 (R (R Z3076 u44 44) u59 59) 60)⟩⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨(R u60 (R u27 Z1423 27) 60),Z5986,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2326 109),(R Z6928 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,Z7526,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z7699 u30 30),(R u65 Z68 65)⟩,⟨Z907,Z4964,Z907,Z907⟩,⟨(R Z1781 u106 106),Z6344,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,Z5296,Z1098,Z1098⟩,⟨(R Z1965 u46 46),Z6614,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z380,Z4336,Z380,Z380⟩,⟨Z1317,Z5616,Z1317,Z1317⟩,⟨Z2090,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2090,Z2090⟩,⟨(R Z3153 u93 93),Z7421,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z605,Z4769,Z605,Z605⟩,⟨(R Z1465 u124 124),Z6058,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6961,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R Z7576 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7744,(R u65 Z118 65)⟩,⟨(R Z959 u23 23),Z5024,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,Z6412,Z1840,Z1840⟩,⟨Z2681,Z7194,Z2681,Z2681⟩⟩,⟨⟨Z285,Z4048,Z285,Z285⟩,⟨Z1139,Z5347,Z1139,Z1139⟩,⟨Z1991,(R (R Z6698 u64 64) u128 128),Z1991,Z1991⟩,⟨(R (R Z2916 u41 41) u59 59),(R (R (R Z7334 u16 16) u30 30) u88 88),(R (R Z2916 u41 41) u59 59),(R (R Z2916 u41 41) u59 59)⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4462,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1347,Z5759,Z1347,Z1347⟩,⟨(R (R (R u43 (R Z2225 u41 41) 43) u44 44) u59 59),(R (R Z6862 u64 64) u128 128),(R (R (R u43 (R Z2225 u41 41) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u41 41) 43) u44 44) u59 59)⟩,⟨(R Z3207 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4804,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1572,Z6162,Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R Z6980 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,(R Z7601 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7648 u88 88),(R u65 Z22 65)⟩,⟨Z808,Z4896,Z808,Z808⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6244 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z175,Z3811,(R Z7785 u30 30),Z175⟩,⟨Z1005,Z5209,Z1005,Z1005⟩,⟨Z1882,Z6520,Z1882,Z1882⟩,⟨Z2768,Z7246,Z2768,Z2768⟩⟩,⟨⟨Z330,Z4213,Z330,Z330⟩,⟨(R (R u87 Z1196 87) u88 88),Z5435,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2047,(R (R Z6763 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2994 u124 124),(R (R Z7366 u16 16) u30 30),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4596,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R (R u27 Z1383 27) u59 59),Z5845,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u109 Z2313 109),Z6911,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R (R Z7485 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4943,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6314 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7086 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z193,Z3863,(R (R Z7829 u64 64) u128 128),Z193⟩,⟨(R Z1037 u88 88),Z5269,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1930 109),(R Z6572 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2804,Z7272,Z2804,Z2804⟩⟩,⟨⟨Z357,Z4284,Z357,Z357⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5486,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u120 Z2078 120),(R Z6797 u30 30),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u45 Z3108 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4734,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u60 Z1429 60),Z5998,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2358 109),(R Z6934 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3388,(R Z7537 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R (R Z7711 u64 64) u128 128),Z87⟩,⟨Z922,Z4983,Z922,Z922⟩,⟨(R u43 Z1792 43),Z6358,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u60 Z2636 60),(R (R Z7176 u16 16) u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z247,Z3954,Z247,Z247⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨Z1975,(R (R Z6626 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u120 Z2867 120),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z386,Z4352,Z386,Z386⟩,⟨Z1327,Z5627,Z1327,Z1327⟩,⟨(R u120 Z2094 120),Z6843,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7425 u30 30) u88 88),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z610,Z4776,Z610,Z610⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R Z6068 u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨Z2479,Z6966,Z2479,Z2479⟩,⟨Z3455,Z7580,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R (R Z7762 u64 64) u128 128),Z139⟩,⟨Z989,Z5034,Z989,Z989⟩,⟨Z1847,(R Z6452 u88 88),Z1847,Z1847⟩,⟨(R u49 Z2700 49),(R Z7206 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4064,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1143 u88 88),Z5374,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,(R Z6715 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2930 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨Z1351,Z5766,Z1351,Z1351⟩,⟨(R u107 Z2229 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3211,Z7449,Z3211,Z3211⟩⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨(R u27 Z1578 27),Z6176,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2509 113),Z6988,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R (R Z7611 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R (R Z7654 u30 30) u88 88),(R u65 Z26 65)⟩,⟨Z812,Z4922,Z812,Z812⟩,⟨Z1652,(R (R Z6258 u16 16) u30 30),Z1652,Z1652⟩,⟨(R u49 Z2530 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z179,Z3818,(R Z7792 u30 30),Z179⟩,⟨Z1009,Z5215,Z1009,Z1009⟩,⟨Z1886,(R Z6534 u30 30),Z1886,Z1886⟩,⟨(R u120 Z2772 120),Z7250,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z335,Z4228,Z335,Z335⟩,⟨Z1212,Z5464,Z1212,Z1212⟩,⟨Z2051,(R (R Z6770 u16 16) u30 30),Z2051,Z2051⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7370 u16 16),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4624,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1415 27),Z5895,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2317 109),(R Z6917 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z7497,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4950,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u42 Z1745 42),Z6322,(R u42 Z1745 42),(R u42 Z1745 42)⟩,⟨(R u49 Z2579 49),(R Z7119 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R (R Z7851 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1042,Z5276,Z1042,Z1042⟩,⟨Z1949,(R Z6586 u30 30),Z1949,Z1949⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7294 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z365,Z4296,Z365,Z365⟩,⟨(R Z1305 u93 93),Z5501,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2082,Z6808,Z2082,Z2082⟩,⟨(R u45 Z3117 45),Z7406,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4741,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1450,Z6018,Z1450,Z1450⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6942,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3395,(R (R Z7563 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R Z7734 u30 30),(R u1 Z99 1)⟩,⟨Z927,Z4990,Z927,Z927⟩,⟨(R u107 Z1815 107),Z6374,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2651 u56 56),(R Z7182 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),Z4010,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1114,Z5319,Z1114,Z1114⟩,⟨Z1982,(R (R Z6650 u64 64) u128 128),Z1982,Z1982⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7323 u16 16) u30 30),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z394,Z4436,Z394,Z394⟩,⟨Z1338,Z5636,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6849 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3191,(R Z7430 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z614,Z4783,Z614,Z614⟩,⟨Z1558,Z6102,Z1558,Z1558⟩,⟨(R Z2485 u128 128),(R Z6971 u88 88),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3462,(R Z7588 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3763,(R Z7773 u30 30),Z158⟩,⟨Z993,Z5041,Z993,Z993⟩,⟨Z1856,(R (R Z6460 u30 30) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z7223,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4084,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1147 u88 88),Z5381,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2003,(R Z6719 u88 88),Z2003,Z2003⟩,⟨Z2946,(R Z7345 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z470 14),Z4564,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1355,Z5773,Z1355,Z1355⟩,⟨(R u107 Z2234 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7454 u30 30),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4837,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z6194,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2513 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3519,Z7628,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7658 u30 30) u88 88),(R u65 Z30 65)⟩,⟨Z822,Z4929,Z822,Z822⟩,⟨(R Z1672 u88 88),(R Z6286 u16 16),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2550 113),(R Z7044 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,Z3830,(R (R Z7802 u64 64) u128 128),Z185⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨Z1890,Z6554,Z1890,Z1890⟩,⟨(R u120 Z2776 120),(R (R Z7256 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4248,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),Z5471,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2058,Z6779,Z2058,Z2058⟩,⟨(R u60 Z3067 60),(R Z7377 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4656,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1419 27),Z5958,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2322 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R Z7507 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7693,(R u65 Z64 65)⟩,⟨Z894,Z4957,Z894,Z894⟩,⟨Z1770,Z6334,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z7139 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1084 87),Z5287,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1956,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1956,Z1956⟩,⟨(R u120 Z2818 120),(R Z7299 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4330,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,Z5609,Z1310,Z1310⟩,⟨Z2086,(R (R Z6820 u30 30) u88 88),Z2086,Z2086⟩,⟨(R u109 Z3137 109),Z7413,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z597,Z4746,Z597,Z597⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z6038 u16 16),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6947 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3433,(R Z7570 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7739 u30 30),(R u1 Z104 1)⟩,⟨Z933,Z5016,Z933,Z933⟩,⟨(R u107 Z1828 107),Z6386,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2666 120),(R Z7190 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z270,Z4024,Z270,Z270⟩,⟨Z1129,Z5342,Z1129,Z1129⟩,⟨Z1987,Z6682,Z1987,Z1987⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7330 u16 16),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z403 u88 88),Z4449,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1343,Z5652,Z1343,Z1343⟩,⟨(R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46),(R Z6853 u30 30),(R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46),(R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46)⟩,⟨Z3203,(R Z7435 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u109 Z657 109),Z4794,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6130,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2493 49),(R Z6975 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3467,(R Z7597 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z162,Z3773,(R Z7777 u30 30),Z162⟩,⟨Z997,Z5193,Z997,Z997⟩,⟨(R Z1863 u44 44),(R Z6486 u88 88),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨Z2731,(R Z7228 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z307,Z4101,Z307,Z307⟩,⟨(R u87 Z1188 87),Z5388,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2017,Z6726,Z2017,Z2017⟩,⟨(R u60 (R u42 Z2958 42) 60),(R Z7355 u16 16),(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4572,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1359,Z5794,Z1359,Z1359⟩,⟨(R u107 Z2240 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3255,(R Z7458 u30 30),Z3255,Z3255⟩⟩,⟨⟨Z756,Z4863,Z756,Z756⟩,⟨(R u87 Z1607 87),Z6214,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2518 113),(R Z7004 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3545,(R (R Z7634 u30 30) u88 88),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37026 ok37026)
